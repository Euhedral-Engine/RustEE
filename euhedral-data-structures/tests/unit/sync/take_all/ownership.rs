// verus: proven
#![cfg(verus_keep_ghost)]
//! An intrusive node retains its own link across a push, seal and ordered reuse.

use crate::box_lease;
use crate::sync::owned::OwnedPermission;
use crate::sync::take_all::{
    FreshLink, Link, LinkBinding, LinkLease, LinkWord, Linked, NodeLease, next_pointer, owns_link,
};
use core::ptr::{self, NonNull};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
use vstd::tokens::CountToken;
use vstd::tokens::UniqueElementToken;

verus! {

#[repr(align(4))]
pub struct Waiter {
    pub link: Link<Waiter>,
}

// SAFETY: The link is a field of each waiter and has no other user.
unsafe impl Linked for Waiter {
    open spec fn link_id(&self) -> vstd::resource::Loc {
        self.link.id()
    }

    fn link(&self) -> (field: &Link<Self>)
    {
        &self.link
    }
}

type Allocation = (Ghost<LinkBinding<Waiter>>, LinkLease<Waiter>, ViewSeen);

/// Full permissions cannot name the same link. Retain both allocations for publication.
proof fn distinct_fields(
    first: NonNull<Waiter>, second: NonNull<Waiter>, tracked a: Allocation, tracked b: Allocation,
) -> (tracked pair: (Allocation, Allocation))
    requires bound(first, a), bound(second, b),
    ensures pair == (a, b), a.0@.cell != b.0@.cell,
{
    if a.0@.cell == b.0@.cell {
        let tracked mut left = a.1.1.0.into_inner(a.2);
        let tracked right = b.1.1.0.into_inner(b.2);
        left.bounded_with(&right);
        assert(false);
        proof_from_false()
    } else {
        (a, b)
    }
}

spec fn bound(node: NonNull<Waiter>, allocation: Allocation) -> bool {
    let (live, lease, seen) = allocation;
    &&& live@.node == node.as_ptr()
    &&& node.as_ptr().addr() != 0
    &&& owns_link(lease)
    &&& lease.0@ == live@
    &&& lease.0@.cell == lease.1.1.value().value().link.id()
    &&& seen@.contains(lease.1.0.thread_view())
}

} // verus!

#[verus_verify]
#[verus_spec(node =>
    with -> allocation: Tracked<Allocation>
    ensures
        bound(node, allocation@),
        next_pointer(allocation@.1) == ptr::null_mut::<Waiter>(),
    opens_invariants any
)]
fn waiter(use_default: bool) -> NonNull<Waiter> {
    proof_decl! { let tracked created: (OwnedPermission<LinkWord<Waiter>>, ViewSeen); }
    let link = if use_default {
        let mut link = Link::<Waiter>::default();
        proof! {
            created = link.take_initial_link();
            assert(!link.has_initial_link());
        }
        link
    } else {
        proof_with! { => Tracked(created) }
        Link::new()
    };
    let value = Waiter { link };
    let field = value.link();
    proof! { assert(field.id() == created.0.id()); }
    proof! { broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms; }
    let (pointer, live, seen) = box_lease::allocate(value);
    let node = NonNull::new(pointer).unwrap();
    proof_decl! {
        let tracked (permission, initialized) = created;
        let tracked live = NodeLease::from_storage(live.get());
        let tracked seen = seen.get();
        let tracked joined = initialized.join(seen);
        let tracked (lease, ready) = live.value().link.bind_lease(live, permission, joined);
        let tracked allocation: Allocation = (Ghost(lease.0@), lease, ready);
    }
    proof! {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        assert(bound(node, allocation));
    }
    proof_with! { |= Tracked(allocation) }
    node
}

use crate::sync::take_all::{
    Admission, EpochPublication, HeadRead, Refusal, Seal, Sealed, StackAccess, TakeAllStack, Winner,
};

type Push = (
    Option<Admission>,
    Option<Refusal<Waiter>>,
    Ghost<(EpochPublication, bool)>,
);
type Close = (Seal, Option<Winner>, Ghost<EpochPublication>, ViewSeen);
type Read = (
    HeadRead,
    Option<Seal>,
    Ghost<(EpochPublication, *mut Waiter)>,
);
type Open = (
    Ghost<(nat, ThreadView, nat, EpochPublication)>,
    HeadRead,
    ViewSeen,
    StackAccess<'static>,
);

#[verus_verify]
#[verus_spec(returned =>
    with Tracked(input): Tracked<Allocation> -> released: Tracked<Allocation>
    requires bound(node, input), node.as_ptr().addr() >= 4,
    ensures
        returned.is_some(), returned.unwrap().as_ptr() == node.as_ptr(),
        bound(node, released@), released@.0 == input.0,
    opens_invariants any
)]
fn push_take_and_reuse(node: NonNull<Waiter>, use_default: bool) -> Option<NonNull<Waiter>> {
    proof! { broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms; }
    proof_decl! { let tracked start: (ViewSeen, StackAccess<'static>); }
    let stack = if use_default {
        let mut stack = TakeAllStack::<Waiter>::default();
        proof! {
            start = stack.take_initial_access();
            assert(!stack.has_initial_access());
        }
        stack
    } else {
        proof_with! { Ghost(0) => Tracked(start) }
        TakeAllStack::<Waiter>::new()
    };
    proof_decl! {
        let tracked (initial, mut access) = start;
        let tracked (live, lease, seen) = input;
        let tracked opening = create_open_invariant_credit();
        let tracked offered = stack.prepare_push(opening, &mut access, &lease);
        assert(offered.is_some());
        let tracked fresh = offered.tracked_unwrap();
        let tracked push: Push;
    }
    // SAFETY: The allocation and its own exclusive link stay live through the handoff.
    let result = unsafe {
        proof_with! { Tracked(lease), Tracked(seen), Tracked(fresh), Tracked(&mut access) => Tracked(push) }
        stack.push(node)
    };
    proof! {
        assert(result.is_ok());
        assert(access.pushed() =~= seq![node.as_ptr().addr()]);
        assert(access.sealed().is_none());
    }
    proof_decl! { let tracked close: Close; }
    let mut taken = {
        proof_with! { Tracked(&mut access) => Tracked(close) }
        stack.seal(Sealed::Delivered)
    };
    proof_decl! { let tracked (receipt, winner, epoch, published) = close; }
    proof! {
        assert(winner.is_some());
        assert(taken.order() =~= seq![node.as_ptr().addr()]);
        assert(receipt.element().reason == Sealed::Delivered);
        let tracked admission = push.0.tracked_unwrap();
        stack.winning_chain_contains(&admission, &receipt, taken.pointers(), node.as_ptr());
        assert(taken.pointers()[node.as_ptr().addr()] == node.as_ptr());
        assert(taken.order().to_set().contains(node.as_ptr().addr()));
        assert(taken.link_binding(node.as_ptr().addr()).cell == live@.cell);
    }
    proof_decl! { let tracked retained: Option<StackAccess<'static>>; }
    let before_return = {
        proof_with! { Tracked(access), Tracked(None) => Tracked(retained) }
        stack.begin_reopen(verus_exec_expr! { Tracked(&published) })
    };
    proof! { assert(before_return@.is_none()); }
    proof_decl! { let tracked mut access = retained.tracked_unwrap(); }
    let (first, handoff) = taken.next_owned();
    let exhausted = taken.next();
    proof! {
        assert(first.is_some());
        assert(first.unwrap().as_ptr() == live@.node);
        assert(handoff@.is_some());
        assert(handoff@.unwrap().0.0@.node == node.as_ptr());
        assert(handoff@.unwrap().0.0@.cell == live@.cell);
        assert(exhausted.is_none());
    }
    proof_decl! {
        let tracked (held, acquired) = handoff.get().tracked_unwrap();
        let tracked joined = acquired.join(published);
        let tracked again = FreshLink::after_close(&held, &receipt);
        let tracked refused: Push;
    }
    proof! {
        ThreadView::contains_trans(joined@, acquired@, held.1.0.thread_view());
        stack.seen_monotonic(published@, joined@, receipt.element().stamp);
    }
    // SAFETY: The winning traversal handed this exact node back before this call.
    let late = unsafe {
        proof_with! { Tracked(held), Tracked(joined), Tracked(again), Tracked(&mut access) => Tracked(refused) }
        stack.push(node)
    };
    proof! {
        assert(late == Err(Sealed::Delivered));
        assert(refused.1.is_some());
        assert(!refused.2@.1);
        assert(refused.1.unwrap().1 == held);
    }
    proof_decl! { let tracked repeat: Close; }
    let mut second = {
        proof_with! { Tracked(&mut access) => Tracked(repeat) }
        stack.seal(Sealed::Abandoned)
    };
    let empty = second.next();
    proof! {
        stack.same_seal(&receipt, &repeat.0);
        assert(repeat.1.is_none());
        assert(repeat.0.element().reason == Sealed::Delivered);
        assert(empty.is_none());
    }
    proof_decl! {
        let tracked prior = Some((published, receipt.clone()));
        let tracked read: Read;
    }
    let reason = {
        proof_with! { Tracked(prior), Tracked(&mut access) => Tracked(read) }
        stack.sealed()
    };
    proof! {
        assert(reason == Some(Sealed::Delivered));
        assert(read.0.element().stamp == receipt.element().stamp);
    }
    proof_decl! { let tracked done = taken.handed_back(&receipt); }
    // Lending the generation after closure lets a racing worker read the winning reason.
    proof_decl! {
        let tracked credit = create_open_invariant_credit();
        let tracked mut owner = stack.share_access(credit, access);
        let tracked mut rights = stack.lend(&mut owner, 2);
        let tracked mut reader = owner.worker(rights.split(2));
        let tracked mut closer = owner.worker(rights);
        let tracked current: Read;
    }
    let observed_reason = {
        proof_with! { Tracked(Some((published, receipt.clone()))), Tracked(&mut reader) => Tracked(current) }
        stack.sealed()
    };
    proof! {
        assert(observed_reason == Some(Sealed::Delivered));
        assert(current.0.element().stamp == receipt.element().stamp);
    }
    proof_decl! { let tracked after_close: Close; }
    let mut later = {
        proof_with! { Tracked(&mut closer) => Tracked(after_close) }
        stack.seal(Sealed::Abandoned)
    };
    let none = later.next();
    proof! {
        stack.same_seal(&receipt, &after_close.0);
        let tracked mut won = winner.tracked_unwrap();
        if after_close.1.is_some() {
            won.unique(after_close.1.tracked_borrow());
            assert(false);
        }
        assert(none.is_none());
        let tracked mut returned = reader.finish();
        returned.join(closer.finish());
        stack.collect(&mut owner, 2, returned);
        assert(owner.issued() == 2);
    }
    // SAFETY: The winning traversal returned every link. Checkout has all workers' rights.
    proof_decl! { let tracked retained: Option<StackAccess<'static>>; }
    let ready = {
        proof_with! { Tracked(owner), Tracked(Some(&done)) => Tracked(retained) }
        stack.begin_reopen(verus_exec_expr! { Tracked(&published) })
    };
    proof! {
        assert(ready@.is_some());
        assert(retained.is_none());
    }
    proof_decl! { let tracked reset = ready.get().tracked_unwrap(); }
    proof_decl! { let tracked opened: Open; }
    // SAFETY: The reset token owns the empty, closed generation.
    unsafe {
        proof_with! { Tracked(reset), Tracked(published) => Tracked(opened) }
        stack.reopen();
    }
    proof_decl! {
        let tracked (successor, _, _, mut next) = opened;
        let tracked observed: Read;
    }
    let reopened = {
        proof_with! { Tracked(None), Tracked(&mut next) => Tracked(observed) }
        stack.sealed()
    };
    proof! {
        assert(successor@.3.generation == epoch@.generation + 1);
        assert(reopened.is_none());
        assert(next.pushed().len() == 0);
    }
    proof_decl! {
        let tracked (_, returned, after) = refused.1.tracked_unwrap();
        let tracked combined = after.join(seen);
        let tracked released: Allocation = (live, returned, combined);
    }
    proof! {
        ThreadView::contains_trans(combined@, after@, returned.1.0.thread_view());
    }
    proof_with! { |= Tracked(released) }
    first
}

/// A closer can take the list before an outstanding worker has attempted its CAS.
#[verus_verify]
#[verus_spec(result =>
    with Tracked(input): Tracked<Allocation> -> released: Tracked<Allocation>
    requires bound(node, input), node.as_ptr().addr() >= 4,
    ensures
        result.is_err(),
        bound(node, released@), released@.0 == input.0,
        next_pointer(released@.1) == next_pointer(input.1),
    opens_invariants any
)]
fn close_before_publication(node: NonNull<Waiter>) -> Result<(), Sealed> {
    proof! { broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms; }
    proof_decl! { let tracked start: (ViewSeen, StackAccess<'static>); }
    let stack = {
        proof_with! { Ghost(0) => Tracked(start) }
        TakeAllStack::<Waiter>::new()
    };
    proof_decl! {
        let tracked (live, lease, seen) = input;
        let tracked mut access = start.1;
        let tracked credit = create_open_invariant_credit();
        let tracked reserved = stack.prepare_push(credit, &mut access, &lease);
        assert(reserved.is_some());
        let tracked offer = reserved.tracked_unwrap();
        let tracked share = create_open_invariant_credit();
        let tracked mut owner = stack.share_access(share, access);
        let tracked rights = stack.lend(&mut owner, 1);
        let tracked mut closer = owner.worker(rights);
        let tracked close: Close;
    }
    let list = {
        proof_with! { Tracked(&mut closer) => Tracked(close) }
        stack.seal(Sealed::Abandoned)
    };
    proof_decl! {
        let tracked inspect = create_open_invariant_credit();
        stack.pending_at_close(inspect, &closer, &offer, &close.0);
        assert(!list.order().contains(node.as_ptr().addr()));
        let tracked returned = closer.finish();
        stack.collect(&mut owner, 1, returned);
        let tracked pushed: Push;
    }
    // SAFETY: The waiter is still live and the unspent reservation holds its own link.
    let result = unsafe {
        proof_with! { Tracked(lease), Tracked(seen), Tracked(offer), Tracked(&mut owner) => Tracked(pushed) }
        stack.push(node)
    };
    proof! {
        if result.is_ok() {
            stack.admission_in_seal(pushed.0.tracked_borrow(), &close.0);
            assert(false);
        }
        assert(result.is_err());
    }
    proof_decl! {
        let tracked (receipt, returned, after) = pushed.1.tracked_unwrap();
        stack.same_seal(&receipt, &close.0);
        assert(result == Err(close.0.element().reason));
        let tracked combined = after.join(seen);
        let tracked released: Allocation = (live, returned, combined);
    }
    proof! {
        ThreadView::contains_trans(combined@, after@, returned.1.0.thread_view());
    }
    proof_with! { |= Tracked(released) }
    result
}

verus! {

unsafe fn recover_box(
    pointer: *mut Waiter, Tracked(lease): Tracked<LinkLease<Waiter>>, Tracked(seen): Tracked<ViewSeen>,
) -> (value: Box<Waiter>)
    requires
        owns_link(lease),
        pointer.addr() != 0,
        pointer == lease.0@.node,
        seen@.contains(lease.1.0.thread_view()),
    ensures *value == lease.1.1.value().value(),
    opens_invariants none
    no_unwind
{
    let tracked (node, permission) = Link::unbind_lease(lease, seen);
    let tracked storage = node.into_storage();
    proof { ThreadView::contains_trans(seen@, permission.thread_view(), storage.initialized_at()); }
    // SAFETY: The returned node owns its storage and has no outstanding native borrows.
    unsafe { box_lease::into_box(pointer, Tracked(storage), Tracked(seen)) }
}

} // verus!

#[verus_verify]
#[verus_spec(result =>
    ensures result.1.is_some() == (result.0 >= 4),
    opens_invariants any
)]
fn constructed_waiter(use_default: bool, close_first: bool) -> (usize, Option<Box<Waiter>>) {
    proof_decl! { let tracked input: Allocation; }
    let node = {
        proof_with! { => Tracked(input) }
        waiter(use_default)
    };
    let pointer = node.as_ptr();
    if pointer.addr() < 4 {
        // SAFETY: No push has seen this allocation.
        let _owned = verus_exec_expr! { unsafe { recover_box(pointer, Tracked(input.1), Tracked(input.2)) } };
        return (pointer.addr(), None);
    }
    proof_decl! { let tracked released: Allocation; }
    let recovered = if close_first {
        let rejected = {
            proof_with! { Tracked(input) => Tracked(released) }
            close_before_publication(node)
        };
        proof! { assert(rejected.is_err()); }
        Some(node)
    } else {
        proof_with! { Tracked(input) => Tracked(released) }
        push_take_and_reuse(node, use_default)
    };
    proof! { assert(recovered.unwrap().as_ptr() == pointer); }
    // SAFETY: Each path recovered the original node with its exclusive lease.
    let owned = verus_exec_expr! { unsafe { recover_box(recovered.unwrap().as_ptr(), Tracked(released.1), Tracked(released.2)) } };
    (pointer.addr(), Some(owned))
}

/// The closer receives the two actual allocations newest first. Taking
/// the newest one must preserve the older node's field identity.
#[verus_verify(spinoff_prover)]
#[verus_spec(pair =>
    with Tracked(a): Tracked<Allocation>, Tracked(b): Tracked<Allocation>
    requires
        bound(first, a), bound(second, b),
        first.as_ptr().addr() >= 4, second.as_ptr().addr() >= 4,
        first.as_ptr().addr() != second.as_ptr().addr(),
    ensures
        pair.0.link.id() == b.0@.cell,
        pair.1.link.id() == a.0@.cell,
        pair.0.link.id() != pair.1.link.id(),
    opens_invariants any
)]
fn closing_two_waiters_returns_each_nodes_own_link(
    first: NonNull<Waiter>,
    second: NonNull<Waiter>,
) -> (Box<Waiter>, Box<Waiter>) {
    proof_decl! {
        let tracked (a, b) = distinct_fields(first, second, a, b);
        let tracked start: (ViewSeen, StackAccess<'static>);
    }
    let stack = {
        proof_with! { Ghost(0) => Tracked(start) }
        TakeAllStack::<Waiter>::new()
    };
    proof_decl! {
        let tracked mut access = start.1;
        let tracked offer_a = stack.prepare_push(create_open_invariant_credit(), &mut access, &a.1);
        assert(offer_a.is_some());
        let tracked push_a: Push;
    }
    // SAFETY: The first lease holds the node's own exclusive field.
    let result_a = unsafe {
        proof_with! { Tracked(a.1), Tracked(a.2), Tracked(offer_a.tracked_unwrap()), Tracked(&mut access) => Tracked(push_a) }
        stack.push(first)
    };
    proof_decl! {
        assert(result_a.is_ok());
        let tracked offer_b = stack.prepare_push(create_open_invariant_credit(), &mut access, &b.1);
        assert(offer_b.is_some());
        let tracked push_b: Push;
    }
    // SAFETY: The second lease holds a different node and field.
    let result_b = unsafe {
        proof_with! { Tracked(b.1), Tracked(b.2), Tracked(offer_b.tracked_unwrap()), Tracked(&mut access) => Tracked(push_b) }
        stack.push(second)
    };
    proof_decl! {
        assert(result_b.is_ok());
        let tracked close: Close;
    }
    let mut list = {
        proof_with! { Tracked(&mut access) => Tracked(close) }
        stack.seal(Sealed::Delivered)
    };
    proof! {
        broadcast use vstd::seq_lib::group_seq_properties;
        assert(close.1.is_some());
        assert(list.order() =~= seq![first.as_ptr().addr(), second.as_ptr().addr()]);
        stack.winning_chain_contains(push_a.0.tracked_borrow(), &close.0, list.pointers(), first.as_ptr());
        stack.winning_chain_contains(push_b.0.tracked_borrow(), &close.0, list.pointers(), second.as_ptr());
        assert(list.order().to_set().contains(first.as_ptr().addr()));
        assert(list.order().to_set().contains(second.as_ptr().addr()));
        assert(list.link_binding(first.as_ptr().addr()).cell == a.0@.cell);
        assert(list.link_binding(second.as_ptr().addr()).cell == b.0@.cell);
    }
    let (newest, newer) = list.next_owned();
    proof_decl! {
        broadcast use vstd::seq_lib::group_seq_properties;
        assert(newest.is_some() && newest.unwrap().as_ptr() == second.as_ptr());
        assert(list.order() =~= seq![first.as_ptr().addr()]);
        assert(list.order().to_set().contains(first.as_ptr().addr()));
        assert(list.link_binding(first.as_ptr().addr()).cell == a.0@.cell);
        let tracked (lease_b, seen_b) = newer.get().tracked_unwrap();
        assert(lease_b.0@ == b.0@);
    }
    let (oldest, older) = list.next_owned();
    proof_decl! {
        assert(oldest.is_some() && oldest.unwrap().as_ptr() == first.as_ptr());
        let tracked (lease_a, seen_a) = older.get().tracked_unwrap();
        assert(lease_a.0@ == a.0@);
        assert(list.order().len() == 0);
        let tracked done = list.handed_back(&close.0);
        assert(done.stamp() == close.0.element().stamp);
    }
    // SAFETY: Both addresses have been returned with their original leases.
    let new_box = verus_exec_expr! { unsafe { recover_box(second.as_ptr(), Tracked(lease_b), Tracked(seen_b)) } };
    // SAFETY: The older lease is distinct and the traversal is exhausted.
    let old_box = verus_exec_expr! { unsafe { recover_box(first.as_ptr(), Tracked(lease_a), Tracked(seen_a)) } };
    (new_box, old_box)
}

/// Allocate one node per link constructor before closing. Native storage supplies the two distinct
/// aligned addresses. The link identities follow from the acquired permissions.
#[verus_verify(spinoff_prover)]
#[verus_spec(result =>
    ensures result.2.is_some() == (result.0 >= 4 && result.1 >= 4 && result.0 != result.1),
    opens_invariants any
)]
fn closing_constructed_waiters() -> (usize, usize, Option<(Box<Waiter>, Box<Waiter>)>) {
    proof_decl! { let tracked a: Allocation; let tracked b: Allocation; }
    let first = {
        proof_with! { => Tracked(a) }
        waiter(false)
    };
    let second = {
        proof_with! { => Tracked(b) }
        waiter(true)
    };
    let x = first.as_ptr().addr();
    let y = second.as_ptr().addr();
    if x < 4 || y < 4 || x == y {
        // SAFETY: Neither allocation has been offered and both original leases remain live.
        let _a =
            verus_exec_expr! { unsafe { recover_box(first.as_ptr(), Tracked(a.1), Tracked(a.2)) } };
        // SAFETY: The second box still has its own exclusive permission.
        let _b = verus_exec_expr! { unsafe { recover_box(second.as_ptr(), Tracked(b.1), Tracked(b.2)) } };
        return (x, y, None);
    }
    let pair = {
        proof_with! { Tracked(a), Tracked(b) }
        closing_two_waiters_returns_each_nodes_own_link(first, second)
    };
    proof! {
        assert(pair.0.link.id() == b.0@.cell);
        assert(pair.1.link.id() == a.0@.cell);
        assert(pair.0.link.id() != pair.1.link.id());
    }
    (x, y, Some(pair))
}

use crate::sync::take_all::checked::Taken;
use crate::sync::take_all::{checked, head::Head};

verus! {

/// For every registered offer, even with competing sealers, the closed list
/// contains the original pointer exactly when this push won publication.
unsafe fn check_handoff<N: Linked>(
    head: &Head<N>, node: NonNull<N>, input: Tracked<LinkLease<N>>, seen: Tracked<ViewSeen>,
    fresh: Tracked<FreshLink<N>>, Tracked(permit): Tracked<&mut StackAccess<'_>>,
) -> ((accepted, list, record, winner): (bool, Taken<N>, Tracked<Seal>, Tracked<Option<Winner>>))
    requires
        head.wf(), head.null() == ptr::null_mut::<N>(),
        fresh@.binding() == input@.0@, fresh@.registered(head.order_id()),
        old(permit).prepared(head.access_id(), (node.as_ptr().addr(), input@.0@.cell)),
        node.as_ptr().addr() >= 4, owns_link(input@),
        input@.0@.node == node.as_ptr(), seen@@.contains(input@.1.0.thread_view()),
    ensures
        final(permit).ready(head.access_id()),
        final(permit).same_run(*old(permit)),
        record@.element().generation == old(permit).publication().generation,
        record@.instance_id() == head.order_id(),
        accepted == record@.element().pushed.contains(node.as_ptr().addr()),
        list.order().no_duplicates(),
        list.order().contains(node.as_ptr().addr()) == (accepted && winner@.is_some()),
        accepted && winner@.is_some() ==> list.pointers()[node.as_ptr().addr()] == node.as_ptr(),
        accepted && winner@.is_some() ==> list.link_binding(node.as_ptr().addr()).cell == input@.0@.cell,
        winner@.is_none() ==> list.order().len() == 0,
    opens_invariants any
{
    let ghost original = next_pointer(input@);
    let ghost binding = input@.0@;
    // SAFETY: The node and its link remain live under the registered offer.
    let (result, Tracked(admission), Tracked(refusal), _) =
        unsafe { checked::push(head, node, input, seen, fresh, Tracked(&mut *permit)) };
    let attempt = head.begin_seal();
    let (list, receipt, winner, _, _) =
        checked::seal(head, Sealed::Delivered, attempt, Tracked(&mut *permit));
    proof {
        assert(winner@.is_some() == (receipt@.element().winner == attempt@.element()));
        if result.is_ok() {
            let tracked entry = admission.tracked_unwrap();
            head.admission_in_seal(&entry, receipt.borrow());
            if winner@.is_some() {
                crate::sync::take_all::handoff::winning_chain_contains(
                    head, &entry, receipt.borrow(), list.pointers(), node.as_ptr(),
                );
                assert(list.order().to_set().contains(node.as_ptr().addr()));
                assert(list.link_binding(node.as_ptr().addr()).cell == binding.cell);
            }
        } else {
            let tracked (earlier, returned, ready) = refusal.tracked_unwrap();
            head.same_seal(&earlier, receipt.borrow());
            assert(result.unwrap_err() == receipt@.element().reason);
            assert(owns_link(returned) && returned.0@ == binding);
            assert(next_pointer(returned) == original);
            assert(ready@.contains(returned.1.0.thread_view()));
        }
        if winner@.is_none() {
            assert(list.order() =~= Seq::empty());
        }
    }
    (result.is_ok(), list, receipt, winner)
}

} // verus!
