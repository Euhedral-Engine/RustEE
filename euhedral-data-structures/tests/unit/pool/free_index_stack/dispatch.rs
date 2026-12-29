// verus: proven
#![cfg(verus_keep_ghost)]
//! Composition of the tagged outcome with the physical free-index bitmap.

use super::super::{
    ActorPhase, FreeIndexAccess, FreeIndexStack, FreeIndexStackInitial, SlotCustody, ThreadView,
    ViewSeen, WordMutation, constructor_namespaces, padded_get, padded_inner, slot_custody,
};
use crate::pool::banked_lifo::dispatch::{ReadyOnRollover, TaggedStep};
use euhedral_weak_memory::thread_view::group_thread_view_axioms;
use vstd::prelude::*;

verus! {
broadcast use group_thread_view_axioms;
} // verus!

/// The bitmap first reserves the exact link. The head consumes it or hands
/// the reservation back for the cohort path.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(start): Tracked<&FreeIndexStackInitial>, Ghost(created): Ghost<ThreadView>, Tracked(access): Tracked<&mut FreeIndexAccess>
        -> receipt: Tracked<(Ghost<Option<WordMutation>>, Ghost<ThreadView>, Option<TaggedStep>, Option<SlotCustody>, ReadyOnRollover)>
    requires stack.wf(namespace), stack.actor_startup(namespace, start.full, *start, created),
        stack.push_ready(namespace, *start, created), old(access).valid(), old(access).id() == start.access_id(),
    ensures
        final(view)@.contains(old(view)@),
        stack.witnessed_return(idx, out != Ok(false), old(view)@, receipt@.1@, receipt@.0@),
        receipt@.2.is_some() == (out != Ok(false)),
        receipt@.3.is_some() == out.is_err(), receipt@.4.is_some() == out.is_err(),
        receipt@.4.is_some() ==> receipt@.4.unwrap().instance_id() == padded_inner(stack.head).selector_identity().1,
        match out {
            Ok(true) => padded_inner(stack.head).inserted(idx, receipt@.2.unwrap(), receipt@.1@, final(view)@),
            Ok(false) => receipt@.1@ == final(view)@,
            Err(word) => {
                &&& padded_inner(stack.head).rolled_over(word, receipt@.2.unwrap(), final(view)@)
                &&& slot_custody(receipt@.3.unwrap(), stack.link_directory(), stack.slot_actor_id(), idx as nat,
                    ActorPhase::Reserved(idx), final(view)@)
            },
        },
)]
pub(super) fn index_return(stack: &FreeIndexStack, idx: u32) -> Result<bool, u64> {
    proof_decl! {
        let tracked calls = stack.lifo.slot_actor_catalog();
        let tracked invocation = stack.begin_return(idx, namespace, access, start, created);
        access.project_valid();
        start.project_receipt();
        let tracked reserved;
    }
    let accepted = {
        proof_with! { Ghost(namespace), Tracked(&mut *view), Tracked(&mut *access) => Tracked(reserved) }
        stack.try_return(idx)
    };
    proof_decl! { let ghost acquired = view@; }
    if !accepted {
        return {
            proof_decl! {
                let tracked _done = invocation.close(calls, 0);
                let tracked failed = (reserved.2, Ghost(acquired), None, None, None);
            }
            proof_with! { |= Tracked(failed) }
            Ok(false)
        };
    }
    let head = padded_get(&stack.head);
    proof_decl! {
        let tracked (link, actor, raw) = reserved.0.tracked_unwrap();
        let tracked (launched, ready, mut counter) = invocation.authorize_push(calls, actor, idx);
        let tracked ticket = counter.take_gate(calls.id());
        let tracked input = (link, ready, raw);
        let tracked mut roster_access = access.take_roster();
        let tracked pushed;
    }
    let result = {
        proof_with! { Tracked(&mut *view), Ghost(constructor_namespaces(namespace).links), Tracked(&start.actor_census),
        Tracked(input), Tracked(&mut roster_access), Tracked(ticket) => Tracked(pushed) }
        stack.lifo.push_tagged(head, idx)
    };
    proof! { access.put_roster(roster_access); }
    match result {
        Ok(()) => {
            proof_decl! {
                let tracked _done = launched.close(calls, 1);
                let tracked receipt = (reserved.2, Ghost(acquired), Some(pushed.0), pushed.1, None);
            }
            proof_with! { |= Tracked(receipt) }
            Ok(true)
        }
        Err(word) => {
            proof_decl! { let tracked prepared; }
            proof_with! { Tracked(view), Ghost(constructor_namespaces(namespace).links),
            Tracked((pushed.0, pushed.1)), Ghost(Some(idx)) => Tracked(prepared) }
            stack.lifo.start_cohort(head, word);
            proof_decl! { let tracked receipt = (reserved.2, Ghost(acquired), Some(prepared.0), prepared.1, Some(prepared.2)); }
            proof_with! { |= Tracked(receipt) }
            Err(word)
        }
    }
}

/// A successful head removal deposits its own slot in the checkout bitmap.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>,
        Tracked(start): Tracked<&FreeIndexStackInitial>, Ghost(created): Ghost<ThreadView>, Tracked(access): Tracked<&mut FreeIndexAccess>
        -> receipt: Tracked<(TaggedStep, Ghost<ThreadView>, Ghost<Option<WordMutation>>, ReadyOnRollover)>
    requires stack.wf(namespace), stack.actor_startup(namespace, start.full, *start, created),
        stack.push_ready(namespace, *start, created), old(access).valid(), old(access).id() == start.access_id(),
    ensures
        final(view)@.contains(old(view)@),
        receipt@.2@.is_some() == (out.is_ok() && out.unwrap().is_some()),
        receipt@.2@.is_none() ==> receipt@.1@ == final(view)@,
        receipt@.3.is_some() == out.is_err(),
        receipt@.3.is_some() ==> receipt@.3.unwrap().instance_id() == padded_inner(stack.head).selector_identity().1,
        match out {
            Ok(index) => {
                &&& padded_inner(stack.head).popped(index, receipt@.0, old(view)@, receipt@.1@)
                &&& index.is_some() ==> stack.witnessed_checkout(index.unwrap(), receipt@.1@, final(view)@, receipt@.2@.unwrap())
            },
            Err(word) => padded_inner(stack.head).rolled_over(word, receipt@.0, final(view)@),
        },
)]
pub(super) fn index_checkout(stack: &FreeIndexStack) -> Result<Option<u32>, u64> {
    let head = padded_get(&stack.head);
    proof_decl! {
        access.project_valid();
        start.project_receipt();
        let tracked mut roster_access = access.take_roster();
        let tracked calls = stack.lifo.slot_actor_catalog();
        let tracked invocation = calls.public_call(super::super::Operation::IndexPop);
        let tracked (launched, mut counter) = invocation.launch(calls);
        let tracked ticket = counter.take_gate(calls.id());
        let tracked popped;
    }
    let result = {
        proof_with! { Tracked(&mut *view), Ghost(constructor_namespaces(namespace).links),
        Tracked(&start.actor_census), Tracked(&mut roster_access), Tracked(ticket) => Tracked(popped) }
        stack.lifo.pop_tagged(head)
    };
    proof! { access.put_roster(roster_access); }
    proof_decl! { let ghost removed = view@; }
    match result {
        Ok(index) => {
            proof_decl! { let tracked event; }
            let returned = {
                proof_with! { Ghost(namespace), Tracked(view), Tracked(access), Tracked(popped.1) => Tracked(event) }
                stack.finish_checkout(index)
            };
            proof! {
                let tracked _done = launched.close(calls, if index.is_some() { 1 } else { 0 });
            }
            proof_decl! { let tracked receipt = (popped.0, Ghost(removed), event.1, None); }
            proof_with! { |= Tracked(receipt) }
            Ok(returned)
        }
        Err(word) => {
            proof_decl! { let tracked prepared; }
            proof_with! { Tracked(&mut *view), Ghost(constructor_namespaces(namespace).links),
            Tracked((popped.0, popped.1)), Ghost(None) => Tracked(prepared) }
            stack.lifo.start_cohort(head, word);
            proof_decl! { let tracked receipt = (prepared.0, Ghost(view@), Ghost(None), Some(prepared.2)); }
            proof_with! { |= Tracked(receipt) }
            Err(word)
        }
    }
}

/// Either constructor supplies the startup rights for the real public push.
/// An accepted reservation names the published tip even after an intervening pop.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
        -> installed: Ghost<Option<u32>>
    ensures
        installed@ == if out == Some(true) { Some(idx) } else { None },
        out.is_some() ==> out.unwrap() == (!full && idx < capacity),
)]
pub(super) fn constructed_return(capacity: u32, full: bool, idx: u32) -> Option<bool> {
    proof_decl! { let tracked state; }
    let built = if full {
        proof_with! { Ghost(namespace), Tracked(initial) => Tracked(state) }
        FreeIndexStack::new_full(capacity)
    } else {
        proof_with! { Ghost(namespace), Tracked(initial) => Tracked(state) }
        FreeIndexStack::new_empty(capacity)
    };
    if built.is_err() {
        return {
            proof_with! { |= Ghost(None) }
            None
        };
    }
    let stack = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup, _, permission) = state;
        let tracked mut access = permission.tracked_unwrap();
        let tracked start = startup.tracked_unwrap();
        let ghost invoked = view@;
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(receipt) }
        stack.push(idx)
    };
    proof! {
        assert(stack.push_ready(namespace, start, view@));
        assert(stack.pushed(idx, accepted, invoked, view@, receipt));
        assert(receipt.checked_out() == if idx < capacity { Some(accepted) } else { None });
    }
    proof_decl! { let ghost installed = receipt.installed(); let tracked duplicate; }
    let repeated = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(duplicate) }
        stack.push(idx)
    };
    proof! {
        assert(accepted == (!full && idx < capacity));
        assert(!repeated && duplicate.installed().is_none());
    }
    proof_with! { |= Ghost(installed) }
    Some(accepted)
}

/// Both constructors can release their private permission before any operation.
/// Each participant gets its own shared permission and retains its result.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures out.is_some() && idx >= capacity ==> out == Some((false, false)),
)]
pub(super) fn shared_returns(capacity: u32, full: bool, idx: u32) -> Option<(bool, bool)> {
    proof_decl! { let tracked state; }
    let built = if full {
        proof_with! { Ghost(namespace), Tracked(initial) => Tracked(state) }
        FreeIndexStack::new_full(capacity)
    } else {
        proof_with! { Ghost(namespace), Tracked(initial) => Tracked(state) }
        FreeIndexStack::new_empty(capacity)
    };
    if built.is_err() {
        return None;
    }
    let stack = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup, _, permission) = state;
        let tracked start = startup.tracked_unwrap();
        let tracked (mut first, peer) = permission.tracked_unwrap().share();
        let tracked (mut second, spare) = peer.share();
        let tracked one;
        let tracked two;
    }
    let left = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut first), Tracked(&start) => Tracked(one) }
        stack.push(idx)
    };
    let right = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut second), Tracked(&start) => Tracked(two) }
        stack.push(idx)
    };
    proof! {
        assert(!first.private() && !second.private() && !spare.private());
        assert(one.installed() == if left { Some(idx) } else { None });
        assert(two.installed() == if right { Some(idx) } else { None });
    }
    Some((left, right))
}
