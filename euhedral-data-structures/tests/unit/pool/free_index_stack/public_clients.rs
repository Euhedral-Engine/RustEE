// verus: proven
#![cfg(verus_keep_ghost)]
//! Checked public clients for fresh and externally shared FreeIndexStack instances.

use crate::pool::free_index_stack::{
    FreeIndexAccess, FreeIndexPush, FreeIndexStack, FreeIndexStackInitial, InterveningCheckout,
    TransferCounts, WordOp,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

/// Other rights can be in use during either operation. Each bound
/// uses the catalog read at its own last failed comparison.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>,
        Tracked(startup): Tracked<&FreeIndexStackInitial>, Tracked(permission): Tracked<FreeIndexAccess>,
        Ghost(row): Ghost<nat>, Ghost(bank): Ghost<int>
    requires
        stack.wf(namespace), stack.slots() == 70,
        stack.push_ready(namespace, *startup, initial@),
        permission.valid(), permission.id() == startup.access_id(), !permission.private(),
        0 <= bank < 2,
)]
pub(super) fn shared_pin_and_reader_interference(
    stack: &FreeIndexStack,
    idx: u32,
) -> (bool, Option<u32>) {
    proof_decl! {
        let tracked mut view = initial;
        let tracked mut access = permission;
        let ghost before = view@;
        let tracked accepted;
    }
    let published = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(startup) => Tracked(accepted) }
        stack.push(idx)
    };
    proof! {
        if published {
            stack.account_pin(namespace, idx, before, view@, accepted, row);
            let (_, losses) = stack.pin_losses(accepted, row);
            if losses > 0 {
                let payment = stack.pin_read(accepted, row);
                assert(payment.is_some());
                let calls = payment.unwrap();
                assert(losses <= TransferCounts::pin_bound(70, calls.entered));
                assert(TransferCounts::pin_bound(70, 5) == 5826260) by (compute);
                if calls.unfinished <= 2 && losses > 5826260 {
                    calls.pin_returns(70, 2, 3);
                    assert(calls.returned > 3);
                }
            }
        }
    }
    proof_decl! {
        let ghost entered = view@;
        let tracked checkout;
    }
    let popped = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(startup) => Tracked(checkout) }
        stack.pop()
    };
    proof! {
        stack.account_pop_pin(namespace, popped, entered, view@, checkout, row);
        let (_, comparisons) = stack.pop_pin_losses(checkout, row);
        if comparisons > 0 {
            let payment = stack.pop_pin_read(checkout, row);
            assert(payment.is_some());
            assert(comparisons <= TransferCounts::pin_bound(70, payment.unwrap().entered));
        }
        stack.account_gate(namespace, popped, entered, view@, checkout, 0);
        let (failed, payment) = stack.gate_read(checkout, 0);
        let (lost, _) = stack.reader_delays(checkout);
        assert(failed == lost);
        let event = stack.account_reader_delays(namespace, popped, entered, view@, checkout);
        if lost > 2 {
            assert(event.is_some());
            assert(stack.reader_interference(checkout, event.unwrap().0, event.unwrap().1));
        }
        assert(TransferCounts::gate_bound(70, 5) == 6041) by (compute);
        if failed > 6041 {
            assert(payment.is_some());
            let calls = payment.unwrap();
            if calls.unfinished <= 2 {
                calls.gate_returns(70, 2, 3);
                assert(calls.returned > 3);
            }
        }
        stack.account_gate(namespace, popped, entered, view@, checkout, bank);
        let (refusals, payment) = stack.gate_read(checkout, bank);
        assert(refusals > 0 ==> payment.is_some()
            && refusals <= TransferCounts::gate_bound(70, payment.unwrap().entered));
    }
    (published, popped)
}

/// Returns across bitmap words preserve LIFO order through reuse and duplicate refusal.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        out.is_some() ==> out == Some((None, true, Some(65u32), true, false)),
)]
pub(super) fn private_empty_word_boundary_reuse()
-> Option<(Option<u32>, bool, Option<u32>, bool, bool)> {
    proof_decl! { let tracked state; }
    let built = {
        proof_with! { Ghost(namespace), Tracked(initial) => Tracked(state) }
        FreeIndexStack::new_empty(70)
    };
    if built.is_err() {
        return None;
    }
    let stack = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup, _, permission) = state;
        let tracked mut access = permission.tracked_unwrap();
        let tracked start = startup.tracked_unwrap();
        stack.account_initial_bank(namespace);
        assert(stack.initial_bank() == (0nat, 0u64, false));
        let ghost entered = view@;
        let tracked pop_empty_receipt;
    }
    let first_pop = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(pop_empty_receipt) }
        stack.pop()
    };
    proof! {
        assert(first_pop.is_none());
        assert(pop_empty_receipt.removed().is_none());
        let no_pin = stack.account_pop_pin(namespace, first_pop, entered, view@, pop_empty_receipt, 0);
        assert(no_pin.is_none() && stack.pop_pin_losses(pop_empty_receipt, 0) == (0nat, 0nat));
        let event = stack.account_reader_delays(namespace, first_pop, entered, view@, pop_empty_receipt);
        let (lost, outside) = stack.reader_delays(pop_empty_receipt);
        stack.account_gate(namespace, first_pop, entered, view@, pop_empty_receipt, 0);
        assert(stack.gate_read(pop_empty_receipt, 0).0 == lost);
        let (visits, retries, tagged) = stack.reader_visits(pop_empty_receipt);
        let gap = stack.count_reader(first_pop, entered, view@, pop_empty_receipt);
        let (switches, closed, changes) = stack.reader_rank(pop_empty_receipt);
        assert(switches + closed + retries <= changes);
        assert(changes <= 3 || gap.is_some());
        if gap.is_some() {
            assert(stack.missing_reader_edit(pop_empty_receipt, gap.unwrap()));
        }
        assert(visits == retries + if tagged { 1nat } else { 0nat });
        if event.is_some() && event.unwrap().0.is_none() {
            assert(event.unwrap().1 < retries);
        }
        assert(event.is_some() == outside);
    }
    proof_decl! {
        let ghost after = view@;
        let tracked next_empty;
    }
    let next = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(next_empty) }
        stack.pop()
    };
    proof! {
        assert(next.is_none());
        stack.account_empty_checkouts(entered, after, pop_empty_receipt, after, view@, next_empty);
        let (steps, limit, outside) = stack.checkout_progress(pop_empty_receipt, next_empty);
        assert(!outside);
        assert(limit == 1_500);
        assert(steps <= limit);
    }
    proof_decl! { let ghost prior = view@; let tracked accepted; }
    let bottom = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(accepted) }
        stack.push(3)
    };
    proof! {
        assert(bottom);
        stack.account_selector_change(3, prior, view@, accepted);
        let omitted = stack.count_selector(3, prior, view@, accepted);
        let ghost sample = accepted.head().unwrap();
        assert(sample.edits() > 0 && sample.invocation < sample.calls.entered);
        assert(sample.selector.loc() == stack.identity().0 && sample.root.loc() == stack.cohort_location());
        sample.force_returns(70, sample.calls.unfinished, sample.calls.returned);
        assert(sample.edits() + sample.root_edits() <= 632 + 8 * (sample.calls.unfinished + sample.calls.returned));
        assert(sample.edits() + sample.root_edits()
            <= 72 + 8 * (sample.calls.startup + sample.calls.unfinished + sample.calls.returned));
        let (switches, losses, total) = stack.selector_retries(accepted);
        assert(sample.retries == (switches, losses, total));
        assert(switches + losses <= total <= sample.edits());
        assert(total > 0);
        assert(switches + losses <= total);
        assert(total <= 3 || omitted.is_some());
        if omitted.is_some() {
            assert(stack.missing_selector(accepted, omitted.unwrap()));
        }
        let gain = stack.account_pin(namespace, 3, prior, view@, accepted, 0);
        let (proposals, losses) = stack.pin_losses(accepted, 0);
        assert(proposals == if stack.selector_change(accepted).5 { accepted.publication_delays().0 + 1 } else { 0nat });
        assert(losses <= 73 * proposals || gain.is_some());
        if gain.is_some() {
            assert(stack.outside_growth(accepted, 0, gain.unwrap()));
        }
        let (before, after, step, entered, exited, switched, n, outside) = stack.selector_change(accepted);
        assert(n == 1 && !outside);
        assert(before.loc() == stack.identity().0 && after.loc() == stack.identity().0);
        let at = step.load_timestamp;
        assert(after.hist().value(at) != after.hist().value(at + 1));
        stack.account_birth(3, prior, view@, accepted);
        if switched {
            assert(stack.retry_read(accepted).is_some());
            let counts = stack.retry_read(accepted).unwrap();
            let (_, edits, held, claims) = accepted.publication_delays();
            assert(edits <= 351 + 4 * (counts.unfinished + counts.returned));
            assert(proposals <= 352 + 4 * (counts.unfinished + counts.returned) + held + 2 * claims);
            let entries = counts.unfinished + counts.returned;
            assert(proposals <= 352 + 4 * entries + 2 * entries * (353 + 4 * entries));
            assert(proposals <= TransferCounts::attempt_bound(70, counts.entered));
            assert(TransferCounts::attempt_bound(70, 5) == 4102) by (compute);
            if counts.unfinished <= 2 && proposals > 4102 {
                counts.retry_returns(70, 2, 3);
                assert(counts.returned > 3);
            }
            assert(stack.matched_birth(accepted).is_some());
            let (published, birth, row, matched) = stack.matched_birth(accepted).unwrap();
            assert(matched && row + 1 == proposals);
            stack.account_epoch(namespace, 3, prior, view@, accepted, row);
            let (empty, candidate, epoch) = stack.epoch_attempt(accepted, row);
            assert(candidate && epoch.is_some() == empty);
            if empty {
                let (at, installed, misses, sample) = epoch.unwrap();
                assert(at > 0 && installed);
                if misses > 0 {
                    assert(sample.is_some());
                    let calls = sample.unwrap();
                    let n = calls.unfinished + calls.returned;
                    assert(misses <= 2 * n * (353 + 4 * n));
                    if calls.unfinished <= 2 && misses > 3730 {
                        assert(calls.returned > 3) by (nonlinear_arith)
                            requires calls.unfinished <= 2, misses > 3730, misses <= 2 * n * (353 + 4 * n),
                                n == calls.unfinished + calls.returned;
                    }
                }
            }
            if row > 0 {
                stack.account_epoch(namespace, 3, prior, view@, accepted, 0);
                let (started_empty, published_candidate, reserved) = stack.epoch_attempt(accepted, 0);
                if started_empty && published_candidate {
                    assert(reserved.is_some() && !reserved.unwrap().1 && reserved.unwrap().0 > 0);
                }
            }
            assert(published.hist().is_max_timestamp(birth) && published.hist().value(birth) > 0);
            assert(view@.contains(step.store_message_view));
        } else {
            assert(entered.contains(prior) && view@.contains(exited));
            assert(after.hist().value(at + 1) as u32 == 3);
        }
    }
    proof_decl! { let tracked push1_receipt; }
    let pushed_first = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(push1_receipt) }
        stack.push(65)
    };
    proof! {
        assert(pushed_first);
        assert(access.order()[0] == 65);
        assert(!access.checked_out(65));
        assert(!access.all_checked_out(70));
    }
    proof_decl! { let tracked pop_hit_receipt; let ghost pop_start = view@; }
    let second_pop = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(pop_hit_receipt) }
        stack.pop()
    };
    proof! {
        assert(second_pop.is_some());
        let popped_idx = second_pop.unwrap();
        assert(popped_idx == 65);
        stack.account_gate(namespace, second_pop, pop_start, view@, pop_hit_receipt, 1);
        let gain = stack.account_pop_pin(namespace, second_pop, pop_start, view@, pop_hit_receipt, 1);
        let (proposals, comparisons) = stack.pop_pin_losses(pop_hit_receipt, 1);
        assert(proposals == 0 <==> stack.reader_visits(pop_hit_receipt).2);
        assert(comparisons <= 73 * proposals || gain.is_some());
        if gain.is_some() { assert(stack.outside_pop_growth(pop_hit_receipt, 1, gain.unwrap())); }
        assert(access.checked_out(65));
        assert(pop_hit_receipt.checked_out_before() == Some(false));
        assert(pop_hit_receipt.word_location() == Some(stack.bitmap_word_location(65)));
    }
    proof_decl! { let tracked reuse_receipt; }
    let reused = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(reuse_receipt) }
        stack.push(65)
    };
    proof_decl! { let tracked dup_receipt; }
    let duplicate = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(dup_receipt) }
        stack.push(65)
    };
    proof! {
        assert(reused);
        assert(!duplicate);
        assert(dup_receipt.checked_out() == Some(false));
        assert(dup_receipt.before_bits() == dup_receipt.after_bits());
        assert(access.order() =~= seq![65u32, 3u32]);
    }
    let top = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => _ }
        stack.pop()
    };
    proof! {
        assert(top == Some(65));
        assert(access.order() =~= seq![3u32]);
        assert(access.order()[0] == 3);
    }
    let tail = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => _ }
        stack.pop()
    };
    proof! {
        assert(tail == Some(3));
        assert(access.order().len() == 0);
        assert(access.checked_out(3));
        assert(access.checked_out(65));
    }
    Some((first_pop, pushed_first, second_pop, reused, duplicate))
}

/// A nonempty full stack starts at zero and allows exactly one return after checkout.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        out.is_some() ==> {
            let (first_pop, reused, duplicate) = out.unwrap();
            &&& first_pop.is_some() == (capacity > 0)
            &&& first_pop.is_some() ==> first_pop.unwrap() == 0 && reused && !duplicate
        },
)]
pub(super) fn private_full_initial_pop_and_reuse(
    capacity: u32,
) -> Option<(Option<u32>, bool, bool)> {
    proof_decl! { let tracked state; }
    let built = {
        proof_with! { Ghost(namespace), Tracked(initial) => Tracked(state) }
        FreeIndexStack::new_full(capacity)
    };
    if built.is_err() {
        return None;
    }
    let stack = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup, _, permission) = state;
        let tracked mut access = permission.tracked_unwrap();
        let tracked start = startup.tracked_unwrap();
        let tracked pop_receipt;
    }
    proof! {
        if capacity > 0 {
            assert(access.order()[0] == 0);
            assert(!access.checked_out(0));
            assert(!access.all_checked_out(capacity));
        } else {
            assert(access.all_checked_out(capacity));
        }
    }
    let first_pop = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(pop_receipt) }
        stack.pop()
    };
    let Some(idx) = first_pop else {
        return Some((None, false, false));
    };
    proof_decl! { let tracked reuse_receipt; }
    let reused = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(reuse_receipt) }
        stack.push(idx)
    };
    proof_decl! { let tracked dup_receipt; }
    let duplicate = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(dup_receipt) }
        stack.push(idx)
    };
    Some((Some(idx), reused, duplicate))
}

/// A return makes an immediate duplicate fail. After a checkout the same index is reusable.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
        -> witness: Ghost<Option<InterveningCheckout>>
    requires idx < capacity,
    ensures
        out.is_some() == witness@.is_some(),
        out.is_some() ==> {
            let w = witness@.unwrap();
            &&& out == Some((true, false, Some(idx), true))
            &&& w.index() == idx
            &&& w.is_checkout_operation()
            &&& w.sets_exact_bit()
            &&& w.earlier_timestamp() < w.checkout_timestamp() < w.later_timestamp()
        },
)]
pub(super) fn checkout_between_accepted_returns(
    capacity: u32,
    idx: u32,
) -> Option<(bool, bool, Option<u32>, bool)> {
    proof_decl! { let tracked state; }
    let built = {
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
        let tracked start = startup.tracked_unwrap();
        let tracked mut access = permission.tracked_unwrap();
        let ghost first_in = view@;
        let tracked mut first_receipt;
    }
    let first = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(first_receipt) }
        stack.push(idx)
    };
    proof_decl! {
        assert(first);
        let ghost first_out = view@;
        stack.bound_publication_delays(idx, first, first_in, first_out, first_receipt);
        let ghost (failed, edits, held, claims) = first_receipt.publication_delays();
        assert(failed <= edits + held + 2 * claims);
        let tracked refused;
    }
    let duplicate = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(refused) }
        stack.push(idx)
    };
    proof_decl! {
        assert(!duplicate);
        stack.bound_publication_delays(idx, duplicate, first_out, view@, refused);
        assert(refused.publication_delays() == (0nat, 0nat, 0nat, 0nat));
        assert(refused.checked_out() == Some(false));
        assert(refused.before_bits() == refused.after_bits());
        let ghost checkout_in = view@;
        let tracked checkout;
    }
    let popped = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(checkout) }
        stack.pop()
    };
    proof! {
        assert(popped == Some(idx));
        let event = stack.account_publication_checkout(idx, first_in, first_out, first_receipt,
            popped, checkout_in, view@, checkout);
        let (steps, limit, outside) = stack.publication_checkout_progress(first_receipt, first_out, checkout);
        assert(limit == 1_500);
        assert(steps <= limit || outside);
        let (record, epoch) = stack.bitmap_revisions(first_receipt, first_out);
        assert((record > 0) == stack.selector_change(first_receipt).5);
        assert(record == 0 ==> epoch == 0);
        assert(outside || (record <= 52 && epoch <= 52));
        let growth = stack.account_pins(namespace, idx, first_in, first_out, first_receipt,
            popped, checkout_in, view@, checkout);
        let (n, failures) = stack.pin_totals(first_receipt, first_out, checkout);
        assert(n == stack.pin_losses(first_receipt, 0).0 + stack.pop_pin_losses(checkout, 0).0);
        assert(n <= steps + 4 && (n <= 1_504 || outside));
        assert(failures <= (stack.slots() + 3) * n * n || growth.is_some());
        if growth.is_some() {
            assert(growth.unwrap().0 < n);
            assert(stack.unmatched_growth(first_receipt, first_out, checkout, growth.unwrap()));
        }
        if outside {
            assert(event.is_some());
            let (inventory, at) = event.unwrap();
            assert(at > 0);
            assert(stack.unmatched_event(first_receipt, first_out, checkout, inventory, at));
        }
    }
    proof_decl! {
        let ghost second_in = view@;
        let tracked second_receipt;
    }
    let reused = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut access), Tracked(&start) => Tracked(second_receipt) }
        stack.push(idx)
    };
    proof_decl! {
        assert(reused);
        let ghost second_out = view@;
        stack.push_before_pop_timestamp(
            idx, true, first_in, first_out, first_receipt, idx, checkout_in, second_in, checkout,
        );
        ThreadView::contains_refl(second_in);
        stack.pop_before_push_timestamp(
            idx, checkout_in, second_in, checkout, idx, true, second_in, second_out, second_receipt,
        );
        let ghost result: Option<InterveningCheckout>;
    }
    proof! {
        let Ghost(w) = stack.intervening_checkout(
            namespace, idx, first_in, first_out, second_in, second_out,
            &mut first_receipt, &second_receipt,
        );
        assert(w.earlier_timestamp() == first_receipt.modification_timestamp().unwrap());
        assert(w.later_timestamp() == second_receipt.modification_timestamp().unwrap());
        assert(w.location() == stack.bitmap_word_location(idx));
        assert(w.log_id() == stack.word_log_id(idx));
        assert(w.checkout_step().op == WordOp::Checkout);
        assert(w.checkout_step().bit == (idx & 63));
        assert(stack.witnessed_intervening_checkout(idx, first_receipt, second_receipt, w));
        let k = w.checkout_timestamp();
        assert(second_receipt.word_steps().unwrap()[k] == w.checkout_step());
        assert(second_receipt.word_history().unwrap().value(k) == w.after_bits());
        result = Some(w);
    }
    proof_with! { |= Ghost(result) }
    Some((first, duplicate, popped, reused))
}

/// Private-to-shared transition: two distinct successful returns of `idx` to one stack derive
/// an intervening checkout of `idx` strictly between them in bitmap modification order,
/// without caller-supplied history or distinctness assumptions. A refused in-range second return
/// leaves the bitmap word unchanged.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
        -> witness: Ghost<Option<InterveningCheckout>>
    ensures
        out.is_some() ==> {
            let (left, right) = out.unwrap();
            &&& witness@.is_some() == (left && right)
            &&& (left && right) ==> {
                let w = witness@.unwrap();
                &&& idx < capacity
                &&& w.index() == idx
                &&& w.is_checkout_operation()
                &&& w.sets_exact_bit()
                &&& w.earlier_timestamp() < w.checkout_timestamp() < w.later_timestamp()
            }
        },
)]
pub(super) fn shared_intervening_checkout_from_two_returns(
    capacity: u32,
    full: bool,
    idx: u32,
) -> Option<(bool, bool)> {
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
        let tracked start = startup.tracked_unwrap();
        let tracked (mut first_access, second_access_init) = permission.tracked_unwrap().share();
        // Start a competing return and stop it before its first bitmap operation.
        let tracked (standby, second_access_init) = second_access_init.share();
        let tracked pending = stack.begin_return(idx, namespace, &standby, &start, view@);
        let tracked mut second_access = second_access_init;
        let ghost first_in = view@;
        let tracked mut first_receipt;
    }
    let left = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut first_access), Tracked(&start) => Tracked(first_receipt) }
        stack.push(idx)
    };
    proof_decl! {
        let ghost counts = stack.during_return(&pending, idx, left, &first_receipt);
        assert(counts.entered >= 2 && counts.unfinished >= 1 && counts.returned >= 1);
        assert(counts.published + counts.withdrawn
            <= 2 * (counts.startup + counts.unfinished + counts.returned));
        assert(counts.published + counts.withdrawn
            <= 2 * (stack.startup_limit() + counts.unfinished + counts.returned));
        assert(first_receipt.done.value().banked == left);
        let ghost first_out = view@;
        let tracked checkout;
    }
    let _popped = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut first_access), Tracked(&start) => Tracked(checkout) }
        stack.pop()
    };
    proof_decl! {
        let ghost second_in = view@;
        let tracked second_receipt;
    }
    let right = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut second_access), Tracked(&start) => Tracked(second_receipt) }
        stack.push(idx)
    };
    proof_decl! {
        let ghost second_out = view@;
        let ghost derived: Option<InterveningCheckout>;
    }
    proof! {
        if left && right {
            assert(second_in.contains(first_out));
            stack.push_before_push_timestamp(
                idx, true, first_in, first_out, first_receipt,
                idx, true, second_in, second_out, second_receipt,
            );
            let Ghost(w) = stack.intervening_checkout(
                namespace, idx, first_in, first_out, second_in, second_out,
                &mut first_receipt, &second_receipt,
            );
            assert(w.earlier_timestamp() == first_receipt.modification_timestamp().unwrap());
            assert(w.later_timestamp() == second_receipt.modification_timestamp().unwrap());
            assert(w.location() == stack.bitmap_word_location(idx));
            assert(w.log_id() == stack.word_log_id(idx));
            assert(w.checkout_step().op == WordOp::Checkout);
            assert(w.checkout_step().bit == (idx & 63));
            assert(stack.witnessed_intervening_checkout(idx, first_receipt, second_receipt, w));
            let k = w.checkout_timestamp();
            assert(second_receipt.word_steps().unwrap()[k] == w.checkout_step());
            assert(second_receipt.word_history().unwrap().value(k) == w.after_bits());
            derived = Some(w);
        } else {
            if left && !right {
                assert(idx < capacity);
                assert(second_receipt.checked_out() == Some(false));
                assert(second_receipt.installed().is_none());
                assert(second_receipt.before_bits() == second_receipt.after_bits());
            }
            derived = None;
        }
    }
    proof_with! { |= Ghost(derived) }
    Some((left, right))
}

/// Shared callers derive `no_checkout_between` and duplicate refusal without assuming it:
/// both when two returns are adjacent in modification order (`t2 == t1 + 1`) and when the sole
/// intermediate step (`t1 + 1`) is an observed same-word operation on a different index.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
)]
pub(super) fn shared_duplicate_and_distinct_checkouts(
    capacity: u32,
    idx: u32,
    other_idx: u32,
) -> Option<(Option<u32>, Option<u32>)> {
    proof_decl! { let tracked state; }
    let built = {
        proof_with! { Ghost(namespace), Tracked(initial) => Tracked(state) }
        FreeIndexStack::new_full(capacity)
    };
    if built.is_err() {
        return None;
    }
    let stack = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup, _, permission) = state;
        let tracked start = startup.tracked_unwrap();
        let tracked (mut left_access, peer) = permission.tracked_unwrap().share();
        let tracked (mut right_access, peer2) = peer.share();
        let tracked (mut push_access, mut mid_access) = peer2.share();
        let ghost p1_in = view@;
        let tracked mut pop1;
    }
    let first = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut left_access), Tracked(&start) => Tracked(pop1) }
        stack.pop()
    };
    proof_decl! {
        let ghost p1_out = view@;
        let ghost p2_in = view@;
        let tracked pop2;
    }
    let second = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut right_access), Tracked(&start) => Tracked(pop2) }
        stack.pop()
    };
    proof_decl! {
        let ghost p2_out = view@;
        let ghost r1_in = view@;
        let tracked ret1;
    }
    let ok1 = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut push_access), Tracked(&start) => Tracked(ret1) }
        stack.push(idx)
    };
    proof_decl! {
        let ghost r1_out = view@;
        let ghost mid_in = view@;
        let tracked mid_ret;
    }
    let mid_ok = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut mid_access), Tracked(&start) => Tracked(mid_ret) }
        stack.push(other_idx)
    };
    proof_decl! {
        let ghost mid_out = view@;
        let ghost r2_in = view@;
        let tracked ret2;
    }
    let ok2 = {
        proof_with! { Ghost(namespace), Tracked(&mut view), Tracked(&mut left_access), Tracked(&start) => Tracked(ret2) }
        stack.push(idx)
    };
    proof! {
        let r2_out = view@;
        if let (Some(a), Some(b)) = (first, second) {
            if a / 64 == b / 64 {
                ThreadView::contains_refl(p1_out);
                stack.distinct_checkouts(namespace, a, b, p1_in, p1_out, p2_in, p2_out, &mut pop1, &pop2);
                stack.pop_before_pop_timestamp(a, p1_in, p1_out, pop1, b, p2_in, p2_out, pop2);
                assert(pop1.modification_timestamp().unwrap() < pop2.modification_timestamp().unwrap());
            }
        }
        if ok1 {
            // Case 1: adjacent timestamps (t2 == t1 + 1) immediately derive no_checkout_between.
            stack.project_pushed(idx, true, r1_in, r1_out, ret1);
            stack.project_pushed(idx, ok2, r2_in, r2_out, ret2);
            let t1 = ret1.modification_timestamp().unwrap();
            let t2 = ret2.modification_timestamp().unwrap();
            if t2 == t1 + 1 {
                assert(stack.no_checkout_between(idx, ret1, ret2));
                stack.no_checkout_refuses_duplicate(
                    namespace, idx, r1_in, r1_out, r2_in, r2_out, ok2, &ret1, &ret2,
                );
                assert(!ok2);
            }
            // Case 2: single intermediate step at t1 + 1 is an observed same-word return on other_idx.
            if other_idx < capacity && other_idx / 64 == idx / 64 {
                ThreadView::contains_refl(r1_out);
                ThreadView::contains_refl(mid_out);
                stack.push_before_push_timestamp(
                    idx, true, r1_in, r1_out, ret1,
                    other_idx, mid_ok, mid_in, mid_out, mid_ret,
                );
                stack.push_before_push_timestamp(
                    other_idx, mid_ok, mid_in, mid_out, mid_ret,
                    idx, ok2, r2_in, r2_out, ret2,
                );
                let tm = mid_ret.modification_timestamp().unwrap();
                assert(t1 < tm < t2);
                if t2 == t1 + 2 {
                    assert(tm == t1 + 1);
                    stack.project_pushed(other_idx, mid_ok, mid_in, mid_out, mid_ret);
                    stack.agree_push_steps(
                        other_idx, mid_ok, mid_in, mid_out,
                        idx, ok2, r2_in, r2_out, &mid_ret, &ret2,
                    );
                    assert(ret2.word_steps().unwrap()[tm] == mid_ret.word_step().unwrap());
                    assert(ret2.word_steps().unwrap()[tm].op == WordOp::Return);
                    assert(stack.no_checkout_between(idx, ret1, ret2));
                    stack.no_checkout_refuses_duplicate(
                        namespace, idx, r1_in, r1_out, r2_in, r2_out, ok2, &ret1, &ret2,
                    );
                    assert(!ok2);
                }
            }
        }
    }
    Some((first, second))
}

verus! {

/// External lemma: happens-before on same-word pushes orders modification timestamps and
/// adjacent timestamps derive `no_checkout_between` and duplicate refusal without assumptions.
proof fn external_same_word_adjacent_push_refuses_duplicate(
    stack: &FreeIndexStack, namespace: int, idx: u32,
    r1_in: ThreadView, r1_out: ThreadView,
    r2_in: ThreadView, r2_out: ThreadView,
    ok2: bool,
    tracked ret1: &FreeIndexPush<'_>, tracked ret2: &FreeIndexPush<'_>,
)
    requires
        stack.wf(namespace),
        idx < stack.slots(),
        stack.pushed(idx, true, r1_in, r1_out, *ret1),
        stack.pushed(idx, ok2, r2_in, r2_out, *ret2),
        r2_in.contains(r1_out),
        ret2.modification_timestamp() == Some((ret1.modification_timestamp().unwrap() + 1) as nat),
    ensures
        ret1.modification_timestamp().is_some(),
        ret2.modification_timestamp().is_some(),
        ret1.modification_timestamp().unwrap() < ret2.modification_timestamp().unwrap(),
        stack.no_checkout_between(idx, *ret1, *ret2),
        !ok2,
{
    stack.project_pushed(idx, true, r1_in, r1_out, *ret1);
    stack.project_pushed(idx, ok2, r2_in, r2_out, *ret2);
    stack.push_before_push_timestamp(idx, true, r1_in, r1_out, *ret1, idx, ok2, r2_in, r2_out, *ret2);
    assert(stack.no_checkout_between(idx, *ret1, *ret2));
    stack.no_checkout_refuses_duplicate(namespace, idx, r1_in, r1_out, r2_in, r2_out, ok2, ret1, ret2);
}

/// External lemma: a single intermediate checkout of a DIFFERENT index `other != idx` in the
/// same word still derives `no_checkout_between(idx, ...)` and refuses duplicate return of `idx`.
proof fn external_same_word_other_bit_checkout_still_refuses_duplicate(
    stack: &FreeIndexStack, namespace: int, idx: u32, other: u32,
    r1_in: ThreadView, r1_out: ThreadView,
    p_in: ThreadView, p_out: ThreadView,
    r2_in: ThreadView, r2_out: ThreadView,
    ok2: bool,
    tracked ret1: &FreeIndexPush<'_>,
    tracked mid_pop: &crate::pool::free_index_stack::FreeIndexPop,
    tracked ret2: &FreeIndexPush<'_>,
)
    requires
        stack.wf(namespace),
        idx < stack.slots(),
        other != idx,
        other / 64 == idx / 64,
        stack.pushed(idx, true, r1_in, r1_out, *ret1),
        stack.popped(Some(other), p_in, p_out, *mid_pop),
        stack.pushed(idx, ok2, r2_in, r2_out, *ret2),
        p_in.contains(r1_out),
        r2_in.contains(p_out),
        ret2.modification_timestamp() == Some((ret1.modification_timestamp().unwrap() + 2) as nat),
    ensures
        stack.no_checkout_between(idx, *ret1, *ret2),
        !ok2,
{
    stack.project_pushed(idx, true, r1_in, r1_out, *ret1);
    stack.project_popped(Some(other), p_in, p_out, *mid_pop);
    stack.project_pushed(idx, ok2, r2_in, r2_out, *ret2);
    stack.push_before_pop_timestamp(idx, true, r1_in, r1_out, *ret1, other, p_in, p_out, *mid_pop);
    stack.pop_before_push_timestamp(other, p_in, p_out, *mid_pop, idx, ok2, r2_in, r2_out, *ret2);
    let t1 = ret1.modification_timestamp().unwrap();
    let tm = mid_pop.modification_timestamp().unwrap();
    let t2 = ret2.modification_timestamp().unwrap();
    assert(tm == t1 + 1);
    assert((other & 63) != (idx & 63)) by (bit_vector)
        requires other != idx, other / 64 == idx / 64;
    stack.agree_pop_push_steps(other, p_in, p_out, idx, ok2, r2_in, r2_out, mid_pop, ret2);
    assert(ret2.word_steps().unwrap()[tm] == mid_pop.word_step().unwrap());
    assert(stack.no_checkout_between(idx, *ret1, *ret2));
    stack.no_checkout_refuses_duplicate(namespace, idx, r1_in, r1_out, r2_in, r2_out, ok2, ret1, ret2);
}

} // verus!
