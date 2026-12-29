// verus: proven
#![cfg(verus_keep_ghost)]
//! Checked external-style public clients for SizeClassPool starting strictly from public constructors.

use crate::pool::size_class_pool::{
    CreditRequest, LedgerKey, SizeClassPool, SizeClassPoolAccess, SizeClassPoolCapacityError,
    SizeClassPoolGroup, SizeClassPoolInitial, class_slots_of, tally,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

/// Private round-trip across two classes, invalid class refusal, full u64 domain (0 and u64::MAX),
/// slot reuse after pop, and distinct withdrawal stamps matching each push publication.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        out.is_some() ==> out == Some((
            None,
            Err(777u64),
            Ok(()),
            Ok(()),
            Some(0u64),
            None,
            Ok(()),
            Some(42u64),
            Some(u64::MAX),
        )),
)]
pub(super) fn private_round_trip_class_isolation_and_reuse() -> Option<(
    Option<u64>,
    Result<(), u64>,
    Result<(), u64>,
    Result<(), u64>,
    Option<u64>,
    Option<u64>,
    Result<(), u64>,
    Option<u64>,
    Option<u64>,
)> {
    proof_decl! { let tracked built_state; }
    let built = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(built_state) }
        SizeClassPool::<2>::with_max_entries(6)
    };
    if built.is_err() {
        return None;
    }
    let pool = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup_opt, _) = built_state;
        let tracked mut startup = startup_opt.tracked_unwrap();
        pool.project_started(6, base, view@, startup);
        let ghost before_take = startup;
        let tracked mut access = startup.take_access();
        pool.ready_after_take_access(6, base, view@, before_take, startup);

        let ghost before_r0 = startup;
        let tracked r0 = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(6, base, view@, before_r0, startup);
        let tracked pop0_receipt;
    }
    let pop_empty = {
        proof_with! { Ghost(6usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(r0) => Tracked(pop0_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(pop_empty.is_none());
        let tracked r_unused = pop0_receipt.rights;

        // Invalid class refuses untouched and leaves credit call unspent.
        let ghost before_inv = startup;
        let tracked inv_call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(6, base, view@, before_inv, startup);
        let tracked inv_receipt;
    }
    let invalid_push = {
        proof_with! { Ghost(6usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(inv_call) => Tracked(inv_receipt) }
        pool.push(2, 777)
    };
    proof_decl! {
        assert(invalid_push == Err(777u64));
        let tracked unspent = inv_receipt.invalid.tracked_unwrap();

        // Push 0u64 onto class 0.
        let ghost before_p1 = startup;
        let tracked c1 = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(6, base, view@, before_p1, startup);
        let tracked p1_receipt;
    }
    let push_zero = {
        proof_with! { Ghost(6usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(c1) => Tracked(p1_receipt) }
        pool.push(0, 0u64)
    };
    proof_decl! {
        if push_zero.is_err() {
            pool.unspent_refusal_bound(base, &startup, p1_receipt.credit.tracked_borrow(), &unspent);
            assert(false);
        }
        assert(push_zero == Ok(()));
        let tracked pub1 = p1_receipt.publication.tracked_unwrap();
        let ghost sample = pub1.head().unwrap();
        assert(sample.charged(6) && sample.ordinal == 0);
        assert(sample.selector.loc() == pool.class_head_identity(0).0);
        assert(sample.root.loc() == pool.class_cohort(0));
        assert(sample.edits() > 0 && sample.calls.unfinished > 0);
        sample.force_returns(6, sample.calls.unfinished, sample.calls.returned);
        assert(sample.edits() + sample.root_edits()
            <= 8 + 8 * (sample.calls.startup + sample.calls.unfinished + sample.calls.returned));
        let ghost slot1 = p1_receipt.slot.unwrap();
        access.unique_class_entry(0, slot1 as nat);

        // Push u64::MAX onto class 1.
        let ghost before_p2 = startup;
        let tracked c2 = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(6, base, view@, before_p2, startup);
        let tracked p2_receipt;
    }
    let push_max = {
        proof_with! { Ghost(6usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(c2) => Tracked(p2_receipt) }
        pool.push(1, u64::MAX)
    };
    proof_decl! {
        if push_max.is_err() {
            pool.unspent_refusal_bound(base, &startup, p2_receipt.credit.tracked_borrow(), &unspent);
            assert(false);
        }
        assert(push_max == Ok(()));
        let tracked pub2 = p2_receipt.publication.tracked_unwrap();
        let ghost slot2 = p2_receipt.slot.unwrap();
        access.unique_class_entry(0, slot1 as nat);
        access.unique_class_entry(1, slot2 as nat);

        // Pop class 0: must yield exact 0u64 while leaving class 1 intact.
        let tracked pop1_receipt;
    }
    let pop_zero = {
        proof_with! { Ghost(6usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(r_unused) => Tracked(pop1_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(pop_zero.is_some());
        let tracked mut e1 = pop1_receipt.entry.tracked_unwrap();
        assert(e1.slot() == slot1 && e1.stamp() == pub1.stamp());
        e1.agrees_with_publication(&pub1);
        assert(pop_zero == Some(0u64));
        assert(access.class_slots(0).is_empty());
        access.class_count_zero_iff_empty(0);
        access.unique_class_entry(1, slot2 as nat);

        // Second pop on class 0 must return None.
        let ghost before_r2 = startup;
        let tracked r2 = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(6, base, view@, before_r2, startup);
        let tracked pop2_receipt;
    }
    let pop_zero_again = {
        proof_with! { Ghost(6usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(r2) => Tracked(pop2_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(pop_zero_again.is_none());
        let tracked r2_keep = pop2_receipt.rights;

        // Reuse: push 42u64 onto class 0.
        let ghost before_p3 = startup;
        let tracked c3 = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(6, base, view@, before_p3, startup);
        let tracked p3_receipt;
    }
    let push_reuse = {
        proof_with! { Ghost(6usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(c3) => Tracked(p3_receipt) }
        pool.push(0, 42u64)
    };
    proof_decl! {
        if push_reuse.is_err() {
            pool.unspent_refusal_bound(base, &startup, p3_receipt.credit.tracked_borrow(), &unspent);
            assert(false);
        }
        assert(push_reuse == Ok(()));
        let tracked pub3 = p3_receipt.publication.tracked_unwrap();
        let ghost slot3 = p3_receipt.slot.unwrap();
        access.unique_class_entry(0, slot3 as nat);
        access.unique_class_entry(1, slot2 as nat);

        let tracked pop3_receipt;
    }
    let pop_reuse = {
        proof_with! { Ghost(6usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(r2_keep) => Tracked(pop3_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(pop_reuse.is_some());
        let tracked mut e3 = pop3_receipt.entry.tracked_unwrap();
        assert(e3.slot() == slot3 && e3.stamp() == pub3.stamp());
        e3.agrees_with_publication(&pub3);
        e1.distinct_from(&e3);
        assert(pop_reuse == Some(42u64));
        access.unique_class_entry(1, slot2 as nat);

        let ghost before_r4 = startup;
        let tracked r4 = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(6, base, view@, before_r4, startup);
        let tracked pop4_receipt;
    }
    let pop_max = {
        proof_with! { Ghost(6usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(r4) => Tracked(pop4_receipt) }
        pool.pop(1)
    };
    proof! {
        assert(pop_max.is_some());
        let tracked e2 = pop4_receipt.entry.tracked_unwrap();
        assert(e2.slot() == slot2 && e2.stamp() == pub2.stamp());
        e2.agrees_with_publication(&pub2);
        e1.distinct_from(&e2);
        e3.distinct_from(&e2);
        assert(pop_max == Some(u64::MAX));
    }
    Some((
        pop_empty,
        invalid_push,
        push_zero,
        push_max,
        pop_zero,
        pop_zero_again,
        push_reuse,
        pop_reuse,
        pop_max,
    ))
}

/// Full capacity refusal (`max_entries == 1`) returns `Err(value)` untouched and zero-class pool
/// (`CLASSES == 0`) refuses every push and yields nothing on pop and drain.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        out.is_some() ==> out == Some((Ok(()), Err(v2), Some(v1), None, Err(v1), None)),
)]
pub(super) fn private_full_capacity_and_zero_classes(
    v1: u64,
    v2: u64,
) -> Option<(
    Result<(), u64>,
    Result<(), u64>,
    Option<u64>,
    Option<u64>,
    Result<(), u64>,
    Option<u64>,
)> {
    proof_decl! { let tracked state1; }
    let built1 = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(state1) }
        SizeClassPool::<1>::with_max_entries(1)
    };
    if built1.is_err() {
        return None;
    }
    let pool1 = built1.unwrap();
    proof_decl! {
        let tracked (mut view, startup_opt1, _) = state1;
        let tracked mut startup1 = startup_opt1.tracked_unwrap();
        pool1.project_started(1, base, view@, startup1);
        let ghost before_take1 = startup1;
        let tracked mut access1 = startup1.take_access();
        pool1.ready_after_take_access(1, base, view@, before_take1, startup1);

        let ghost before_c1 = startup1;
        let tracked c1 = pool1.issue_credit(base, &mut startup1, CreditRequest::Reserve);
        pool1.ready_after_update(1, base, view@, before_c1, startup1);
        let tracked p1_receipt;
    }
    let p1 = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup1), Tracked(&mut access1), Tracked(c1) => Tracked(p1_receipt) }
        pool1.push(0, v1)
    };
    proof_decl! {
        if p1.is_err() {
            pool1.refusal_bound(base, &startup1, p1_receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(p1 == Ok(()));
        let ghost slot1 = p1_receipt.slot.unwrap();
        assert(slot1 == 0);
        access1.unique_class_entry(0, 0);

        // Pool is at capacity 1: second push must fail with Err(v2).
        let ghost before_c2 = startup1;
        let tracked c2 = pool1.issue_credit(base, &mut startup1, CreditRequest::Reserve);
        pool1.ready_after_update(1, base, view@, before_c2, startup1);
        let tracked p2_receipt;
    }
    let p2 = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup1), Tracked(&mut access1), Tracked(c2) => Tracked(p2_receipt) }
        pool1.push(0, v2)
    };
    proof_decl! {
        if p2.is_ok() {
            access1.live_bound();
            assert(false);
        }
        assert(p2 == Err(v2));
        assert(p2_receipt.full());

        let ghost before_r1 = startup1;
        let tracked r1 = pool1.issue_return_rights(base, &mut startup1, 1);
        pool1.ready_after_update(1, base, view@, before_r1, startup1);
        let tracked pop1_receipt;
    }
    let pop1 = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup1), Tracked(&mut access1), Tracked(r1) => Tracked(pop1_receipt) }
        pool1.pop(0)
    };
    proof_decl! {
        assert(pop1 == Some(v1));
        assert(access1.class_slots(0).is_empty());
        access1.class_count_zero_iff_empty(0);

        let ghost before_r2 = startup1;
        let tracked r2 = pool1.issue_return_rights(base, &mut startup1, 1);
        pool1.ready_after_update(1, base, view@, before_r2, startup1);
        let tracked pop2_receipt;
    }
    let pop2 = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup1), Tracked(&mut access1), Tracked(r2) => Tracked(pop2_receipt) }
        pool1.pop(0)
    };
    proof_decl! {
        assert(pop2.is_none());
        let tracked state0;
    }
    let built0 = {
        proof_with! { Ghost(base + 100), Tracked(view) => Tracked(state0) }
        SizeClassPool::<0>::with_max_entries(2)
    };
    if built0.is_err() {
        return None;
    }
    let pool0 = built0.unwrap();
    proof_decl! {
        let tracked (mut view0, startup_opt0, _) = state0;
        let tracked mut startup0 = startup_opt0.tracked_unwrap();
        pool0.project_started(2, base + 100, view0@, startup0);
        let ghost before_take0 = startup0;
        let tracked mut access0 = startup0.take_access();
        pool0.ready_after_take_access(2, base + 100, view0@, before_take0, startup0);

        let ghost before_c0 = startup0;
        let tracked c0 = pool0.issue_credit(base + 100, &mut startup0, CreditRequest::Reserve);
        pool0.ready_after_update(2, base + 100, view0@, before_c0, startup0);
        let tracked p0_receipt;
    }
    let p0 = {
        proof_with! { Ghost(2usize), Ghost(base + 100), Tracked(&mut view0), Tracked(&startup0), Tracked(&mut access0), Tracked(c0) => Tracked(p0_receipt) }
        pool0.push(0, v1)
    };
    proof_decl! {
        assert(p0 == Err(v1));
        assert(p0_receipt.invalid_class());
        let ghost before_r0 = startup0;
        let tracked r0 = pool0.issue_return_rights(base + 100, &mut startup0, 0);
        pool0.ready_after_update(2, base + 100, view0@, before_r0, startup0);
        let tracked pop0_receipt;
    }
    let pop0 = {
        proof_with! { Ghost(2usize), Ghost(base + 100), Tracked(&mut view0), Tracked(&startup0), Tracked(&mut access0), Tracked(r0) => Tracked(pop0_receipt) }
        pool0.pop(0)
    };
    proof_decl! {
        let tracked drain0_receipt;
    }
    let sink = verus_exec_expr! { |_v: u64| {} };
    {
        proof_with! { Ghost(2usize), Ghost(base + 100), Tracked(&mut view0), Tracked(&startup0), Tracked(&mut access0), Tracked(pop0_receipt.rights) => Tracked(drain0_receipt) }
        pool0.drain_class(0, sink);
    }
    proof! {
        assert(drain0_receipt.order.len() == 0);
    }
    Some((p1, p2, pop1, pop2, p0, pop0))
}

/// Draining duplicate values from a default pool leaves another class intact.
#[verus_verify]
#[verus_spec(out =>
    ensures out == (SizeClassPool::<2>::DEFAULT_MAX_ENTRIES, None, Some(other)),
)]
pub(super) fn default_drains_duplicates_and_preserves_other_classes(
    dup: u64,
    other: u64,
) -> (usize, Option<u64>, Option<u64>) {
    let mut pool = SizeClassPool::<2>::default();
    let default_cap = pool.max_entries();
    proof_decl! { let tracked created = pool.take_default_startup(); }
    proof_decl! {
        let ghost base = 0int;
        let ghost cap = SizeClassPool::<2>::DEFAULT_MAX_ENTRIES;
        let tracked (mut view, mut startup) = created;
        pool.project_started(cap, base, view@, startup);
        let ghost before_take = startup;
        let tracked mut access = startup.take_access();
        pool.ready_after_take_access(cap, base, view@, before_take, startup);

        let ghost before_c1 = startup;
        let tracked c1 = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before_c1, startup);
        let tracked p1_receipt;
    }
    let p1 = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(c1) => Tracked(p1_receipt) }
        pool.push(0, dup)
    };
    proof_decl! {
        if p1.is_err() {
            pool.refusal_bound(base, &startup, p1_receipt.credit.tracked_borrow());
            assert(false);
        }
    }
    proof! {
        let (started, updates, admissions, edits) = pool.admission_counts(
            base, &startup, p1_receipt.credit.tracked_borrow());
        let totals = access.class_transfer_counts(0);
        assert(totals.published >= totals.withdrawn + 1);
        assert(totals.published <= totals.startup + totals.returned + totals.unfinished);
        assert(p1_receipt.credit.unwrap().element().1 == started + 1);
        assert(updates == 1 && admissions == 1 && edits <= 2);
    }
    proof_decl! {
        let ghost s1 = p1_receipt.slot.unwrap();

        let ghost before_c2 = startup;
        let tracked c2 = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before_c2, startup);
        let tracked p2_receipt;
    }
    let p2 = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(c2) => Tracked(p2_receipt) }
        pool.push(0, dup)
    };
    proof_decl! {
        if p2.is_err() {
            pool.refusal_bound(base, &startup, p2_receipt.credit.tracked_borrow());
            assert(false);
        }
        let ghost s2 = p2_receipt.slot.unwrap();
        assert(s1 != s2);

        let ghost before_c3 = startup;
        let tracked c3 = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before_c3, startup);
        let tracked p3_receipt;
    }
    let p3 = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(c3) => Tracked(p3_receipt) }
        pool.push(1, other)
    };
    proof_decl! {
        if p3.is_err() {
            pool.refusal_bound(base, &startup, p3_receipt.credit.tracked_borrow());
            assert(false);
        }
        let ghost s3 = p3_receipt.slot.unwrap();
        assert(access.class_slots(0) =~= Set::empty().insert(s1 as nat).insert(s2 as nat));
        assert(access.class_count(0) == 2);
        access.unique_class_entry(1, s3 as nat);

        let ghost before_drain_r = startup;
        let tracked drain_rights = pool.issue_return_rights(base, &mut startup, cap as nat);
        pool.ready_after_update(cap, base, view@, before_drain_r, startup);
        let tracked mut drain_receipt;
    }
    let consume = verus_exec_expr! { |_v: u64| {} };
    {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(drain_rights) => Tracked(drain_receipt) }
        pool.drain_class(0, consume);
    }
    proof_decl! {
        assert(drain_receipt.order.len() == 2);
        let ghost d0 = drain_receipt.order[0] as nat;
        let ghost d1 = drain_receipt.order[1] as nat;
        assert(d0 != d1);
        assert(d0 == s1 as nat || d0 == s2 as nat);
        assert(d1 == s1 as nat || d1 == s2 as nat);
        assert(drain_receipt.values[0] == dup && drain_receipt.values[1] == dup);
        assert(drain_receipt.values =~= seq![dup, dup]);
        assert(drain_receipt.delivered =~= seq![dup, dup]);
        let tracked mut e0 = drain_receipt.entries.tracked_remove(d0);
        let tracked e1 = drain_receipt.entries.tracked_remove(d1);
        e0.distinct_from(&e1);
        assert(e0.class() == 0 && e0.value() == dup);
        assert(e1.class() == 0 && e1.value() == dup);
        assert(access.class_slots(0).is_empty());
        access.class_count_zero_iff_empty(0);
        access.unique_class_entry(1, s3 as nat);

        let tracked pop0_receipt;
    }
    let pop_after_drain = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(drain_receipt.rights) => Tracked(pop0_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(pop_after_drain.is_none());
        let tracked pop1_receipt;
    }
    let pop_other = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(pop0_receipt.rights) => Tracked(pop1_receipt) }
        pool.pop(1)
    };
    proof! {
        assert(pop_other == Some(other));
    }
    (default_cap, pop_after_drain, pop_other)
}

/// Independent workers can compare installation receipts without passing a
/// proof between calls. Either worker may have won the second head update.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures out == Some(value),
)]
pub(super) fn independent_workers_pop_the_last_installed_occurrence(value: u64) -> Option<u64> {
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
        let ghost start = left.observation();
        pool.ready_after_take_access(cap, base, view@, before_take, startup);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut left), Tracked(call) => Tracked(receipt) }
        pool.push(0, value)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        let ghost slot1 = receipt.slot.unwrap() as nat;
        let ghost stamp1 = receipt.publication.unwrap().stamp();
        let ghost seen1 = left.observation();
        assert(seen1.revision > start.revision);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut right), Tracked(call) => Tracked(receipt) }
        pool.push(0, value)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        let ghost slot2 = receipt.slot.unwrap() as nat;
        let ghost stamp2 = receipt.publication.unwrap().stamp();
        let ghost seen2 = right.observation();
        assert(seen2.revision > start.revision);
        assert(seen1.author != seen2.author);
        let tracked group = group.join(right).join(left);
        assert(seen2.compatible(seen1));
        assert(seen1.revision != seen2.revision);
        let tracked mut access = group.finish();
        assert(group.observation().revision == 2);
        let ghost latest = if seen1.revision == 2 { seen1 } else { seen2 };
        let ghost slot = if seen1.revision == 2 { slot1 } else { slot2 };
        let ghost stamp = if seen1.revision == 2 { stamp1 } else { stamp2 };
        assert(latest.revision == 2);
        let ghost before_pop = access;
        let ghost installed = access.order(0);
        assert(installed == latest.orders[0]);
        assert(!latest.prior[0].contains(slot as u32));
        assert(installed.drop_first() == latest.prior[0]);
        assert(access.class_count(0) == 2);
        let ghost live = access.live_entries();
        assert(tally(live, (0, Some((slot, stamp, value)))) == 1);
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked popped;
    }
    let result = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(popped) }
        pool.pop(0)
    };
    proof! {
        assert(result.is_some());
        assert(before_pop.ordered(0));
        assert(before_pop.class_slots(0).contains(slot));
        assert(installed.contains(slot as u32));
        if installed[0] != slot as u32 {
            assert(installed[1] == slot as u32);
            assert(latest.prior[0][0] == slot as u32);
            assert(latest.prior[0].contains(slot as u32));
        }
        assert(popped.entry.unwrap().slot() == slot as u32);
        assert(popped.entry.unwrap().stamp() == stamp);
        assert(result == Some(value));
    }
    result
}

/// The last installed occurrence comes out first even across different workers.
/// The handoffs order the successful updates without comparing stamp numbers.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>, Ghost(peers): Ghost<nat>
    ensures out == (Some(value), Some(value), None, Some(other), None),
)]
pub(super) fn equal_values_survive_two_pops_and_a_drain(
    value: u64,
    other: u64,
) -> (
    Option<u64>,
    Option<u64>,
    Option<u64>,
    Option<u64>,
    Option<u64>,
) {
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
        let tracked (group, idle) = access.start_scope().fork_many(peers);
        let tracked (group, mut left) = group.fork();
        let tracked (group, mut right) = group.fork();
        let ghost start = left.observation();
        pool.ready_after_take_access(cap, base, view@, before_take, startup);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut left), Tracked(call) => Tracked(receipt) }
        pool.push(0, value)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        let ghost slot1 = receipt.slot.unwrap() as nat;
        let ghost stamp1 = receipt.publication.unwrap().stamp();
        let ghost seen1 = left.observation();
        assert(seen1.revision > start.revision);
        right.follow(&left);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut right), Tracked(call) => Tracked(receipt) }
        pool.push(0, value)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        let ghost slot2 = receipt.slot.unwrap() as nat;
        let ghost stamp2 = receipt.publication.unwrap().stamp();
        let ghost seen2 = right.observation();
        assert(seen2.revision > seen1.revision);
        left.follow(&right);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut left), Tracked(call) => Tracked(receipt) }
        pool.push(0, value)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        let ghost slot3 = receipt.slot.unwrap() as nat;
        let ghost stamp3 = receipt.publication.unwrap().stamp();
        let ghost seen3 = left.observation();
        assert(seen3.revision > seen2.revision);
        right.follow(&left);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut right), Tracked(call) => Tracked(receipt) }
        pool.push(1, other)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        let ghost slot4 = receipt.slot.unwrap() as nat;
        let ghost stamp4 = receipt.publication.unwrap().stamp();
        let ghost seen4 = right.observation();
        assert(seen4.revision > seen3.revision);
        let tracked group = group.join(right);
        let tracked group = group.join(left);
        assert(group.all_workers(idle));
        let ghost merged = group.observation();
        assert(merged.revision == seen4.revision && merged.edits == 4);
        assert forall|i: nat| i < peers implies merged.join(#[trigger] idle[i].observation()) == merged by {
            assert(idle[i].observation().revision == 0 && idle[i].observation().edits == 0);
        }
        SizeClassPoolGroup::collect_unchanged(merged, idle, peers);
        let tracked mut access = group.join_all(idle);
        assert(merged.revision == 4);
        assert(seen1.revision == 1 && seen2.revision == 2 && seen3.revision == 3);
        assert(access.order(0) == seen3.orders[0]);
        assert(seen3.orders[0].drop_first() == seen2.orders[0]);
        assert(seen2.orders[0].drop_first() == seen1.orders[0]);
        assert(!seen2.orders[0].contains(slot3 as u32));
        assert(!seen1.orders[0].contains(slot2 as u32));
        let ghost live = access.live_entries();
        assert forall|key: LedgerKey| #[trigger] tally(live, key) == group.balance()(key) by {
            assert forall|i: nat| i < peers implies #[trigger] idle[i].changes()(key) == 0 by {}
        }
        assert(tally(live, (0, None)) == 3);
        assert(tally(live, (1, None)) == 1);
        assert(tally(live, (0, Some((slot1, stamp1, value)))) == 1);
        assert(tally(live, (0, Some((slot2, stamp2, value)))) == 1);
        assert(tally(live, (0, Some((slot3, stamp3, value)))) == 1);
        assert(tally(live, (1, Some((slot4, stamp4, other)))) == 1);
        assert forall|slot: nat| #[trigger] live.dom().contains(slot) implies
            slot == slot1 || slot == slot2 || slot == slot3 || slot == slot4 by {
            let stamp = live[slot].0;
            let class = live[slot].1;
            let payload = live[slot].2;
            assert(tally(live, (class, Some((slot, stamp, payload)))) == 1);
        }
        assert(access.class_slots(0) =~= set![slot1, slot2, slot3]);
        assert(access.class_count(0) == 3);
        access.unique_class_entry(1, slot4);
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 5);
        pool.ready_after_update(cap, base, view@, before, startup);
        let ghost before_pop = access;
        let ghost installed = access.order(0);
        let ghost publications = access.live_entries();
        let ghost before_first = access.class_slots(0);
        let tracked first_receipt;
    }
    let first = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(first_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(first == Some(value));
        let ghost first_slot = first_receipt.entry.unwrap().slot() as nat;
        assert(installed.len() == 3);
        assert(installed[0] == first_slot as u32);
        assert(before_pop.ordered(0));
        assert(before_pop.class_slots(0).contains(slot3));
        assert(before_pop.class_slots(0).contains(slot2));
        assert(before_pop.class_slots(0).contains(slot1));
        assert(installed.contains(slot3 as u32));
        assert(installed.contains(slot2 as u32));
        assert(installed.contains(slot1 as u32));
        assert(slot1 != slot2 && slot2 != slot3 && slot1 != slot3);
        let ghost i = choose|i: int| 0 <= i < 3 && installed[i] == slot3 as u32;
        if i > 0 {
            assert(seen2.orders[0][i - 1] == slot3 as u32);
            assert(seen2.orders[0].contains(slot3 as u32));
        }
        let ghost j = choose|j: int| 0 <= j < 3 && installed[j] == slot2 as u32;
        if j > 1 {
            assert(seen1.orders[0][j - 2] == slot2 as u32);
            assert(seen1.orders[0].contains(slot2 as u32));
        }
        let ghost k = choose|k: int| 0 <= k < 3 && installed[k] == slot1 as u32;
        assert(i == 0 && j == 1 && k == 2);
        assert(installed =~= seq![slot3 as u32, slot2 as u32, slot1 as u32]);
        assert(first_receipt.entry.unwrap().stamp() == stamp3);
        assert(first_receipt.entry.unwrap().stamp() == publications[first_slot].0);
        assert(before_first.contains(first_slot));
        assert(access.class_slots(0) =~= before_first.remove(first_slot));
        assert(access.class_count(0) == 2);
        let ghost before_second = access.class_slots(0);
        let tracked second_receipt;
    }
    let second = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(first_receipt.rights) => Tracked(second_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(second == Some(value));
        let ghost second_slot = second_receipt.entry.unwrap().slot() as nat;
        assert(installed[1] == second_slot as u32);
        assert(second_receipt.entry.unwrap().stamp() == stamp2);
        assert(second_receipt.entry.unwrap().stamp() == publications[second_slot].0);
        assert(before_second.contains(second_slot));
        assert(access.class_slots(0) =~= before_second.remove(second_slot));
        assert(access.class_count(0) == 1);
        let ghost remaining = access.live_entries();
        let tracked mut drain;
    }
    let sink = verus_exec_expr! { |_v: u64| {} };
    {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(second_receipt.rights) => Tracked(drain) }
        pool.drain_class(0, sink);
    }
    proof_decl! {
        assert(drain.order.len() == 1);
        let ghost final_slot = drain.order[0] as nat;
        assert(installed[2] == final_slot as u32);
        assert(drain.entries[final_slot].stamp() == publications[final_slot].0);
        assert(drain.entries[final_slot].stamp() == stamp1);
        assert(remaining.dom().contains(final_slot));
        assert(remaining[final_slot].1 == 0);
        assert(remaining[final_slot].2 == value);
        assert(drain.values[0] == value);
        assert(drain.values =~= seq![value]);
        assert(drain.delivered =~= seq![value]);
        let tracked mut e1 = first_receipt.entry.tracked_unwrap();
        let tracked mut e2 = second_receipt.entry.tracked_unwrap();
        let tracked e3 = drain.entries.tracked_remove(drain.order[0] as nat);
        e1.distinct_from(&e2);
        e1.distinct_from(&e3);
        e2.distinct_from(&e3);
        assert(set![e1.stamp(), e2.stamp(), e3.stamp()] =~= set![stamp1, stamp2, stamp3]);
        assert(e1.stamp() != e2.stamp() && e1.stamp() != e3.stamp() && e2.stamp() != e3.stamp());
        access.unique_class_entry(1, slot4);
        access.class_count_zero_iff_empty(0);
        let tracked empty_receipt;
    }
    let empty = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(drain.rights) => Tracked(empty_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(empty.is_none());
        let tracked isolated_receipt;
    }
    let isolated = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(empty_receipt.rights) => Tracked(isolated_receipt) }
        pool.pop(1)
    };
    proof_decl! {
        assert(isolated == Some(other));
        assert(isolated_receipt.entry.unwrap().stamp() == stamp4);
        assert(access.live_entries() =~= Map::empty());
        assert(access.class_slots(1) =~= Set::empty());
        access.class_count_zero_iff_empty(1);
        let tracked last_receipt;
    }
    let last = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(isolated_receipt.rights) => Tracked(last_receipt) }
        pool.pop(1)
    };
    proof_decl! {
        assert(last.is_none());
    }
    (first, second, empty, isolated, last)
}

/// If the drainer has seen the writer, either the pop or the drain must take the entry.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>, Ghost(observes_push): Ghost<bool>
    ensures out.is_some() ==> out == Some(value),
)]
pub(super) fn every_publication_survives_until_one_withdrawal(value: u64) -> Option<u64> {
    proof_decl! { let tracked created; }
    let pool = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(created) }
        SizeClassPool::<1>::new()
    };
    proof_decl! {
        let ghost cap = SizeClassPool::<1>::DEFAULT_MAX_ENTRIES;
        let tracked (mut view, mut startup) = created;
        pool.project_started(cap, base, view@, startup);
        let ghost before = startup;
        let tracked access = startup.take_access();
        pool.ready_after_take_access(cap, base, view@, before, startup);
        let tracked (group, mut writer) = access.start_scope().fork();
        let tracked (group, mut reader) = group.fork();
        let tracked (group, mut drainer) = group.fork();
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked pushed;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut writer), Tracked(call) => Tracked(pushed) }
        pool.push(0, value)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, pushed.credit.tracked_borrow());
            assert(false);
        }
        let ghost slot = pushed.slot.unwrap() as nat;
        let ghost stamp = pushed.publication.unwrap().stamp();
        let ghost key = (0nat, Some((slot, stamp, value)));
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let ghost invoked = view@;
        let tracked popped;
    }
    let result = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut reader), Tracked(rights) => Tracked(popped) }
        pool.pop(0)
    };
    proof_decl! {
        let ghost before = startup;
        if result.is_some() {
            assert(popped.removed(&pool, 0, invoked, view@));
            assert(popped.tips().unwrap().0 == popped.entry.unwrap().slot());
            assert(popped.removed_stamp() == Some(popped.entry.unwrap().stamp()));
            if popped.tagged() {
                assert(reader.observation().prior[0][0] == popped.entry.unwrap().slot());
            }
        } else {
            assert(popped.tips().is_none());
            assert(popped.removed_stamp().is_none());
        }
        if observes_push {
            drainer.follow(&writer);
        }
        let tracked rights = pool.issue_return_rights(base, &mut startup, cap as nat);
        let ghost issued = rights;
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked batch;
    }
    let sink = verus_exec_expr! { |_v: u64| {} };
    {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut drainer), Tracked(rights) => Tracked(batch) }
        pool.drain_class(0, sink);
    }
    proof_decl! {
        let ghost read = reader.observation();
        let ghost drain = drainer.observation();
        if result.is_some() {
            assert(read.edits == 1);
            assert(popped.edit == Some(read));
            assert(read.author == reader.participant());
            assert(read.revision > 0);
            assert(read.prior[0].len() == read.orders[0].len() + 1);
            assert(read.orders[0] == read.prior[0].drop_first());
        } else {
            assert(read.edits == 0);
            assert(read.revision == read.checked);
            assert(read.orders.dom().contains(0) && read.orders[0].len() == 0);
            assert(popped.edit.is_none());
        }
        if batch.order.len() > 0 {
            assert(drain.edits == 1);
            assert(batch.edit == Some(drain));
            assert(drain.author == drainer.participant());
            assert(drain.revision > 0);
            assert(drain.prior[0] == batch.order);
            assert(drain.orders[0].len() == 0);
        } else {
            assert(drain.edits == 0 && drain.checked == drain.revision);
            assert(drain.orders.dom().contains(0) && drain.orders[0].len() == 0);
            assert(batch.rights == issued && batch.returns.dom().is_empty());
            assert(batch.edit.is_none());
        }
        let tracked readers = group.join(drainer).join(reader);
        let tracked group = readers.join(writer);
        assert(group.observation().edits == 1 + read.edits + drain.edits);
        let tracked mut access = group.finish();
        let ghost live = access.live_entries();
        let ghost from_pop = result.is_some() as int;
        assert(access.class_count(0) + from_pop + batch.delivered.len() == 1);
        assert(tally(live, key) == group.balance()(key));
        if result.is_some() || batch.order.len() > 0 {
            access.class_count_zero_iff_empty(0);
            assert(access.class_slots(0).is_empty());
            assert(!access.class_slots(0).contains(slot));
            assert(tally(live, key) == 0);
            if result.is_some() {
                assert(batch.order.len() == 0);
                assert(!batch.entries.dom().contains(slot));
                assert(result == Some(value));
                assert(popped.entry.unwrap().stamp() == stamp);
            } else {
                assert(batch.order.len() == 1);
                assert(batch.entries.dom().contains(slot));
                assert(batch.order.contains(slot as u32));
                assert(batch.order[0] as nat == slot);
                assert(batch.entries[slot].stamp() == stamp);
                assert(batch.delivered =~= seq![value]);
            }
        } else {
            assert(writer.observation().revision == 1);
            assert(writer.observation().orders[0].len() > 0);
            assert(readers.observation().orders[0].len() == 0);
            assert(read.revision == 0 && drain.revision == 0);
            assert(!observes_push);
            assert(!batch.entries.dom().contains(slot));
            assert(tally(live, key) == 1);
            assert(live[slot] == (stamp, 0nat, value));
        }
        assert(observes_push ==> from_pop + batch.delivered.len() == 1);
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked idle;
    }
    let sink = verus_exec_expr! { |_v: u64| {} };
    {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(idle) }
        pool.drain_class(0, sink);
    }
    proof! {
        assert(from_pop + batch.delivered.len() + idle.delivered.len() == 1);
        assert(observes_push ==> idle.order.len() == 0);
        if idle.order.len() > 0 {
            let s = idle.order[0] as nat;
            assert(live.dom().contains(s));
            assert(live[s].1 == 0);
            assert(class_slots_of(live, 0).contains(s));
            assert(class_slots_of(live, 0).contains(slot));
            assert(class_slots_of(live, 0).len() == 1);
            assert(s == slot) by {
                let rest = class_slots_of(live, 0).remove(slot);
                assert(rest.len() == 0 && rest.is_empty());
            }
            assert(idle.entries[s].stamp() == stamp);
            assert(idle.delivered =~= seq![value]);
        }
        assert(access.class_slots(0).is_empty());
    }
    result
}

/// Shared concurrent access (`access.share()`): every popped or drained entry carries a linear
/// `WithdrawnEntry` for the exact requested class with pairwise distinct stamps.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        out.is_some() ==> {
            let (pop_a, pop_b) = out.unwrap();
            &&& (c1 >= 3 ==> pop_a.is_none())
            &&& (c2 >= 3 ==> pop_b.is_none())
        },
)]
pub(super) fn shared_concurrent_distinct_withdrawals(
    limit: usize,
    c1: usize,
    c2: usize,
    v: u64,
) -> Option<(Option<u64>, Option<u64>)> {
    proof_decl! { let tracked state; }
    let built = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(state) }
        SizeClassPool::<3>::with_max_entries(limit)
    };
    if built.is_err() {
        return None;
    }
    let pool = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup_opt, _) = state;
        let tracked mut startup = startup_opt.tracked_unwrap();
        pool.project_started(limit, base, view@, startup);
        let ghost before_take = startup;
        let tracked private_access = startup.take_access();
        pool.ready_after_take_access(limit, base, view@, before_take, startup);
        let tracked (mut peer_a, peer_rest) = private_access.share();
        let tracked (mut peer_b, mut peer_c) = peer_rest.share();
        let tracked clone = peer_c.clone_shared();
        assert(clone == peer_c);

        let ghost before_c = startup;
        let tracked push_call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(limit, base, view@, before_c, startup);
        let tracked push_receipt;
    }
    let _pushed = {
        proof_with! { Ghost(limit), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut peer_a), Tracked(push_call) => Tracked(push_receipt) }
        pool.push(c1, v)
    };
    proof_decl! {
        let ghost before_c = startup;
        let tracked push_call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(limit, base, view@, before_c, startup);
        let tracked push_receipt;
    }
    let _pushed = {
        proof_with! { Ghost(limit), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut peer_b), Tracked(push_call) => Tracked(push_receipt) }
        pool.push(c2, v)
    };
    proof_decl! {
        let ghost before_c = startup;
        let tracked push_call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(limit, base, view@, before_c, startup);
        let tracked push_receipt;
    }
    let _pushed = {
        proof_with! { Ghost(limit), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut peer_c), Tracked(push_call) => Tracked(push_receipt) }
        pool.push(c1, v)
    };
    proof_decl! {
        let ghost before_r1 = startup;
        let tracked r1 = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(limit, base, view@, before_r1, startup);
        let tracked pop1_receipt;
    }
    let first = {
        proof_with! { Ghost(limit), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut peer_b), Tracked(r1) => Tracked(pop1_receipt) }
        pool.pop(c1)
    };
    proof_decl! {
        let ghost before_r2 = startup;
        let tracked r2 = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(limit, base, view@, before_r2, startup);
        let tracked pop2_receipt;
    }
    let second = {
        proof_with! { Ghost(limit), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut peer_c), Tracked(r2) => Tracked(pop2_receipt) }
        pool.pop(c2)
    };
    proof_decl! {
        let ghost before_dr = startup;
        let tracked dr = pool.issue_return_rights(base, &mut startup, limit as nat);
        pool.ready_after_update(limit, base, view@, before_dr, startup);
        let tracked mut drain_receipt;
    }
    let sink = verus_exec_expr! { |_x: u64| {} };
    {
        proof_with! { Ghost(limit), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut peer_a), Tracked(dr) => Tracked(drain_receipt) }
        pool.drain_class(c1, sink);
    }
    proof! {
        if first.is_some() && second.is_some() {
            let tracked mut ea = pop1_receipt.entry.tracked_unwrap();
            let tracked mut eb = pop2_receipt.entry.tracked_unwrap();
            ea.distinct_from(&eb);
            assert(ea.class() == c1 && ea.value() == first.unwrap());
            assert(eb.class() == c2 && eb.value() == second.unwrap());
            assert(ea.stamp() != eb.stamp());
            if drain_receipt.order.len() > 0 {
                let ghost slot0 = drain_receipt.order[0] as nat;
                let tracked ed = drain_receipt.entries.tracked_remove(slot0);
                ea.distinct_from(&ed);
                eb.distinct_from(&ed);
                assert(ed.class() == c1 && ed.value() == drain_receipt.values[0]);
                assert(ea.stamp() != ed.stamp());
            }
        }
    }
    Some((first, second))
}

/// Public `MAX_ENTRIES` is usable in specs and exec code; zero, `usize::MAX`, and any
/// `req > MAX_ENTRIES` are rejected with `SizeClassPoolCapacityError { requested }`.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    requires req > SizeClassPool::<2>::MAX_ENTRIES,
    ensures
        out == (
            SizeClassPoolCapacityError { requested: 0 },
            SizeClassPoolCapacityError { requested: usize::MAX },
            SizeClassPoolCapacityError { requested: req },
        ),
        SizeClassPool::<2>::supported_entries() == SizeClassPool::<2>::MAX_ENTRIES as nat,
)]
pub(super) fn capacity_limit_rejects_zero_and_above_max_entries(
    req: usize,
) -> (
    SizeClassPoolCapacityError,
    SizeClassPoolCapacityError,
    SizeClassPoolCapacityError,
) {
    proof_decl! { let tracked state0; }
    let r0 = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(state0) }
        SizeClassPool::<2>::with_max_entries(0)
    };
    proof_decl! {
        assert(r0.is_err());
        let tracked (view0, _, _) = state0;
        let tracked state_max;
    }
    let r_max = {
        proof_with! { Ghost(base + 100), Tracked(view0) => Tracked(state_max) }
        SizeClassPool::<2>::with_max_entries(usize::MAX)
    };
    proof_decl! {
        assert(r_max.is_err());
        let tracked (view_max, _, _) = state_max;
        let tracked state_req;
    }
    let r_req = {
        proof_with! { Ghost(base + 200), Tracked(view_max) => Tracked(state_req) }
        SizeClassPool::<2>::with_max_entries(req)
    };
    proof_decl! {
        assert(r_req.is_err());
    }
    (r0.unwrap_err(), r_max.unwrap_err(), r_req.unwrap_err())
}

/// True 1-slot (`max_entries == 1`) reuse across both `pop` and `drain_class`, exercising
/// `credit_seen`, `carry_credit_seen`, `return_recorded`, `distinct_return_timestamps`,
/// `recycled_refusal_bound`, `unspent_recycled_refusal_bound`, and exact private `drain_class`
/// return rights (`class_count`).
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        out.is_some() ==> out == Some((Ok(()), Some(v1), Ok(()), Err(v3), Ok(()), Some(v3))),
)]
pub(super) fn private_one_slot_reuse_after_pop_and_drain(
    v1: u64,
    v2: u64,
    v3: u64,
) -> Option<(
    Result<(), u64>,
    Option<u64>,
    Result<(), u64>,
    Result<(), u64>,
    Result<(), u64>,
    Option<u64>,
)> {
    proof_decl! { let tracked built_state; }
    let built = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(built_state) }
        SizeClassPool::<1>::with_max_entries(1)
    };
    if built.is_err() {
        return None;
    }
    let pool = built.unwrap();
    proof_decl! {
        let tracked (mut view, startup_opt, _) = built_state;
        let tracked mut startup = startup_opt.tracked_unwrap();
        pool.project_started(1, base, view@, startup);
        let ghost bt = startup;
        let tracked mut access = startup.take_access();
        pool.ready_after_take_access(1, base, view@, bt, startup);

        let ghost b1 = startup;
        let tracked c1 = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(1, base, view@, b1, startup);
        let tracked p1_rec;
    }
    let p1 = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(c1) => Tracked(p1_rec) }
        pool.push(0, v1)
    };
    proof_decl! {
        if p1.is_err() {
            pool.refusal_bound(base, &startup, p1_rec.credit.tracked_borrow());
            assert(false);
        }
        let ghost slot1 = p1_rec.slot.unwrap();
        assert(slot1 == 0);
        let ghost b2 = startup;
        let tracked r1 = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(1, base, view@, b2, startup);
        let tracked pop1_rec;
    }
    let pop1 = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(r1) => Tracked(pop1_rec) }
        pool.pop(0)
    };
    proof_decl! {
        assert(pop1 == Some(v1));
        assert(access.total_live() == 0);
        let tracked ret1 = pop1_rec.returned.tracked_unwrap();
        let ghost ts1 = ret1.receipt.element().1;
        let ghost view_after_pop1 = view@;
        assert(pool.credit_seen(view_after_pop1, ts1));

        // Reuse #1 after pop on the 1-slot pool.
        let ghost b3 = startup;
        let tracked c2 = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(1, base, view@, b3, startup);
        let tracked p2_rec;
    }
    let p2 = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(c2) => Tracked(p2_rec) }
        pool.push(0, v2)
    };
    proof_decl! {
        if p2.is_err() {
            let tracked full_ev = p2_rec.credit.tracked_borrow();
            assert(ts1 < full_ev.element().1);
            pool.return_recorded(base, &startup, &ret1.receipt, full_ev);
            let ghost stamps = Set::<nat>::empty().insert(ts1);
            pool.recycled_refusal_bound(base, &startup, full_ev, stamps);
            assert(false);
        }
        assert(p2 == Ok(()));
        let ghost slot2 = p2_rec.slot.unwrap();
        assert(slot2 == slot1);
        access.unique_class_entry(0, 0);
        let ghost view_after_p2 = view@;

        // Drain the 1-slot pool using exact private class_count (1 return right).
        let ghost b4 = startup;
        let tracked dr1 = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(1, base, view@, b4, startup);
        let tracked mut drain_rec;
    }
    let sink = verus_exec_expr! { |_x: u64| {} };
    {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(dr1) => Tracked(drain_rec) }
        pool.drain_class(0, sink);
    }
    proof_decl! {
        assert(drain_rec.order.len() == 1);
        let ghost d0 = drain_rec.order[0];
        assert(d0 == 0);
        assert(drain_rec.values =~= seq![v2]);
        let tracked ret2 = drain_rec.returns.tracked_remove(3nat);
        let ghost ts2 = ret2.receipt.element().1;
        ThreadView::contains_trans(view@, view_after_p2, view_after_pop1);
        pool.carry_credit_seen(view_after_pop1, view@, ts1);
        assert(pool.credit_seen(view@, ts1));
        assert(pool.credit_seen(view@, ts2));
        pool.distinct_return_timestamps(base, &startup, &ret1.receipt, &ret2.receipt);
        assert(ts1 != ts2);

        // Invalid-class push leaves one unspent call; reuse #2 after drain_class proves Ok(())
        // via unspent_recycled_refusal_bound.
        let ghost b_inv = startup;
        let tracked inv_call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(1, base, view@, b_inv, startup);
        let tracked inv_rec;
    }
    let inv_push = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(inv_call) => Tracked(inv_rec) }
        pool.push(1, v3)
    };
    proof_decl! {
        assert(inv_push == Err(v3));
        let tracked unspent = inv_rec.invalid.tracked_unwrap();

        let ghost b5 = startup;
        let tracked c3 = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(1, base, view@, b5, startup);
        let tracked p3_rec;
    }
    let p3 = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(c3) => Tracked(p3_rec) }
        pool.push(0, v3)
    };
    proof_decl! {
        if p3.is_err() {
            let tracked full_ev = p3_rec.credit.tracked_borrow();
            assert(ts1 < full_ev.element().1);
            assert(ts2 < full_ev.element().1);
            pool.return_recorded(base, &startup, &ret1.receipt, full_ev);
            pool.return_recorded(base, &startup, &ret2.receipt, full_ev);
            let ghost stamps = Set::<nat>::empty().insert(ts1).insert(ts2);
            assert(stamps.len() == 2);
            pool.unspent_recycled_refusal_bound(base, &startup, full_ev, &unspent, stamps);
            assert(false);
        }
        assert(p3 == Ok(()));
        assert(p3_rec.slot.unwrap() == slot1);
        // This call follows a completed drain. The same credit ordering
        // holds if the outer call is paused after restoring its slot.
        assert(ts2 < p3_rec.credit.unwrap().element().1);
        pool.return_recorded(base, &startup, &ret2.receipt, p3_rec.credit.tracked_borrow());
        assert(p3_rec.credit.unwrap().element().2.completed_returns.contains(ts2));
        let ghost b6 = startup;
        let tracked r3 = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(1, base, view@, b6, startup);
        let tracked pop3_rec;
    }
    let pop3 = {
        proof_with! { Ghost(1usize), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(r3) => Tracked(pop3_rec) }
        pool.pop(0)
    };
    Some((p1, pop1, p2, inv_push, p3, pop3))
}

/// Last installed value and its exact stamp come out first, including equal values.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures out == (Some(newer), Some(older)),
)]
pub(super) fn pop_returns_the_last_successful_push(
    older: u64,
    newer: u64,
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
        let tracked mut access = startup.take_access();
        assert(access.class_slots(0) =~= Set::empty());
        access.class_count_zero_iff_empty(0);
        let ghost empty = access;
        pool.ready_after_take_access(cap, base, view@, before_take, startup);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(call) => Tracked(receipt) }
        pool.push(0, older)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        assert(empty.order(0) =~= Seq::<u32>::empty());
        let ghost slot1 = receipt.slot.unwrap() as nat;
        let ghost stamp1 = receipt.publication.unwrap().stamp();
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(call) => Tracked(receipt) }
        pool.push(0, newer)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        let ghost slot2 = receipt.slot.unwrap() as nat;
        let ghost stamp2 = receipt.publication.unwrap().stamp();
        assert(access.order(0) =~= seq![slot2 as u32, slot1 as u32]);
    }
    proof_with! {
        Ghost(cap), Ghost(base), Tracked(view), Tracked(startup), Tracked(access),
        Ghost((slot1, stamp1, older)), Ghost((slot2, stamp2, newer))
    }
    pop_installed_pair(&pool)
}

verus! {

pub(super) type Occurrence = (nat, nat, u64);

pub(super) open spec fn occurrence_at(
    access: SizeClassPoolAccess, class: nat, position: int,
) -> Option<Occurrence> {
    if 0 <= position < access.order(class).len() {
        let slot = access.order(class)[position] as nat;
        let entry = access.live_entries()[slot];
        Some((slot, entry.0, entry.2))
    } else {
        None
    }
}

pub(super) open spec fn returned_value(entry: Option<Occurrence>) -> Option<u64> {
    if entry.is_some() { Some(entry.unwrap().2) } else { None }
}

// A slot missing from the suffix must have been in the withdrawn prefix.
proof fn removed_from_prefix(
    before: SizeClassPoolAccess, after: SizeClassPoolAccess, class: nat,
    count: int, entry: Option<Occurrence>,
)
    requires
        before.private(), before.ordered(class), after.private(), after.ordered(class),
        0 <= count <= before.order(class).len(), count <= 2,
        after.order(class) == before.order(class).skip(count),
        entry.is_some(),
        tally(before.live_entries(), (class, entry)) == 1,
        tally(after.live_entries(), (class, entry)) == 0,
        forall|slot: nat| #[trigger] after.live_entries().dom().contains(slot) ==>
            before.live_entries().contains_pair(slot, after.live_entries()[slot]),
    ensures
        entry == occurrence_at(before, class, 0)
            || (count == 2 && entry == occurrence_at(before, class, 1)),
{
    let slot = entry.unwrap().0;
    let order = before.order(class);
    assert(before.class_slots(class).contains(slot));
    assert(!after.class_slots(class).contains(slot));
    assert(order.contains(slot as u32));
    let i = choose|i: int| 0 <= i < order.len() && order[i] == slot as u32;
    if i >= count {
        assert(after.order(class)[i - count] == slot as u32);
        assert(after.order(class).contains(slot as u32));
    }
    assert(i == 0 || i == 1);
}

} // verus!

/// Independent pops take the first two available entries in either order.
/// A third pop after the join checks the new top.
#[verus_verify(spinoff_prover)]
#[verus_spec(out =>
    with Ghost(cap): Ghost<usize>, Ghost(base): Ghost<int>, Tracked(current): Tracked<ViewSeen>,
        Tracked(start): Tracked<SizeClassPoolInitial>, Tracked(held): Tracked<SizeClassPoolAccess>
        -> facts: Ghost<(SizeClassPoolAccess, Option<Occurrence>, Option<Occurrence>, Option<Occurrence>)>
    requires
        pool.ready(cap, base, current@, start), pool.can_issue_credit(base, start),
        held.valid(), held.private(), held.vault_id() == pool.vault_id(),
        held.roster_id() == pool.slot_actor_id(), held.classes() == CLASSES as nat,
        held.capacity() == pool.slots(), pool.slots() <= u32::MAX,
        class < CLASSES, held.ordered(class as nat),
    ensures
        out == (returned_value(facts@.1), returned_value(facts@.2), returned_value(facts@.3)),
        {
            let c = class as nat;
            let (remaining, left, right, next) = facts@;
            let order = held.order(c);
            let first = occurrence_at(held, c, 0);
            let second = occurrence_at(held, c, 1);
            &&& (left == first && right == second) || (right == first && left == second)
            &&& left.is_some() && right.is_some() ==>
                left.unwrap().0 != right.unwrap().0 && left.unwrap().1 != right.unwrap().1
            &&& next == occurrence_at(held, c, 2)
            &&& remaining.private() && remaining.ordered(c)
            &&& remaining.order(c) == order.skip(if order.len() < 2 { order.len() as int } else { 2int })
            &&& forall|slot: nat| #[trigger] remaining.live_entries().dom().contains(slot) ==>
                held.live_entries().contains_pair(slot, remaining.live_entries()[slot])
        },
)]
pub(super) fn competing_pops_take_the_available_prefix<const CLASSES: usize>(
    pool: &SizeClassPool<CLASSES>,
    class: usize,
) -> (Option<u64>, Option<u64>, Option<u64>) {
    proof_decl! {
        let ghost c = class as nat;
        let ghost order = held.order(c);
        let ghost initial = held.live_entries();
        let tracked mut startup = start;
        let tracked mut view = current;
        let tracked mut peer = current;
        let ghost before = startup;
        let tracked left_rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let ghost before = startup;
        let tracked right_rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked (group, mut left) = held.start_scope().fork();
        let tracked (group, mut right) = group.fork();
        let tracked left_receipt;
        let tracked right_receipt;
    }
    let left_value = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut left), Tracked(left_rights) => Tracked(left_receipt) }
        pool.pop(class)
    };
    let right_value = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut peer), Tracked(&startup), Tracked(&mut right), Tracked(right_rights) => Tracked(right_receipt) }
        pool.pop(class)
    };
    proof_decl! {
        let ghost a = if left_value.is_some() {
            let e = left_receipt.entry.unwrap();
            Some((e.slot() as nat, e.stamp(), left_value.unwrap()))
        } else { None };
        let ghost b = if right_value.is_some() {
            let e = right_receipt.entry.unwrap();
            Some((e.slot() as nat, e.stamp(), right_value.unwrap()))
        } else { None };
        if a.is_some() && b.is_some() {
            let tracked mut first = left_receipt.entry.tracked_unwrap();
            let tracked second = right_receipt.entry.tracked_unwrap();
            first.distinct_from(&second);
            assert(a.unwrap().1 != b.unwrap().1);
        }
        let ghost after_left = view@;
        ThreadView::join_contains(view@, peer@);
        view = view.join(peer);
        pool.carry_ready(cap, base, after_left, view@, startup);
        let ghost l = left.observation();
        let ghost r = right.observation();
        let tracked joined = group.join(right);
        let tracked both = joined.join(left);
        let tracked mut access = both.finish();
        let ghost remaining = access;
        let ghost live = remaining.live_entries();
        let ghost count = both.observation().revision as int;
        assert(count == (a.is_some() as int) + (b.is_some() as int));
        assert(remaining.class_count(c) + count == order.len());
        assert(joined.observation() == r);
        assert(r.compatible(l));
        if count == 2 {
            assert(l.revision != r.revision);
            let earlier = if l.revision == 1 { l } else { r };
            let later = if l.revision == 2 { l } else { r };
            assert(earlier.orders[c] == order.drop_first());
            assert(later.orders[c] == earlier.orders[c].drop_first());
            assert(remaining.order(c) == later.orders[c]);
        } else {
            // A miss can only observe an empty order, before or after its peer.
            let miss = if a.is_none() { l } else { r };
            assert(miss.orders[c].len() == 0);
            if miss.revision == 0 {
                assert(order.len() == 0);
            }
            assert(remaining.order(c).len() == 0);
            assert(order.len() == count);
        }
        assert(remaining.order(c) =~= order.skip(count));
        assert forall|key: LedgerKey| key.1.is_some() implies
            #[trigger] tally(live, key) == tally(initial, key)
                - (if key == (c, a) { 1int } else { 0int })
                - (if key == (c, b) { 1int } else { 0int }) by {
            assert(tally(live, key) == both.balance()(key));
            assert(both.balance()(key) == joined.balance()(key) + left.changes()(key));
            assert(joined.balance()(key) == group.balance()(key) + right.changes()(key));
        }
        assert forall|slot: nat| #[trigger] live.dom().contains(slot)
            implies initial.contains_pair(slot, live[slot]) by {
            let e = live[slot];
            let key = (e.1, Some((slot, e.0, e.2)));
            assert(tally(live, key) == 1);
            assert(tally(initial, key) == 1);
        }
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let next_value = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(receipt) }
        pool.pop(class)
    };
    proof_decl! {
        let ghost next = if next_value.is_some() {
            let e = receipt.entry.unwrap();
            Some((e.slot() as nat, e.stamp(), next_value.unwrap()))
        } else { None };
        if next.is_some() {
            let slot = next.unwrap().0;
            assert(remaining.order(c)[0] == slot as u32);
            assert(order[2] == slot as u32);
            assert(initial.contains_pair(slot, live[slot]));
        } else {
            assert(remaining.order(c) =~= Seq::<u32>::empty());
            assert(remaining.class_slots(c).is_empty());
        }
        assert(remaining.ordered(c));
        assert(next == occurrence_at(held, c, 2));
        if a.is_some() {
            assert(tally(live, (c, a)) == 0);
            removed_from_prefix(held, remaining, c, count, a);
        }
        if b.is_some() {
            assert(tally(live, (c, b)) == 0);
            removed_from_prefix(held, remaining, c, count, b);
        }
        let ghost result = (remaining, a, b, next);
    }
    proof_with! { |= Ghost(result) }
    (left_value, right_value, next_value)
}

/// Start at any installed pair, including a class that has already switched
/// to cohort mode. Prior operation count and selector state are unrestricted.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(cap): Ghost<usize>, Ghost(base): Ghost<int>, Tracked(current): Tracked<ViewSeen>,
        Tracked(start): Tracked<SizeClassPoolInitial>, Tracked(held): Tracked<SizeClassPoolAccess>,
        Ghost(first_entry): Ghost<(nat, nat, u64)>, Ghost(last_entry): Ghost<(nat, nat, u64)>
    requires
        pool.ready(cap, base, current@, start), pool.can_issue_credit(base, start),
        held.valid(), held.private(), held.vault_id() == pool.vault_id(),
        held.roster_id() == pool.slot_actor_id(), held.classes() == 2, held.capacity() == pool.slots(),
        held.ordered(0),
        first_entry.0 < pool.slots(), last_entry.0 < pool.slots(), pool.slots() <= u32::MAX,
        held.order(0) == seq![last_entry.0 as u32, first_entry.0 as u32],
        held.live_entries()[first_entry.0] == (first_entry.1, 0nat, first_entry.2),
        held.live_entries()[last_entry.0] == (last_entry.1, 0nat, last_entry.2),
    ensures out == (Some(last_entry.2), Some(first_entry.2)),
)]
pub(super) fn pop_installed_pair(pool: &SizeClassPool<2>) -> (Option<u64>, Option<u64>) {
    proof_decl! {
        let tracked mut view = current;
        let tracked mut startup = start;
        let tracked mut access = held;
        let ghost (slot1, stamp1, older) = first_entry;
        let ghost (slot2, stamp2, newer) = last_entry;
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 2);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked first_receipt;
    }
    let first = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(first_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(first == Some(newer));
        assert(first_receipt.entry.unwrap().slot() == slot2);
        assert(first_receipt.entry.unwrap().stamp() == stamp2);
        assert(access.order(0) =~= seq![slot1 as u32]);
        let tracked second_receipt;
    }
    let second = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(first_receipt.rights) => Tracked(second_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(second == Some(older));
        assert(second_receipt.entry.unwrap().slot() == slot1);
        assert(second_receipt.entry.unwrap().stamp() == stamp1);
        assert(access.order(0).len() == 0);
    }
    (first, second)
}

/// A private drain sends both exact publications to the callback in stack order.
#[verus_verify]
#[verus_spec(
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
)]
pub(super) fn drain_delivers_the_last_successful_push_first(older: u64, newer: u64) {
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
        let tracked mut access = startup.take_access();
        assert(access.class_slots(0) =~= Set::empty());
        access.class_count_zero_iff_empty(0);
        let ghost empty = access;
        pool.ready_after_take_access(cap, base, view@, before_take, startup);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(call) => Tracked(receipt) }
        pool.push(0, older)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        assert(empty.order(0) =~= Seq::<u32>::empty());
        let ghost slot1 = receipt.slot.unwrap() as nat;
        let ghost stamp1 = receipt.publication.unwrap().stamp();
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(call) => Tracked(receipt) }
        pool.push(0, newer)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        let ghost slot2 = receipt.slot.unwrap() as nat;
        let ghost stamp2 = receipt.publication.unwrap().stamp();
        assert(access.order(0) =~= seq![slot2 as u32, slot1 as u32]);
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 2);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked drain;
    }
    let sink = verus_exec_expr! { |_v: u64| {} };
    {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(drain) }
        pool.drain_class(0, sink);
    }
    proof_decl! {
        assert(drain.order =~= seq![slot2 as u32, slot1 as u32]);
        assert(drain.entries[slot2].stamp() == stamp2);
        assert(drain.entries[slot1].stamp() == stamp1);
        assert(drain.values[0] == newer && drain.values[1] == older);
        assert(drain.delivered =~= seq![newer, older]);
        assert(access.order(0).len() == 0);
    }
}

/// Join after one or two pops. A final check cannot pass the joined revision.
/// An earlier check must precede the same worker's next edit.
#[verus_verify]
#[verus_spec(out =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures
        out == (Some(newer), if stop_after_first { None } else { Some(older) }),
)]
pub(super) fn scoped_pop_returns_the_last_successful_push(
    older: u64,
    newer: u64,
    stop_after_first: bool,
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
        let tracked mut access = startup.take_access();
        assert(access.class_slots(0) =~= Set::empty());
        access.class_count_zero_iff_empty(0);
        let ghost empty = access;
        pool.ready_after_take_access(cap, base, view@, before_take, startup);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(call) => Tracked(receipt) }
        pool.push(0, older)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        assert(empty.order(0) =~= Seq::<u32>::empty());
        let ghost slot1 = receipt.slot.unwrap() as nat;
        let tracked initial_entry = receipt.publication.tracked_unwrap();
        let ghost stamp1 = initial_entry.stamp();
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked receipt;
    }
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(call) => Tracked(receipt) }
        pool.push(0, newer)
    };
    proof_decl! {
        if accepted.is_err() {
            pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
            assert(false);
        }
        assert(accepted.is_ok());
        let ghost slot2 = receipt.slot.unwrap() as nat;
        let ghost stamp2 = receipt.publication.unwrap().stamp();
        assert(access.order(0) =~= seq![slot2 as u32, slot1 as u32]);
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 2);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked (group, mut access) = access.start_scope().fork();
        let tracked first_receipt;
    }
    let first = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(first_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        let ghost seen = access.observation();
        let ghost item = first_receipt.entry;
    }
    if stop_after_first {
        proof! {
            let tracked group = group.join(access);
            let tracked finished = group.finish();
            assert(first.is_some());
            assert(seen.checked == seen.revision == 1);
            assert(seen.prior[0] =~= seq![slot2 as u32, slot1 as u32]);
            assert(seen.orders[0] =~= seq![slot1 as u32]);
            assert(seen.orders[0][0] == slot1 as u32);
            assert(seen.orders[0].contains(slot1 as u32));
            assert(finished.order(0) =~= seq![slot1 as u32]);
            assert(finished.class_count(0) == 1);
            let live = finished.live_entries();
            let actual = item.unwrap().slot() as nat;
            if !first_receipt.tagged() { assert(!seen.orders[0].contains(item.unwrap().slot())); }
            assert(actual != slot1);
            let key = (0nat, Some((actual, item.unwrap().stamp(), first.unwrap())));
            assert(tally(live, key) == -1 + if key == (0nat, Some((slot2, stamp2, newer))) { 1int } else { 0int });
            assert(actual == slot2);
            assert(item.unwrap().stamp() == stamp2);
            if stamp1 == stamp2 {
                first_receipt.entry.tracked_borrow().agrees_with_publication(&initial_entry);
                assert(false);
            }
            assert(first == Some(newer));
            assert(tally(live, (0, Some((slot1, stamp1, older)))) == 1);
            assert(live.dom().contains(slot1));
            assert(live[slot1] == (stamp1, 0nat, older));
            assert(finished.class_slots(0).contains(slot1));
            assert(finished.class_slots(0).remove(slot1).len() == 0);
            assert(finished.class_slots(0).remove(slot1).is_empty());
            assert(finished.class_slots(0) =~= set![slot1]);
            assert(finished.ordered(0));
        }
        return (first, None);
    }
    proof_decl! { let tracked second_receipt; }
    let second = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(first_receipt.rights) => Tracked(second_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        let ghost seen2 = access.observation();
        let tracked group = group.join(access);
        let tracked finished = group.finish();
        assert(first.is_some());
        assert(seen.revision == 1);
        assert(seen.orders[0] =~= seq![slot1 as u32]);
        assert(second.is_some());
        assert(seen2.revision == 2);
        assert(seen2.checked == seen2.revision);
        assert(seen.prior[0] =~= seq![slot2 as u32, slot1 as u32]);
        assert(seen2.orders[0].len() == 0);
        assert(finished.class_count(0) == 0);
        finished.class_count_zero_iff_empty(0);
        let ghost live = finished.live_entries();
        assert(tally(live, (0, Some((slot1, stamp1, older)))) == 0);
        assert(tally(live, (0, Some((slot2, stamp2, newer)))) == 0);
        assert(seen.checked == seen.revision);
        if !first_receipt.tagged() { assert(!seen.orders[0].contains(item.unwrap().slot())); }
        assert(item.unwrap().slot() == slot2 as u32);
        assert(item.unwrap().stamp() == stamp2);
        assert(first == Some(newer));
        assert(second_receipt.entry.unwrap().slot() == slot1 as u32);
        assert(second_receipt.entry.unwrap().stamp() == stamp1);
        assert(second == Some(older));
        let tracked mut newest = first_receipt.entry.tracked_unwrap();
        let tracked oldest = second_receipt.entry.tracked_unwrap();
        newest.distinct_from(&oldest);
        assert(stamp2 != stamp1);
    }
    (first, second)
}

/// One worker pops from a class holding two entries while its peer pushes.
/// The returned triple follows the physical top even when the count was
/// reserved before the push, the values compare equal, or a slot is reused.
#[verus_verify(spinoff_prover)]
#[verus_spec(out =>
    with Ghost(cap): Ghost<usize>, Ghost(base): Ghost<int>, Tracked(current): Tracked<ViewSeen>,
        Tracked(start): Tracked<SizeClassPoolInitial>, Tracked(held): Tracked<SizeClassPoolAccess>,
        Ghost(bottom): Ghost<(nat, nat, u64)>, Ghost(top): Ghost<(nat, nat, u64)>
        -> install: Ghost<(nat, nat)>
    requires
        pool.ready(cap, base, current@, start), pool.can_issue_credit(base, start),
        held.valid(), held.private(), held.vault_id() == pool.vault_id(),
        held.roster_id() == pool.slot_actor_id(), held.classes() == 2, held.capacity() == pool.slots(),
        held.ordered(0),
        bottom.0 < pool.slots(), top.0 < pool.slots(), pool.slots() <= u32::MAX,
        held.order(0) == seq![top.0 as u32, bottom.0 as u32],
        held.live_entries().contains_pair(bottom.0, (bottom.1, 0nat, bottom.2)),
        held.live_entries().contains_pair(top.0, (top.1, 0nat, top.2)),
    ensures
        out.0.is_ok() == (install@.0 > 0),
        install@.0 <= 2,
        out.1.0.is_some(),
        out.1 == if install@.0 == 0 {
            (Some(top.2), Some(bottom.2), None)
        } else if install@.0 == 1 || install@.1 > 0 {
            (Some(incoming), Some(top.2), Some(bottom.2))
        } else {
            (Some(top.2), Some(incoming), Some(bottom.2))
        },
        install@.0 == 0 ==> out.0 == Err(incoming),
)]
pub(super) fn a_push_can_overtake_an_admitted_pop(
    pool: &SizeClassPool<2>,
    incoming: u64,
) -> (Result<(), u64>, (Option<u64>, Option<u64>, Option<u64>)) {
    proof_decl! {
        let tracked mut startup = start;
        let tracked mut view = current;
        let tracked mut peer = current;
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let ghost before = startup;
        let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
        pool.ready_after_update(cap, base, view@, before, startup);
        let ghost initial = held.live_entries();
        assert(held.order(0).contains(top.0 as u32) && held.order(0).contains(bottom.0 as u32));
        assert(held.class_slots(0).contains(top.0) && held.class_slots(0).contains(bottom.0));
        assert(top.0 != bottom.0);
        let tracked (group, mut writer) = held.start_scope().fork();
        let tracked (group, mut taker) = group.fork();
        assert(top.1 < group.first_stamp());
        let tracked removed;
        let tracked pushed;
    }
    let first = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut taker), Tracked(rights) => Tracked(removed) }
        pool.pop(0)
    };
    let accepted = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut peer), Tracked(&startup), Tracked(&mut writer), Tracked(call) => Tracked(pushed) }
        pool.push(0, incoming)
    };
    proof_decl! {
        let ghost taken = taker.observation();
        let ghost installed = writer.observation();
        let ghost after_pop = view@;
        ThreadView::join_contains(view@, peer@);
        view = view.join(peer);
        pool.carry_ready(cap, base, after_pop, view@, startup);
        let tracked joined = group.join(taker);
        let tracked both = joined.join(writer);
        let tracked mut access = both.finish();
        let ghost remaining = access;
        let ghost live = remaining.live_entries();
        let ghost slot = if accepted.is_ok() { pushed.slot.unwrap() } else { 0u32 };
        let ghost fresh = if accepted.is_ok() {
            (slot as nat, pushed.publication.unwrap().stamp(), incoming)
        } else { (0nat, 0nat, 0u64) };
        let ghost actual = if first.is_some() {
            (removed.entry.unwrap().slot() as nat, removed.entry.unwrap().stamp(), first.unwrap())
        } else { (0nat, 0nat, 0u64) };
        assert(accepted.is_ok() == (installed.revision > 0));
        assert(installed.revision <= 2);
        // A miss needs an empty available order at the actual sample.
        // A push alone can only extend the initial pair.
        if first.is_none() {
            assert(taken.edits == 0 && taken.orders[0].len() == 0);
            assert(both.observation().revision == both.observation().edits);
            assert(taken.revision <= 1);
            assert(group.observation().orders[0] =~= seq![top.0 as u32, bottom.0 as u32]);
            if taken.revision == 0 {
                assert(taken.orders == group.observation().orders);
            } else {
                assert(installed.revision == 1);
                assert(installed.prior == group.observation().orders);
                assert(installed.prior.dom().contains(0nat) && installed.orders.dom().contains(0nat));
                assert(installed.orders[0].drop_first() == installed.prior[0]);
                assert(taken.orders == installed.orders);
            }
            assert(false);
        }
        assert(first.is_some());
        if installed.revision == 2 {
            assert(first.is_some() && taken.revision == 1);
        }
        let ghost takes_push = installed.revision == 1 || installed.reserved_prefix > 0;
        assert forall |entry: (nat, nat, u64)|
            #[trigger] tally(live, (0, Some(entry))) == tally(initial, (0, Some(entry)))
                + (if accepted.is_ok() && entry == fresh { 1int } else { 0int })
                - (if entry == actual { 1int } else { 0int }) by {
            let key = (0nat, Some(entry));
            assert(tally(live, key) == both.balance()(key));
            assert(both.balance()(key) == joined.balance()(key) + writer.changes()(key));
        }
        if installed.revision == 1 {
            // The push edits first. Admission then takes one from this
            // three-entry class, leaving the original pair available.
            assert(taken.revision == 2 && installed.prior == group.observation().orders);
            assert(installed.prior.dom().contains(0nat) && installed.orders.dom().contains(0nat));
            assert(installed.prior[0].contains(top.0 as u32));
            assert(installed.prior[0].contains(bottom.0 as u32));
            assert(installed.orders[0].drop_first() == installed.prior[0]);
            assert(remaining.order(0) == taken.orders[0]);
            assert(remaining.order(0) =~= seq![top.0 as u32, bottom.0 as u32]);
            assert(!remaining.order(0).contains(slot));
        } else {
            assert(taken.revision == 1);
            assert(taken.prior[0] =~= seq![top.0 as u32, bottom.0 as u32]);
            assert(taken.orders[0] =~= seq![bottom.0 as u32]);
            if accepted.is_ok() {
                assert(installed.prior[0] =~= seq![bottom.0 as u32]);
                assert(installed.orders[0].len() == 2);
                assert(installed.orders[0].drop_first() == installed.prior[0]);
                assert(installed.orders[0].drop_first()[0] == bottom.0 as u32);
                assert(installed.orders[0][1] == bottom.0 as u32);
                assert(installed.prior[0].contains(bottom.0 as u32));
                assert(slot != bottom.0 as u32);
                assert(remaining.order(0) == installed.orders[0]);
                if installed.reserved_prefix > 0 {
                    assert(installed.orders[0][0] != slot);
                    assert(!installed.orders[0].contains(slot));
                }
            } else {
                assert(accepted == Err(incoming));
                assert(remaining.order(0) =~= seq![bottom.0 as u32]);
                assert(!remaining.order(0).contains(top.0 as u32));
            }
        }
        assert(remaining.class_count(0) == if accepted.is_ok() { 2nat } else { 1nat });
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 2);
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked second_receipt;
    }
    let second = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(rights) => Tracked(second_receipt) }
        pool.pop(0)
    };
    proof_decl! {
        assert(second.is_some());
        assert(remaining.ordered(0));
        if accepted.is_err() {
            assert(!remaining.class_slots(0).contains(top.0));
            assert(tally(live, (0, Some(top))) == 0);
            assert(actual == top);
            assert(first == Some(top.2));
            assert(tally(live, (0, Some(bottom))) == 1);
            assert(remaining.order(0)[0] == bottom.0 as u32);
            assert(second_receipt.entry.unwrap().slot() == bottom.0 as u32);
            assert(live[bottom.0] == (bottom.1, 0nat, bottom.2));
            assert(second_receipt.entry.unwrap().stamp() == bottom.1);
            assert(second == Some(bottom.2));
            assert(access.order(0).len() == 0);
            assert(access.class_count(0) == 0);
        } else {
            if takes_push {
                assert(!remaining.class_slots(0).contains(slot as nat));
                assert(tally(live, (0, Some(fresh))) == 0);
                assert(actual == fresh);
                assert(tally(live, (0, Some(top))) == 1);
                assert(remaining.class_slots(0).contains(top.0));
                assert(remaining.order(0).contains(top.0 as u32));
                assert(remaining.order(0)[0] == top.0 as u32);
                assert(second_receipt.entry.unwrap().stamp() == top.1);
                assert(second == Some(top.2));
            } else {
                assert(installed.orders[0][0] == slot);
                if actual != top {
                    assert(tally(live, (0, Some(top))) == 1);
                    assert(remaining.class_slots(0).contains(top.0));
                    assert(remaining.order(0).contains(top.0 as u32));
                    assert(top.0 == slot as nat);
                    // Recycling the same physical slot cannot keep the older stamp.
                    assert(writer.changes()((0, Some(fresh))) == 1);
                    assert(top.1 < joined.first_stamp());
                    assert(both.balance()((0, Some(top))) == 0);
                    assert(false);
                }
                assert(tally(live, (0, Some(fresh))) == 1);
                assert(second_receipt.entry.unwrap().stamp() == fresh.1);
                assert(second == Some(incoming));
            }
            assert(removed.entry.unwrap().stamp() == if takes_push { fresh.1 } else { top.1 });
            assert(tally(live, (0, Some(bottom))) == 1);
            assert(access.order(0) =~= seq![bottom.0 as u32]);
        }
        let tracked last_receipt;
    }
    let last = {
        proof_with! { Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup), Tracked(&mut access), Tracked(second_receipt.rights) => Tracked(last_receipt) }
        pool.pop(0)
    };
    proof! {
        if accepted.is_ok() {
            assert(last == Some(bottom.2));
            assert(last_receipt.entry.unwrap().stamp() == bottom.1);
        } else {
            assert(last.is_none());
        }
        assert(access.order(0).len() == 0);
    }
    proof_decl! { let ghost edit = (installed.revision, installed.reserved_prefix); }
    proof_with! { |= Ghost(edit) }
    (accepted, (first, second, last))
}

/// One pop and one whole-class drain race without a writer. If the pop
/// reserves first, it takes the top and the callback gets the suffix. If
/// the drain reserves first, the callback gets everything. Joining the
/// workers also accounts for the original stamps of equal-valued entries.
#[verus_verify(spinoff_prover)]
#[verus_spec(result =>
    with Ghost(cap): Ghost<usize>, Ghost(base): Ghost<int>, Tracked(current): Tracked<ViewSeen>,
        Tracked(start): Tracked<SizeClassPoolInitial>, Tracked(held): Tracked<SizeClassPoolAccess>
        -> delivered: Ghost<Seq<u64>>
    requires
        class < CLASSES, pool.ready(cap, base, current@, start), pool.can_issue_credit(base, start),
        held.valid(), held.private(), held.vault_id() == pool.vault_id(),
        held.roster_id() == pool.slot_actor_id(), held.classes() == CLASSES as nat,
        held.capacity() == pool.slots(),
        held.class_count(class as nat) > 0 ==> held.ordered(class as nat),
    ensures
        delivered@.len() + (result.is_some() as int) == held.class_count(class as nat),
        result matches Some(item) ==> {
            let slot = held.order(class as nat)[0] as nat;
            &&& held.live_entries().dom().contains(slot)
            &&& held.live_entries()[slot].2 == item
        },
        forall|i: int| 0 <= i < held.order(class as nat).len() ==>
            held.live_entries().dom().contains((#[trigger] held.order(class as nat)[i]) as nat),
        forall|i: int| 0 <= i < delivered@.len() ==>
            #[trigger] delivered@[i] == held.live_entries()[
                held.order(class as nat)[i + (result.is_some() as int)] as nat
            ].2,
)]
pub(super) fn a_pop_and_a_drain_share_the_original_class<const CLASSES: usize>(
    pool: &SizeClassPool<CLASSES>,
    class: usize,
) -> Option<u64> {
    proof_decl! {
        let ghost c = class as nat;
        let ghost initial = held.live_entries();
        let ghost order = held.order(c);
        let tracked mut startup = start;
        let tracked mut view = current;
        let tracked mut peer = current;
        let ghost before = startup;
        let tracked rights = pool.issue_return_rights(base, &mut startup, 1);
        pool.ready_after_update(cap, base, view@, before, startup);
        let ghost before = startup;
        let tracked all = pool.issue_return_rights(base, &mut startup, pool.slots());
        pool.ready_after_update(cap, base, view@, before, startup);
        let tracked (group, mut reader) = held.start_scope().fork();
        let tracked (group, mut drainer) = group.fork();
        let tracked popped;
        let tracked batch;
    }
    let result = {
        proof_with! {
            Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup),
            Tracked(&mut reader), Tracked(rights) => Tracked(popped)
        }
        pool.pop(class)
    };
    let sink = verus_exec_expr! { |_v: u64| {} };
    {
        proof_with! {
            Ghost(cap), Ghost(base), Tracked(&mut peer), Tracked(&startup),
            Tracked(&mut drainer), Tracked(all) => Tracked(batch)
        }
        pool.drain_class(class, sink);
    }
    proof_decl! {
        let ghost read = reader.observation();
        let ghost drain = drainer.observation();
        let ghost count = batch.order.len();
        let ghost offset = result.is_some() as int;
        let tracked joined = group.join(drainer);
        let tracked both = joined.join(reader);
        let tracked after = both.finish();
        let ghost live = after.live_entries();
        let ghost last = both.observation();
        assert(group.observation().orders[c] == order);
        assert(joined.observation().orders == drain.orders);
        assert(last.revision == read.edits + drain.edits);
        assert(last.revision >= read.revision && last.revision >= drain.revision);
        assert(read.edits == offset);
        assert(drain.edits == if count == 0 { 0nat } else { 1nat });
        assert(drain.orders.dom().contains(c) && drain.orders[c].len() == 0);
        if result.is_some() {
            if count > 0 {
                assert(read.author != drain.author);
                assert(read.revision != drain.revision);
                if drain.revision == 1 {
                    assert(read.revision == 2 && read.prior == drain.orders);
                    assert(false);
                }
                assert(read.revision == 1 && drain.revision == 2);
                assert(drain.prior == read.orders);
                assert(batch.order == read.orders[c]);
            } else {
                assert(read.revision == 1);
                if drain.revision == 0 {
                    assert(drain.orders == read.prior);
                    assert(false);
                }
                assert(read.orders == drain.orders);
                assert(batch.order =~= read.orders[c]);
            }
            assert(read.prior[c] == order);
            assert(order.len() > 0 && batch.order == order.drop_first());
        } else {
            if count > 0 {
                assert(drain.revision == 1);
                assert(drain.prior[c] == order);
            } else {
                assert(drain.revision == 0 && drain.orders[c] == order);
            }
            assert(batch.order =~= order);
        }
        assert(after.order(c).len() == 0);
        assert(order.len() == count + offset);
        assert(both.balance()((c, None)) == held.class_count(c) - count - offset);
        assert(tally(live, (c, None)) == both.balance()((c, None)));
        assert(after.class_count(c) == both.balance()((c, None)));
        if held.class_count(c) > 0 {
            assert(held.ordered(c));
            assert(held.class_count(c) == order.len());
        }
        assert(both.balance()((c, None)) == 0);
        assert(after.class_count(c) == 0);
        after.class_count_zero_iff_empty(c);
        assert(after.class_slots(c).is_empty());
        let ghost taken = if result.is_some() {
            (popped.entry.unwrap().slot() as nat, popped.entry.unwrap().stamp(), result.unwrap())
        } else { (0nat, 0nat, 0u64) };
        assert forall|entry: (nat, nat, u64)|
            #[trigger] tally(live, (c, Some(entry))) == tally(initial, (c, Some(entry)))
                - (if result.is_some() && entry == taken { 1int } else { 0int })
                - (if batch.entries.dom().contains(entry.0)
                    && batch.entries[entry.0].stamp() == entry.1
                    && batch.entries[entry.0].value() == entry.2 { 1int } else { 0int }) by {
            let key = (c, Some(entry));
            assert(tally(live, key) == both.balance()(key));
            assert(both.balance()(key) == joined.balance()(key) + reader.changes()(key));
            assert(joined.balance()(key) == group.balance()(key) + drainer.changes()(key));
        }
        if result.is_some() {
            assert(tally(live, (c, Some(taken))) >= 0);
            assert(tally(initial, (c, Some(taken))) == 1);
            assert(tally(live, (c, Some(taken))) == 0);
            assert(held.class_slots(c).contains(taken.0));
            assert(order.contains(taken.0 as u32));
            if batch.entries.dom().contains(taken.0) {
                let e = batch.entries[taken.0];
                let other = (taken.0, e.stamp(), e.value());
                assert(tally(live, (c, Some(other))) >= 0);
                assert(tally(initial, (c, Some(other))) == 1);
                assert(other == taken);
                assert(false);
            }
            assert(!batch.entries.dom().contains(taken.0));
            assert(!batch.order.contains(taken.0 as u32));
            let i = choose|i: int| 0 <= i < order.len() && order[i] == taken.0 as u32;
            if i > 0 {
                assert(batch.order[i - 1] == taken.0 as u32);
                assert(batch.order.contains(taken.0 as u32));
            }
            assert(order[0] as nat == taken.0);
            assert(result == Some(initial[order[0] as nat].2));
            assert(popped.entry.unwrap().stamp() == initial[order[0] as nat].0);
        }
        assert forall|i: int| 0 <= i < count implies {
            let slot = order[i + offset] as nat;
            &&& initial.dom().contains(slot)
            &&& initial[slot].0 == batch.entries[slot].stamp()
            &&& initial[slot].1 == c
            &&& #[trigger] batch.delivered[i] == initial[slot].2
        } by {
            assert(batch.order[i] == order[i + offset]);
            let slot = batch.order[i] as nat;
            let item = batch.entries[slot];
            assert(batch.entries.dom().contains(slot));
            assert(item.value() == batch.delivered[i]);
            let entry = (slot, item.stamp(), item.value());
            assert(tally(live, (c, Some(entry))) >= 0);
            assert(tally(initial, (c, Some(entry))) == 1);
        }
        let ghost values = batch.delivered;
        assert forall|i: int| 0 <= i < order.len() implies
            initial.dom().contains((#[trigger] order[i]) as nat) by {
            if i >= offset {
                assert(0 <= i - offset < count);
                assert(batch.delivered[i - offset] == initial[order[i] as nat].2);
            } else {
                assert(order[0] as nat == taken.0);
                assert(tally(initial, (c, Some(taken))) == 1);
            }
        }
        assert forall|i: int| 0 <= i < values.len() implies
            #[trigger] values[i] == initial[order[i + offset] as nat].2 by {
            assert(batch.delivered[i] == initial[order[i + offset] as nat].2);
        }
    }
    proof_with! { |= Ghost(values) }
    result
}

/// Seed a new class with any sequence that fits, then race an independent
/// pop against a full drain. The pop followed by every callback is the
/// reverse of the input. No distinctness assumption applies to the values.
#[verus_verify(spinoff_prover)]
#[verus_spec(item =>
    with Ghost(base): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
        -> delivered: Ghost<Seq<u64>>
    requires values@.len() <= SizeClassPool::<1>::DEFAULT_MAX_ENTRIES,
    ensures
        values@.len() == (item.is_some() as int) + delivered@.len(),
        item matches Some(x) ==> values@.len() > 0 && x == values@[values@.len() - 1],
        forall|i: int| 0 <= i < delivered@.len() ==>
            #[trigger] delivered@[i] == values@[delivered@.len() - 1 - i],
)]
pub(super) fn shared_withdrawals_reverse_the_input(values: &[u64]) -> Option<u64> {
    proof_decl! { let tracked created; }
    let pool = {
        proof_with! { Ghost(base), Tracked(initial) => Tracked(created) }
        SizeClassPool::<1>::new()
    };
    proof_decl! {
        let ghost cap = SizeClassPool::<1>::DEFAULT_MAX_ENTRIES;
        let tracked (mut view, mut startup) = created;
        pool.project_started(cap, base, view@, startup);
        let ghost before = startup;
        let tracked mut access = startup.take_access();
        pool.ready_after_take_access(cap, base, view@, before, startup);
        assert(access.class_slots(0) =~= Set::empty());
        access.class_count_zero_iff_empty(0);
    }
    let mut i = 0usize;
    #[verus_spec(
        invariant
            i <= values@.len() <= cap,
            pool.slots() == cap,
            pool.ready(cap, base, view@, startup), pool.can_issue_credit(base, startup),
            startup.credit_calls() == i,
            access.valid(), access.private(), access.classes() == 1,
            access.vault_id() == pool.vault_id(), access.roster_id() == pool.slot_actor_id(),
            access.capacity() == pool.slots(), access.class_count(0) == i,
            i > 0 ==> access.ordered(0),
            forall|j: int| 0 <= j < i ==> {
                let slot = (#[trigger] access.order(0)[j]) as nat;
                &&& access.live_entries().dom().contains(slot)
                &&& access.live_entries()[slot].2 == values@[i - 1 - j]
            },
        decreases values@.len() - i
    )]
    while i < values.len() {
        proof_decl! {
            let ghost before = startup;
            let tracked call = pool.issue_credit(base, &mut startup, CreditRequest::Reserve);
            pool.ready_after_update(cap, base, view@, before, startup);
            let ghost prior = access;
            let tracked receipt;
        }
        let accepted = {
            proof_with! {
                Ghost(cap), Ghost(base), Tracked(&mut view), Tracked(&startup),
                Tracked(&mut access), Tracked(call) => Tracked(receipt)
            }
            pool.push(0, values[i])
        };
        proof! {
            if accepted.is_err() {
                pool.refusal_bound(base, &startup, receipt.credit.tracked_borrow());
                assert(false);
            }
            assert(accepted == Ok(()));
            let slot = receipt.slot.unwrap();
            assert(access.order(0) == seq![slot] + prior.order(0));
            assert(access.class_count(0) == i + 1);
            assert forall|j: int| 0 <= j <= i implies {
                let key = (#[trigger] access.order(0)[j]) as nat;
                &&& access.live_entries().dom().contains(key)
                &&& access.live_entries()[key].2 == values@[i - j]
            } by {
                if j > 0 {
                    let key = access.order(0)[j] as nat;
                    assert(key == prior.order(0)[j - 1] as nat);
                    assert(prior.live_entries().dom().contains(key));
                    assert(key != slot as nat);
                }
            }
        }
        i += 1;
    }
    proof_decl! {
        let ghost before = access;
        let ghost callbacks;
    }
    let item = {
        proof_with! {
            Ghost(cap), Ghost(base), Tracked(view), Tracked(startup), Tracked(access) => Ghost(callbacks)
        }
        a_pop_and_a_drain_share_the_original_class(&pool, 0)
    };
    proof! {
        let offset = item.is_some() as int;
        assert(values@.len() == offset + callbacks.len());
        if item.is_some() {
            assert(before.live_entries()[before.order(0)[0] as nat].2 == values@[values@.len() - 1]);
            assert(item == Some(values@[values@.len() - 1]));
        }
        assert forall|j: int| 0 <= j < callbacks.len() implies
            #[trigger] callbacks[j] == values@[callbacks.len() - 1 - j] by {
            let slot = before.order(0)[j + offset] as nat;
            assert(callbacks[j] == before.live_entries()[slot].2);
            assert(before.live_entries()[slot].2 == values@[values@.len() - 1 - (j + offset)]);
        }
    }
    proof_with! { |= Ghost(callbacks) }
    item
}
