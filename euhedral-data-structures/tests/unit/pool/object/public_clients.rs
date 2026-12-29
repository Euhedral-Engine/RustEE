// verus: proven
#![cfg(verus_keep_ghost)]
//! Constructor-rooted checkout and return through both public object pool interfaces.

use crate::pool::object::Checkout;
use crate::pool::return_drop::Reset;
use crate::pool::{MAX_CAPACITY, PoolRecycler, SharedPool, SinglePool};
use crate::queues::queue_utils::rounded_power_of_two;
use crate::queues::{OwnsOccurrence, QueueRead, QueueShared};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::arithmetic::power2::pow2;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;

#[verus_verify]
#[verus_spec(result =>
    with Tracked(closed): Tracked<&GhostVar<bool>>, Tracked(shared): Tracked<&QueueShared>,
        Tracked(owned): Tracked<OwnsOccurrence<u64>>, Tracked(view): Tracked<&mut ViewSeen>
    requires
        closed.id() == recycler.gate_id(), closed@,
        shared.id() == recycler.queue_credential(),
        owned.occurrence().value == value,
    ensures result == Err(value),
)]
fn retained_recycler_refuses_closed_return(
    recycler: &PoolRecycler<u64>,
    value: u64,
) -> Result<(), u64> {
    proof_decl! { let tracked receipt; }
    let result = {
        proof_with! {
            Tracked(view), Tracked(Some(closed)), Tracked(Some(shared)),
            Tracked(owned) => Tracked(receipt)
        }
        recycler.try_recycle(value)
    };
    proof! {
        assert(receipt.rejected == Some(owned));
        assert(receipt.rejected.unwrap().occurrence().value == value);
    }
    result
}

#[verus_verify]
#[verus_spec(result =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures result == Err(value),
)]
pub(super) fn single_pool_factory_item_is_preserved_after_close(value: u64) -> Result<(), u64> {
    proof_decl! { let tracked fresh; }
    let mut pool = {
        proof_with! { Ghost(namespace) => Tracked(fresh) }
        SinglePool::<u64>::new()
    };
    let recycler = pool.recycler();
    let factory = verus_exec_expr! { || -> (out: u64) ensures out == value { value } };
    proof_decl! { let tracked made; }
    let item = {
        proof_with! { Tracked(QueueRead::Fresh(&fresh)) => Tracked(made) }
        pool.get_or_create(factory)
    };
    proof_decl! {
        assert(made.hit.is_none());
        assert(item == value);
        let tracked mut view = initial;
        let tracked peer = fresh.share();
        let tracked closed;
    }
    {
        proof_with! { Tracked(&mut view) => Tracked(closed) }
        pool.close();
    }
    proof_with! { Tracked(&closed), Tracked(&peer), Tracked(made.selected), Tracked(&mut view) }
    retained_recycler_refuses_closed_return(&recycler, item)
}

#[verus_verify]
#[verus_spec(result =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures result == Err(value),
)]
pub(super) fn shared_pool_factory_item_is_preserved_after_close(value: u64) -> Result<(), u64> {
    proof_decl! { let tracked fresh; }
    let pool = {
        proof_with! { Ghost(namespace) => Tracked(fresh) }
        SharedPool::<u64>::new()
    };
    let recycler = pool.recycler();
    let factory = verus_exec_expr! { || -> (out: u64) ensures out == value { value } };
    proof_decl! { let tracked made; }
    let item = {
        proof_with! { Tracked(QueueRead::Fresh(&fresh)), Tracked(None), Tracked(None) => Tracked(made) }
        pool.get_or_create(factory)
    };
    proof_decl! {
        assert(made.0.hit.is_none());
        assert(item == value);
        let tracked mut view = initial;
        let tracked peer = fresh.share();
        let tracked closed;
    }
    {
        proof_with! { Tracked(&mut view) => Tracked(closed) }
        pool.close();
    }
    proof_with! { Tracked(&closed), Tracked(&peer), Tracked(made.0.selected), Tracked(&mut view) }
    retained_recycler_refuses_closed_return(&recycler, item)
}

#[verus_verify]
#[verus_spec(result =>
    with Ghost(namespace): Ghost<int>
    ensures result == (Some(second), Some(first), None),
)]
pub(super) fn single_refill_delivers_both_owned_occurrences(
    first: u64,
    second: u64,
) -> (Option<u64>, Option<u64>, Option<u64>) {
    proof_decl! { let tracked fresh; }
    let mut pool = {
        proof_with! { Ghost(namespace) => Tracked(fresh) }
        SinglePool::<u64>::new()
    };
    proof_decl! {
        let tracked mut writer = fresh.writer();
        let tracked mut a = OwnsOccurrence::new(first);
        let tracked mut b = OwnsOccurrence::new(second);
        a.distinct(&mut b);
        let ghost left = a.occurrence();
        let ghost right = b.occurrence();
        let tracked sent_a;
        let tracked sent_b;
    }
    let a_result = {
        proof_with! { Tracked(&mut writer), Tracked(a) => Tracked(sent_a) }
        pool.try_recycle(first)
    };
    let b_result = {
        proof_with! { Tracked(&mut writer), Tracked(b) => Tracked(sent_b) }
        pool.try_recycle(second)
    };
    proof_decl! {
        assert(a_result.is_ok() && b_result.is_ok());
        assert(sent_a.accepted.unwrap().before.tail() == 0);
        assert(sent_b.accepted.unwrap().before.tail() == 1);
        assert(writer.progress().unwrap().tail == 2);
        let tracked got_b;
        let tracked got_a;
        let tracked empty;
    }
    let b_value = {
        proof_with! { Tracked(QueueRead::Writer(&writer)) => Tracked(got_b) }
        pool.take()
    };
    proof! {
        assert(b_value.is_some());
        assert(pool.read_position() == 2);
        assert(pool.buffered_positions() == seq![0nat]);
        let _snapshot = pool.locate(create_open_invariant_credit(), sent_a.accepted.tracked_borrow(), left);
        assert(pool.buffered_positions()[0] == sent_a.accepted.unwrap().before.tail());
        assert(pool.buffered_occurrences()[0] == left);
        assert(got_b.item.unwrap().position() == 1);
        sent_b.accepted.tracked_borrow().matches_checkout(
            got_b.item.tracked_borrow(), pool.ledger_id(), pool.queue_id(),
            pool.queue_bound(), right, got_b.item.unwrap().occurrence(),
        );
    }
    let a_value = {
        proof_with! { Tracked(QueueRead::Writer(&writer)) => Tracked(got_a) }
        pool.take()
    };
    proof! {
        assert(a_value.is_some());
        assert(got_a.item.unwrap().position() == 0);
        sent_a.accepted.tracked_borrow().matches_checkout(
            got_a.item.tracked_borrow(), pool.ledger_id(), pool.queue_id(),
            pool.queue_bound(), left, got_a.item.unwrap().occurrence(),
        );
        assert(got_a.item.unwrap().occurrence().id != got_b.item.unwrap().occurrence().id);
    }
    proof_decl! {
        let tracked a = got_a.item.tracked_unwrap();
        let tracked mut b = got_b.item.tracked_unwrap();
        b.update(first);
        let ghost reset = b.occurrence();
        assert(reset.id != left.id && reset.value == left.value);
        let tracked resent_a;
        let tracked resent_b;
        let tracked again;
        let tracked final_b;
        let tracked disposed;
    }
    let a_returned = {
        proof_with! { Tracked(&mut writer), Tracked(a) => Tracked(resent_a) }
        pool.try_recycle(first)
    };
    let b_returned = {
        proof_with! { Tracked(&mut writer), Tracked(b) => Tracked(resent_b) }
        pool.try_recycle(first)
    };
    let duplicate = {
        proof_with! { Tracked(QueueRead::Writer(&writer)) => Tracked(again) }
        pool.take()
    };
    proof_decl! {
        assert(a_returned.is_ok() && b_returned.is_ok());
        assert(duplicate.is_some() && again.item.unwrap().position() == 3);
        resent_b.accepted.tracked_borrow().matches_checkout(
            again.item.tracked_borrow(), pool.ledger_id(), pool.queue_id(),
            pool.queue_bound(), reset, again.item.unwrap().occurrence(),
        );
        assert(pool.buffered_positions() == seq![2nat]);
        assert(resent_a.accepted.unwrap().before.tail() == 2);
        let tracked b = again.item.tracked_unwrap();
    }
    let b_queued = {
        proof_with! { Tracked(&mut writer), Tracked(b) => Tracked(final_b) }
        pool.try_recycle(duplicate.unwrap())
    };
    proof_decl! {
        let ghost positions = pool.buffered_positions();
        let ghost ledger = pool.ledger_id();
    }
    {
        proof_with! { Tracked(QueueRead::Writer(&writer)) => Tracked(disposed) }
        pool.clear()
    };
    proof! {
        assert(b_queued.is_ok());
        assert(disposed.local.len() == 1);
        assert(positions[0] == 2);
        assert(disposed.local[0].removed_at(ledger, positions[0], disposed.buffered[0]));
        assert(disposed.queued.len() == 1);
        assert(disposed.batch.steps[0].before.head == 4);
        resent_a.accepted.tracked_borrow().matches_disposal(
            disposed.local.tracked_borrow(0), pool.ledger_id(), pool.queue_id(),
            pool.queue_bound(), left, disposed.buffered[0],
        );
        final_b.accepted.tracked_borrow().matches_disposal(
            disposed.queued.tracked_borrow(0), pool.ledger_id(), pool.queue_id(),
            pool.queue_bound(), reset, disposed.batch.steps[0].item(),
        );
        assert(disposed.buffered[0].id != disposed.batch.steps[0].item().id);
    }
    let none = {
        proof_with! { Tracked(QueueRead::Writer(&writer)) => Tracked(empty) }
        pool.take()
    };
    (b_value, a_value, none)
}

#[verus_verify]
#[verus_spec(result =>
    with Ghost(namespace): Ghost<int>
    ensures result == (Some(first), second, fallback),
)]
pub(super) fn shared_checkout_and_factory_consume_the_two_returns_in_order(
    first: u64,
    second: u64,
    fallback: u64,
) -> (Option<u64>, u64, u64) {
    proof_decl! { let tracked created; }
    let result = {
        proof_with! { Ghost(namespace), Ghost(true) => Tracked(created) }
        SharedPool::<u64>::with_capacity(2)
    };
    proof! {
        assert(2 <= MAX_CAPACITY) by (compute);
        assert(pow2(1) == 2) by {
            reveal_with_fuel(vstd::arithmetic::power::pow, 3);
        }
        rounded_power_of_two(2, 1);
    }
    let pool = result.unwrap();
    proof_decl! {
        let tracked mut writer = created.0.tracked_unwrap().writer();
        let tracked a = OwnsOccurrence::new(first);
        let tracked b = OwnsOccurrence::new(second);
        let ghost left = a.occurrence();
        let ghost right = b.occurrence();
        let tracked sent_a;
        let tracked sent_b;
    }
    let a_result = {
        proof_with! { Tracked(&mut writer), Tracked(a) => Tracked(sent_a) }
        pool.try_recycle(first)
    };
    let b_result = {
        proof_with! { Tracked(&mut writer), Tracked(b) => Tracked(sent_b) }
        pool.try_recycle(second)
    };
    proof_decl! {
        assert(pool.queue_bound() >= 2);
        assert(a_result.is_ok() && b_result.is_ok());
        assert(sent_a.accepted.unwrap().before.tail() == 0);
        assert(sent_b.accepted.unwrap().before.tail() == 1);
        let tracked got_a;
        let tracked got_b;
        let tracked empty;
    }
    let a_value = {
        proof_with! { Tracked(QueueRead::Writer(&writer)), Tracked(None), Tracked(created.1) => Tracked(got_a) }
        pool.take()
    };
    proof! {
        assert(a_value.is_some());
        sent_a.accepted.tracked_borrow().matches_checkout(
            got_a.0.item.tracked_borrow(), pool.ledger_id(), pool.queue_id(),
            pool.queue_bound(), left, got_a.0.item.unwrap().occurrence(),
        );
    }
    let factory = verus_exec_expr! { || -> (out: u64) ensures out == fallback { fallback } };
    let b_value = {
        proof_with! { Tracked(QueueRead::Writer(&writer)), Tracked(None), Tracked(got_a.1) => Tracked(got_b) }
        pool.get_or_create(factory)
    };
    proof! {
        assert(got_b.0.hit.is_some());
        sent_b.accepted.tracked_borrow().matches_checkout(
            &got_b.0.selected, pool.ledger_id(), pool.queue_id(),
            pool.queue_bound(), right, got_b.0.selected.occurrence(),
        );
    }
    let factory = verus_exec_expr! { || -> (out: u64) ensures out == fallback { fallback } };
    let created_value = {
        proof_with! { Tracked(QueueRead::Writer(&writer)), Tracked(None), Tracked(got_b.1) => Tracked(empty) }
        pool.get_or_create(factory)
    };
    proof! {
        assert(empty.0.hit.is_none());
        assert(empty.1.unwrap().published() == 2);
    }
    proof_decl! {
        let tracked sharing = pool.share_consumption(
            create_open_invariant_credit(), empty.1.tracked_unwrap(),
        );
        let tracked pass = sharing.borrow();
        let tracked shared = writer.share();
    }
    proof! {
        let snapshot = pool.locate(create_open_invariant_credit(), sent_a.accepted.tracked_borrow(), left);
        assert(snapshot.2.accepted(0, left));
        assert(snapshot.0.head > 0 || snapshot.0.slots[0].item == left);
    }
    proof_decl! {
        let tracked peer = shared.duplicate();
        let tracked mut another_writer = peer.writer();
        let tracked pending = got_b.0.selected;
        let ghost original = pending.occurrence();
        let tracked sent;
        let tracked check;
    }
    let result = {
        proof_with! { Tracked(&mut another_writer), Tracked(pending) => Tracked(sent) }
        pool.try_recycle(b_value)
    };
    proof! {
        if result.is_ok() {
            let tracked offered = sent.accepted.tracked_borrow();
            let history = pool.locate(create_open_invariant_credit(), offered, original);
            assert(offered.before.tail() < history.0.tail());
            assert(offered.before.tail() > sent_b.accepted.unwrap().before.tail());
            assert(offered.before.tail() != sent_b.accepted.unwrap().before.tail());
        } else {
            assert(result == Err(second));
            assert(sent.rejected == Some(pending));
        }
    }
    let checkout = {
        proof_with! { Tracked(QueueRead::Shared(&peer)), Tracked(Some(pass)), Tracked(None) => Tracked(check) }
        pool.take()
    };
    proof! {
        if checkout.is_some() {
            assert(check.0.source matches Checkout::Polled(Some(batch))
                && check.0.item.unwrap().position() == batch.steps[0].before.head);
            let tracked left_read = got_a.0.item.tracked_unwrap();
            let tracked mut right_read = check.0.item.tracked_unwrap();
            right_read.distinct_position(&left_read, pool.ledger_id());
            assert(right_read.position() != left_read.position());
            if result.is_ok() && sent.accepted.unwrap().before.tail() == right_read.position() {
                sent.accepted.tracked_borrow().matches_checkout(
                    &right_read, pool.ledger_id(), pool.queue_id(), pool.queue_bound(),
                    original, right_read.occurrence(),
                );
                assert(checkout == Some(second));
            }
        }
    }
    let _cleared = {
        proof_with! { Tracked(QueueRead::Shared(&shared)), Tracked(Some(pass)) => _ }
        pool.clear()
    };
    (a_value, b_value, created_value)
}

#[verus_verify]
#[verus_spec(result =>
    with Ghost(namespace): Ghost<int>, Tracked(initial): Tracked<ViewSeen>
    ensures result.0 == middle,
)]
pub(super) fn buffered_box_keeps_its_return_receipt_when_detached(
    first: u64,
    middle: u64,
    last: u64,
    reset: Reset<u64>,
    other: Reset<u64>,
    automatic: bool,
) -> (u64, bool) {
    proof_decl! { let tracked fresh; }
    let mut pool = {
        proof_with! { Ghost(namespace) => Tracked(fresh) }
        SinglePool::<Box<u64>>::new()
    };
    let a = Box::new(first);
    let b = Box::new(middle);
    let c = Box::new(last);
    proof_decl! {
        let tracked mut writer = fresh.writer();
        let tracked left = OwnsOccurrence::new(a);
        let tracked center = OwnsOccurrence::new(b);
        let tracked right = OwnsOccurrence::new(c);
        let ghost original = center.occurrence();
        let tracked sent_a;
        let tracked sent_b;
        let tracked sent_c;
        let tracked checkout;
    }
    let ok_a = {
        proof_with! { Tracked(&mut writer), Tracked(left) => Tracked(sent_a) }
        pool.try_recycle(a)
    };
    let ok_b = {
        proof_with! { Tracked(&mut writer), Tracked(center) => Tracked(sent_b) }
        pool.try_recycle(b)
    };
    let ok_c = {
        proof_with! { Tracked(&mut writer), Tracked(right) => Tracked(sent_c) }
        pool.try_recycle(c)
    };
    let third = {
        proof_with! { Tracked(QueueRead::Writer(&writer)) => Tracked(checkout) }
        pool.take()
    };
    proof_decl! {
        assert(ok_a.is_ok() && ok_b.is_ok() && ok_c.is_ok());
        assert(third.is_some());
        assert(pool.buffered_positions() == seq![0nat, 1nat]);
        let tracked shared = writer.share();
        let tracked detached;
        let ghost guarded;
        let ghost returned;
    }
    let second = {
        proof_with! { Tracked(&shared) => Ghost(guarded) }
        pool.take_with_reset(reset)
    };
    let guard = second.unwrap();
    let value = {
        proof_with! { => Tracked(detached) }
        guard.into_box()
    };
    proof! {
        assert(guarded.item.unwrap().position() == 1);
        let ghost removed = guarded.item.unwrap().occurrence();
        assert(detached.received(pool.ledger_id(), 1, removed));
        sent_b.accepted.tracked_borrow().matches_checkout(
            &detached, pool.ledger_id(), pool.queue_id(), pool.queue_bound(), original, removed,
        );
        assert(*value == middle);
        assert(detached.previous(pool.ledger_id()) == Some(1nat));
    }
    let payload = *value;
    proof_decl! {
        let tracked mut rewriter = shared.duplicate().writer();
        let tracked replay;
    }
    let reoffered = {
        proof_with! { Tracked(&mut rewriter), Tracked(detached) => Tracked(replay) }
        pool.try_recycle(value)
    };
    proof! {
        if reoffered.is_ok() {
            let tracked sent = replay.accepted.tracked_borrow();
            assert(sent.before.tail() > sent_b.accepted.unwrap().before.tail());
            assert(sent.before.tail() > 1);
            let ghost item = replay.observed.original;
            assert(item.id == original.id);
            let _snapshot = pool.locate(create_open_invariant_credit(), sent, item);
        } else {
            assert(replay.rejected == Some(detached));
        }
    }
    let pending = {
        proof_with! { Tracked(&shared) => Ghost(returned) }
        pool.take_with_reset(other)
    };
    let mut guard = pending.unwrap();
    proof_decl! {
        assert(returned.item.unwrap().position() == 0);
        let tracked mut view = initial;
        let tracked receipt;
    }
    if automatic {
        proof_decl! { let ghost outcome; }
        proof_with! { Tracked(&mut view) => Ghost(outcome) }
        guard.return_on_drop();
        proof! {
            assert(outcome.is_some());
            let (accepted, receipt) = outcome.unwrap();
            if accepted {
                assert(receipt.accepted.is_some());
                assert(receipt.offer_observation().unwrap().original.id == returned.item.unwrap().occurrence().id);
                assert(receipt.accepted.unwrap().before.tail() > sent_a.accepted.unwrap().before.tail());
            }
        }
        return (payload, reoffered.is_ok());
    }
    let accepted = {
        proof_with! { Tracked(&mut view) => Tracked(receipt) }
        guard.recycle()
    };
    proof! {
        if accepted {
            let tracked sent = receipt.accepted.tracked_borrow();
            let ghost item = receipt.offer_observation().unwrap().original;
            assert(item.id == returned.item.unwrap().occurrence().id);
            assert(sent.before.tail() > sent_a.accepted.unwrap().before.tail());
            let _snapshot = pool.locate(create_open_invariant_credit(), sent, item);
        } else {
            assert(receipt.accepted.is_none());
        }
    }
    (payload, reoffered.is_ok())
}
