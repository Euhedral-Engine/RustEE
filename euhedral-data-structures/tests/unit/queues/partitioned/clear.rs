// verus: proven
//! Hold the actual partition writer stationary so its ticket bounds the discarded interval.

use crate::queues::{Multi, PartitionedSpmcQueue, PartitionedSpscQueue, Single};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::invariant::create_open_invariant_credit;
use vstd::prelude::*;

#[verus_verify(spinoff_prover)]
fn a_selected_clear_takes_both_publications_across_the_link() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        Multi::permits_shared_ownership();
        let tracked histories;
        let tracked rights;
    }
    let (queue, mut producer, consumer) = {
        proof_with! { Ghost(true) => (Tracked(histories), _, Tracked(rights)) }
        PartitionedSpmcQueue::<u64>::with_partitions_and_handles(2, 2)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        consumer.shared_consumers();
        let ghost handle = consumer.consumer_partitions()[1];
        queue.partition_ready(1);
        handle.bind_spsc_ready_from_queue(&queue.configured()[1]);
        let ghost original = rights.unwrap();
        let tracked mut idle = rights.tracked_unwrap();
    }
    let left = {
        proof_with! { Tracked(&mut produce) => (_, _) }
        producer.offer_to(0, 8)
    };
    let first = {
        proof_with! { Tracked(&mut produce) => (_, _) }
        producer.offer_to(1, 31)
    };
    proof_decl! { let ghost published = producer.checkout_view(); }
    let second = {
        proof_with! { Tracked(&mut produce) => (_, _) }
        producer.offer_to(1, 32)
    };
    proof_decl! {
        assert(left.is_ok() && first.is_ok() && second.is_ok());
        producer.producer_view();
        producer.expose_views();
        let tracked view = producer.borrow_checkout_view();
        let ghost visible = view@;
        let tracked request = Some((idle.tracked_remove(1), view));
        let tracked returned;
        let tracked unused;
    }
    let missing = {
        proof_with! {
            Tracked(&mut consume), Tracked(None), Tracked(request), Tracked(None)
                => (_, Tracked(unused), Tracked(returned))
        }
        consumer.clear_partition(9)
    };
    proof_decl! {
        assert(!missing && unused.is_none() && returned == request);
        let tracked backing;
        let tracked next;
    }
    let cleared = {
        proof_with! {
            Tracked(&mut consume), Tracked(None), Tracked(returned), Tracked(None)
                => (_, Tracked(backing), Tracked(next))
        }
        consumer.clear_partition(1)
    };
    let writer = &producer.producers[1];
    proof! {
        assert(cleared && backing.is_some());
        let tracked receipt = backing.tracked_unwrap();
        receipt.expose(&handle, cleared);
        let tracked batch = receipt.batch(0usize);
        assert(batch.start == 0 && receipt.acquired_head(0usize) == 0);
        assert(writer.spsc_registry() == handle.spsc_registry());
        assert(writer.spsc_ticket() == 2);
        assert(writer.enqueued_ticket(0).unwrap().item() == 31u64);
        assert(writer.enqueued_ticket(1).unwrap().item() == 32u64);
        ThreadView::contains_trans(visible, published, writer.enqueued_ticket(0).unwrap().published_view());
        assert forall |t: int| 0 <= t < 2 implies
            (#[trigger] writer.enqueued_ticket(t) matches Some(e)
                && e.registry() == writer.spsc_registry()
                && e.ticket() == t && visible.contains(e.published_view())) by {
            assert(t == 0 || t == 1);
        };
        batch.cleared_visible_range(&handle, writer, visible, create_open_invariant_credit());
        assert(batch.items =~= seq![31u64, 32u64]);
        assert(batch.count == 2 && batch.end == 2);
        assert(next.unwrap().0.published() == 2);
        assert(idle[0] == original[0] && idle[0].published() == 0);
        assert(producer.live_producers()[0].spsc_ticket() == 1);
        idle.tracked_insert(1, next.tracked_unwrap().0);
        assert(consumer.reserved(idle));
    }
}

#[verus_verify(spinoff_prover)]
fn a_single_consumer_clears_only_the_selected_visible_prefix() {
    proof_decl! {
        Single::requires_exclusive_ownership();
        let tracked histories;
    }
    let (_queue, mut producer, mut consumer) = {
        proof_with! { Ghost(false) => (Tracked(histories), _, _) }
        PartitionedSpscQueue::<u64>::with_partitions_and_handles(2, 2)
    };
    proof_decl! {
        let tracked (mut produce, mut consume) = histories;
        let ghost original = consumer.live_consumers();
        let ghost checkout = consumer.checkout_view();
        original[1].spsc_attached_later(consumer.acquired_views()[1]@, checkout);
        let tracked first;
        let tracked second;
    }
    let other = {
        proof_with! { Tracked(&mut produce) => (_, _) }
        producer.offer_to(0, 9)
    };
    let left = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(first)) }
        producer.offer_to(1, 51)
    };
    proof_decl! { let ghost published = producer.checkout_view(); }
    let right = {
        proof_with! { Tracked(&mut produce) => (_, Tracked(second)) }
        producer.offer_to(1, 52)
    };
    proof_decl! {
        assert(other.is_ok() && left.is_ok() && right.is_ok());
        producer.producer_view();
        producer.expose_views();
        let ghost seen = producer.checkout_view();
        let tracked e0 = first.tracked_unwrap();
        let tracked e1 = second.tracked_unwrap();
        ThreadView::contains_trans(seen, published, e0.published_view());
        let tracked unused;
    }
    let missing = {
        proof_with! {
            Tracked(producer.borrow_checkout_view()), Tracked(None), Tracked(&mut consume)
                => (_, Tracked(unused))
        }
        consumer.clear_partition(9)
    };
    proof_decl! {
        assert(!missing && unused.is_none());
        assert(consumer.live_consumers() == original && consumer.checkout_view() == checkout);
        let tracked receipt;
    }
    let cleared = {
        proof_with! {
            Tracked(producer.borrow_checkout_view()), Tracked(None), Tracked(&mut consume)
                => (_, Tracked(receipt))
        }
        consumer.clear_partition(1)
    };
    let writer = &producer.producers[1];
    proof! {
        assert(cleared && receipt.is_some());
        let tracked batch = receipt.tracked_unwrap();
        original[1].spsc_attached_later(checkout, batch.before);
        let tracked stop = batch.empty.tracked_borrow();
        ThreadView::contains_trans(stop.observed_from(), batch.before, seen);
        if batch.count == 0 {
            stop.excludes_visible(&e0, seen);
            assert(false);
        }
        if batch.count == 1 {
            stop.excludes_visible(&e1, seen);
            assert(false);
        }
        let tracked last = batch.single.tracked_borrow(batch.count - 1);
        last.before_writer(writer, create_open_invariant_credit(), seen);
        assert(batch.count == 2 && stop.ticket() == 2);
        let tracked d0 = batch.single.tracked_borrow(0);
        let tracked d1 = batch.single.tracked_borrow(1);
        d0.agrees_with(&e0);
        d1.agrees_with(&e1);
        assert(d0.ticket() == 0 && d0.item() == 51u64);
        assert(d1.ticket() == 1 && d1.item() == 52u64);
        assert(consumer.checkout_view().contains(e0.published_view()));
        assert(consumer.checkout_view().contains(e1.published_view()));
        assert(consumer.live_consumers()[1].spsc_ticket() == 2);
        assert(consumer.live_consumers()[0] == original[0] && original[0].spsc_ticket() == 0);
        assert(producer.live_producers()[0].spsc_ticket() == 1);
    }
}
