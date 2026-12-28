// verus: proven
//! Hold the actual partition writer stationary so its ticket bounds the discarded interval.

use crate::queues::{Multi, PartitionedSpmcQueue, Single};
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
