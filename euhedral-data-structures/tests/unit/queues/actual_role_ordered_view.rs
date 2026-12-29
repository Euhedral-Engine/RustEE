// verus: proven
use super::{Producer, Single};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{PAtomicWeakBool, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

verus! {
broadcast use group_view_history;
}

#[verus_verify]
#[verus_spec(
    with Tracked(sender): Tracked<ViewSeen>
    requires producer.can_use(sender@),
)]
fn the_receiver_can_use_the_moved_actual_handle(producer: Producer<u64, Single>) {
    let (signal, point, initial, stamp) = PAtomicWeakBool::new(false);
    proof_decl! {
        let tracked mut point = point.get();
        let ghost before = point.hist();
        let tracked mut sending = sender.join(initial.get());
        producer.can_use_at(sender@);
        let ghost sending_before = sending@;
        ThreadView::join_contains(sender@, initial@@);
    }
    let receipt = verus_exec_expr! {
        signal.store(true, Ordering::Release, Tracked(&mut sending), Tracked(&mut point))
    };
    proof_decl! { let tracked mut receiving = ViewSeen::new(); }
    let (arrived, read) = verus_exec_expr! {
        signal.load(Ordering::Acquire, Tracked(&mut receiving), Tracked(&point))
    };
    if arrived {
        proof! {
            assert(point.hist().get_value(read@.timestamp) == Some(true));
            if read@.timestamp != receipt@.timestamp {
                assert(before.contains_timestamp(read@.timestamp));
                assert(read@.timestamp == stamp@);
            }
            assert(read@.timestamp == receipt@.timestamp);
            assert(read@.message_view == receipt@.message_view);
            ThreadView::contains_trans(receipt@.message_view, sending_before, sender@);
            ThreadView::contains_trans(receiving@, receipt@.message_view, sender@);
            let right = producer.carried().unwrap();
            ThreadView::contains_trans(receiving@, sender@, right.required_view());
            producer.can_use_at(receiving@);
            assert(producer.can_use(receiving@));
        }
    }
}
