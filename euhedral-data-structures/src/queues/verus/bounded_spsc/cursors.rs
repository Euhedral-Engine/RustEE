// verus: proven
//! Bounded advertised cursor commits and cached-credit renewal.

use super::{BoundedKey, Window};
use crate::queues::sp_access::verus::{
    CreditRenewal, HeadRight, ProducerPositions, ProducerTickets,
};
use crate::queues::verus::bounded_reuse_view::{
    after_head_acquire, carry_after_head_release, covers_head_message,
};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    StoreData, group_view_history, load_acquire, store_insert_history, store_relaxed,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

impl<R> Window<R> {
    /// Keep the exact published-head message alongside a real cached credit renewal.
    pub(in crate::queues) proof fn commit_credit(
        tracked &self, key: BoundedKey, prior: ProducerTickets, before: ThreadView,
        renewal: CreditRenewal, wire: i64, seen: ThreadView,
    )
        requires
            (Window { tickets: prior, ..*self }).valid(key),
            self.tickets.valid(), self.tickets.owns_tail(), self.released == 0, self.reservation().is_none(),
            renewal.floor.matches(self.head),
            renewal.read.order == Ordering::Acquire,
            renewal.read.timestamp == renewal.floor.stamp,
            load_acquire(self.head.word(), before, renewal.floor.seen, renewal.sampled,
                renewal.read.timestamp, renewal.read.message_view),
            renewal.epoch_write.is_some(),
            renewal.epoch_write.unwrap().order == Ordering::Relaxed,
            self.tickets.tail_word() == prior.tail_word(),
            self.tickets.positions() == (ProducerPositions {
                epoch: renewal.floor.position + 2 * key.capacity,
                epoch_stamp: renewal.epoch_write.unwrap().timestamp,
                ..prior.positions()
            }),
            store_relaxed(prior.epoch_word(), self.tickets.epoch_word(), renewal.floor.seen,
                seen, wire, renewal.epoch_write.unwrap().timestamp, renewal.epoch_write.unwrap().message_view),
        ensures self.valid(key), covers_head_message(self.head, renewal.floor),
    {
        let ghost snapshot = Window { tickets: prior, ..*self };
        assert(snapshot.valid(key));
        let floor = renewal.floor;
        after_head_acquire(self.head, floor, before, renewal.sampled, renewal.read);
        assert(self.head.word().hist().contains_timestamp(floor.stamp));
        assert(floor.stamp <= self.head.tip());
        assert(floor.position <= self.head.positions()[self.head.tip()]);
        assert(self.head.positions()[self.head.tip()] % 2 == 0);
        assert(self.tickets.epoch_word().loc() == prior.epoch_word().loc());
        assert(self.end() == snapshot.end());
        assert(self.first() == snapshot.first());
        assert forall |i: int| #[trigger] self.retired.contains_key(i)
            implies self.valid_retirement(key, i) by {
            assert(snapshot.retired.contains_key(i));
            assert(snapshot.valid_retirement(key, i));
        };
    }

    /// Close the head phase after the real Release updates HeadRight.
    pub(in crate::queues) proof fn commit_head(
        tracked &mut self, key: BoundedKey, prior: HeadRight, receipt: StoreData, wire: i64, count: nat,
    )
        requires
            (Window { head: prior, ..*old(self) }).valid(key), count <= old(self).cleared,
            old(self).head.valid(),
            old(self).head.positions()[old(self).head.tip()] == prior.positions()[prior.tip()] + 2 * count,
            old(self).head.tip() == receipt.timestamp, receipt.order == Ordering::Release,
            old(self).head.positions() == prior.positions().insert(receipt.timestamp,
                old(self).head.positions()[old(self).head.tip()]),
            forall |i: int| #[trigger] old(self).retired.contains_key(i)
                && 2 * old(self).retired[i]@.ticket < old(self).head.positions()[old(self).head.tip()]
                ==> receipt.message_view.contains(old(self).retired[i]@.seen),
            store_insert_history(prior.word(), old(self).head.word(), wire, receipt.timestamp, receipt.message_view),
        ensures final(self).valid(key), final(self).cleared == old(self).cleared - count,
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == (Window { head: prior, ..*old(self) }).first(),
            final(self).end() == old(self).end(),
            final(self).reservation() == old(self).reservation(),
            final(self).claim == old(self).claim,
            final(self).parked_claim == old(self).parked_claim,
            final(self).taken == old(self).taken,
            final(self).republished == old(self).republished,
            final(self).rights == old(self).rights, final(self).retired == old(self).retired,
            final(self).released == old(self).released,
    {
        let ghost snapshot = Window { head: prior, ..*self };
        assert(snapshot.valid(key));
        self.cleared = (self.cleared - count) as nat;
        assert forall |i: int| #[trigger] self.retired.contains_key(i)
            implies self.valid_retirement(key, i) by {
            assert(snapshot.retired.contains_key(i));
            assert(snapshot.valid_retirement(key, i));
            carry_after_head_release(prior, self.head, wire, self.head.positions()[self.head.tip()],
                receipt, self.retired[i]@);
        };
    }

    /// Close the tail phase after the real Release updates ProducerTickets.
    pub(in crate::queues) proof fn commit_tail(
        tracked &mut self, key: BoundedKey, prior: ProducerTickets, receipt: StoreData, wire: i64, count: nat,
    )
        requires
            (Window { tickets: prior, ..*old(self) }).valid(key), 0 < count <= old(self).released,
            old(self).tickets.valid(), old(self).tickets.owns_tail(),
            old(self).tickets.positions().tail == prior.positions().tail + 2 * count,
            old(self).tickets.positions().tail_stamp == receipt.timestamp,
            old(self).tickets.positions().bounded == prior.positions().bounded,
            old(self).tickets.positions().head == prior.positions().head,
            old(self).tickets.positions().window == prior.positions().window,
            old(self).tickets.positions().epoch == prior.positions().epoch,
            old(self).tickets.epoch_word() == prior.epoch_word(),
            receipt.order == Ordering::Release,
            store_insert_history(prior.tail_word(), old(self).tickets.tail_word(),
                wire, receipt.timestamp, receipt.message_view),
        ensures final(self).valid(key), final(self).released == old(self).released - count,
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first(),
            final(self).end() == (Window { tickets: prior, ..*old(self) }).end(),
            final(self).reservation() == old(self).reservation(),
            final(self).claim == old(self).claim,
            final(self).parked_claim == old(self).parked_claim,
            final(self).taken == old(self).taken,
            final(self).republished == old(self).republished,
            final(self).rights == old(self).rights, final(self).retired == old(self).retired,
            final(self).cleared == old(self).cleared,
    {
        let ghost snapshot = Window { tickets: prior, ..*self };
        assert(snapshot.valid(key));
        self.released = (self.released - count) as nat;
        assert forall |i: int| #[trigger] self.retired.contains_key(i)
            implies self.valid_retirement(key, i) by {
            assert(snapshot.retired.contains_key(i));
            assert(snapshot.valid_retirement(key, i));
        };
    }
}

} // verus!
