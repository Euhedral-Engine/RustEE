// verus: proven
//! Bounded slot reservation, publication, claim, retirement, and reuse.

use super::{BoundedKey, Claim, RearReservation, ReservedTicket, Window};
use crate::queues::chunk::SlotStorage;
use crate::queues::core::Core;
use crate::queues::role_access::{RoleFlag, RoleRight};
use crate::queues::sp_access::verus::HeadFloor;
use crate::queues::verus::bounded_fifo::{append, remove_front};
use crate::queues::verus::bounded_reuse_view::{
    SlotRetirement, acquire_covers_clear, clear_before_head_commit, covers_head_message,
};
use crate::queues::verus::front_history::{front_history, record_retirement};
use crate::queues::verus::sp_credit::sees_latest;
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, store_insert_history,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

impl<R> Window<R> {
    /// Cached credit from a published head excludes the previous generation of the rear slot.
    pub(in crate::queues) proof fn reserve<T, S: SlotStorage<T>>(
        tracked &mut self, core: &Core<T, S>, key: BoundedKey, floor: HeadFloor, tracked role: RoleRight,
    ) -> (tracked reservation: RearReservation)
        requires
            old(self).valid(key), old(self).reservation().is_none(), key.matches_core(core),
            role.matches(&core.role_fields().producer_flag()),
            floor.matches(old(self).head),
            old(self).tickets.positions().epoch == floor.position + 2 * key.capacity,
            2 * old(self).end() < old(self).tickets.positions().epoch,
        ensures
            final(self).valid(key), final(self).reservation() == Some(old(self).end()),
            reservation.matches(key, old(self).end()), reservation.role() == role,
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first(), final(self).end() == old(self).end(),
            final(self).rights == old(self).rights, final(self).retired == old(self).retired,
            final(self).claim == old(self).claim, final(self).parked_claim == old(self).parked_claim,
            final(self).taken == old(self).taken,
            final(self).republished == old(self).republished, final(self).cleared == old(self).cleared,
            final(self).released == old(self).released,
            final(self).end() - key.cells.len() < floor.position / 2,
    {
        assert(self.head.positions()[floor.stamp] % 2 == 0);
        let ticket = self.end();
        self.reserved = Some(ReservedTicket { ticket });
        RearReservation { key, ticket, role }
    }

    /// Cached credit from a published head excludes the previous generation of the rear slot.
    pub(in crate::queues) proof fn reserve_spsc(
        tracked &mut self, producer_flag: RoleFlag, key: BoundedKey, floor: HeadFloor, tracked role: RoleRight,
    ) -> (tracked reservation: RearReservation)
        requires
            old(self).valid(key), old(self).reservation().is_none(),
            role.matches(&producer_flag),
            floor.matches(old(self).head),
            old(self).tickets.positions().epoch == floor.position + 2 * key.capacity,
            2 * old(self).end() < old(self).tickets.positions().epoch,
        ensures
            final(self).valid(key), final(self).reservation() == Some(old(self).end()),
            reservation.matches(key, old(self).end()), reservation.role() == role,
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first(), final(self).end() == old(self).end(),
            final(self).rights == old(self).rights, final(self).retired == old(self).retired,
            final(self).claim == old(self).claim, final(self).parked_claim == old(self).parked_claim,
            final(self).taken == old(self).taken,
            final(self).republished == old(self).republished, final(self).cleared == old(self).cleared,
            final(self).released == old(self).released,
            final(self).end() - key.cells.len() < floor.position / 2,
    {
        assert(self.head.positions()[floor.stamp] % 2 == 0);
        let ticket = self.end();
        self.reserved = Some(ReservedTicket { ticket });
        RearReservation { key, ticket, role }
    }

    /// A previously used slot is writable with the view from the actual acquired head.
    pub(in crate::queues) proof fn reuse_at_floor<V>(
        tracked &self, key: BoundedKey, tracked point: &AtomicPointsTo<V>,
        floor: HeadFloor, producer: ThreadView, vacancy: V, tracked reservation: &RearReservation,
    )
        requires
            self.valid(key), self.reservation() == Some(self.end()), reservation.matches(key, self.end()),
            covers_head_message(self.head, floor), producer.contains(floor.seen),
            self.tickets.positions().epoch == floor.position + 2 * key.capacity,
            2 * self.end() < self.tickets.positions().epoch,
            self.retired.contains_key(self.end() % key.cells.len() as int),
            self.retired[self.end() % key.cells.len() as int]@.ticket == self.end() - key.cells.len(),
            point.loc() == key.cells[self.end() % key.cells.len() as int],
            sees_latest(*point, self.retired[self.end() % key.cells.len() as int]@.seen,
                self.retired[self.end() % key.cells.len() as int]@.clear),
            front_history(*point, self.retired[self.end() % key.cells.len() as int]@.clear, vacancy, None),
        ensures sees_latest(*point, producer, self.retired[self.end() % key.cells.len() as int]@.clear),
    {
        let index = self.end() % key.cells.len() as int;
        acquire_covers_clear(self.head, floor, *point, self.retired[index]@, producer);
    }

    pub(in crate::queues) proof fn release_slot<V>(
        tracked &mut self, key: BoundedKey, tracked right: R, tracked point: &AtomicPointsTo<V>,
        prior: AtomicPointsTo<V>, published: V, receipt: StoreData, tracked reservation: RearReservation,
    ) -> (tracked role: RoleRight)
        requires
            old(self).valid(key), old(self).reservation() == Some(old(self).end()),
            reservation.matches(key, old(self).end()),
            point.loc() == key.cells[old(self).end() % key.cells.len() as int],
            receipt.order == Ordering::Release, point.hist().is_max_timestamp(receipt.timestamp),
            store_insert_history(prior, *point, published, receipt.timestamp, receipt.message_view),
        ensures
            final(self).valid(key), final(self).reservation().is_none(), final(self).released == old(self).released + 1,
            role == reservation.role(), final(self).retired == old(self).retired,
            final(self).cleared == old(self).cleared, final(self).claim == old(self).claim,
            final(self).parked_claim == old(self).parked_claim,
            final(self).taken == old(self).taken, final(self).republished == old(self).republished,
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first(), final(self).end() == old(self).end() + 1,
            final(self).rights == old(self).rights.insert(old(self).end(), (right, Ghost(receipt.timestamp))),
    {
        let first = self.first();
        let end = self.end();
        append(&mut self.rights, first, end, key.capacity, (right, Ghost(receipt.timestamp)));
        self.reserved = None;
        self.released = self.released + 1;
        reservation.role
    }

    pub(in crate::queues) proof fn claim_front<V>(
        tracked &mut self, key: BoundedKey, ticket: int, tracked point: &AtomicPointsTo<V>,
        observed: V, start: ThreadView, after: ThreadView, read: LoadData,
    ) -> (tracked right: R)
        requires old(self).valid(key), old(self).claim.is_none(), old(self).taken.is_none(),
            ticket == old(self).first() < old(self).end(),
            point.loc() == key.cells[ticket % key.cells.len() as int],
            read.order == Ordering::Acquire, read.timestamp == old(self).rights[ticket].1@,
            load_acquire(*point, start, after, observed, read.timestamp, read.message_view),
        ensures
            final(self).valid(key),
            final(self).claim == Some(Claim { loc: point.loc(), stamp: read.timestamp }),
            !final(self).parked_claim,
            final(self).taken.is_none(),
            final(self).republished.is_none(),
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == ticket + 1, final(self).end() == old(self).end(),
            final(self).rights == old(self).rights.remove(ticket), right == old(self).rights[ticket].0,
            final(self).retired == old(self).retired,
            final(self).reservation() == old(self).reservation(),
            final(self).released == old(self).released,
            final(self).cleared == old(self).cleared,
    {
        let end = self.end();
        let tracked (right, _) = remove_front(&mut self.rights, ticket, end);
        self.claim = Some(Claim { loc: point.loc(), stamp: read.timestamp });
        self.republished = None;
        right
    }

    pub(in crate::queues) proof fn give_back_front(
        tracked &mut self, key: BoundedKey, tracked right: R, stamp: nat, repub: bool,
    )
        requires
            old(self).valid(key),
            old(self).claim matches Some(c) && c.stamp == stamp,
            !old(self).parked_claim,
        ensures
            final(self).valid(key),
            final(self).claim.is_none(),
            !final(self).parked_claim,
            final(self).taken.is_none(),
            final(self).republished == if repub { Some(old(self).first() - 1) } else { None },
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first() - 1, final(self).end() == old(self).end(),
            final(self).rights == old(self).rights.insert(old(self).first() - 1, (right, Ghost(stamp))),
            final(self).retired == old(self).retired,
            final(self).reservation() == old(self).reservation(),
            final(self).released == old(self).released,
            final(self).cleared == old(self).cleared,
    {
        let ticket = self.head_ticket() + self.cleared;
        self.rights.tracked_insert(ticket, (right, Ghost(stamp)));
        self.claim = None;
        self.republished = if repub { Some(ticket) } else { None };
    }

    pub(in crate::queues) proof fn take_claimed<V>(
        tracked &mut self, key: BoundedKey, tracked point: &AtomicPointsTo<V>,
        prior: AtomicPointsTo<V>, vacancy: V, clear: StoreData, seen: ThreadView,
    )
        requires
            old(self).valid(key), old(self).claim.is_some(), !old(self).parked_claim,
            old(self).claim.unwrap().loc == point.loc(),
            prior.hist().is_max_timestamp(old(self).claim.unwrap().stamp),
            sees_latest(*point, seen, clear.timestamp),
            clear.order == Ordering::Relaxed,
            store_insert_history(prior, *point, vacancy, clear.timestamp, clear.message_view),
        ensures
            final(self).valid(key),
            final(self).claim.is_none(),
            !final(self).parked_claim,
            final(self).taken == Some(SlotRetirement {
                loc: point.loc(), ticket: old(self).head_ticket() + old(self).cleared,
                clear: clear.timestamp, seen,
            }),
            final(self).republished.is_none(),
            final(self).cleared == old(self).cleared,
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first(), final(self).end() == old(self).end(),
            final(self).rights == old(self).rights, final(self).retired == old(self).retired,
            final(self).reservation() == old(self).reservation(), final(self).released == old(self).released,
            front_history(*point, clear.timestamp, vacancy, None),
    {
        let ticket = self.head_ticket() + self.cleared;
        let retirement = SlotRetirement {
            loc: point.loc(), ticket, clear: clear.timestamp, seen,
        };
        record_retirement(prior, *point, self.claim.unwrap().stamp, vacancy, clear);
        self.claim = None;
        self.taken = Some(retirement);
        self.republished = None;
    }

    pub(in crate::queues) proof fn retire_taken(
        tracked &mut self, key: BoundedKey,
    )
        requires
            old(self).valid(key), old(self).taken.is_some(),
        ensures
            final(self).valid(key),
            final(self).claim.is_none(),
            !final(self).parked_claim,
            final(self).taken.is_none(),
            final(self).republished.is_none(),
            final(self).cleared == old(self).cleared + 1,
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first(), final(self).end() == old(self).end(),
            final(self).rights == old(self).rights,
            final(self).reservation() == old(self).reservation(), final(self).released == old(self).released,
            final(self).retired == old(self).retired.insert(
                (old(self).head_ticket() + old(self).cleared) % key.cells.len() as int,
                Ghost(old(self).taken.unwrap()),
            ),
    {
        let ticket = self.head_ticket() + self.cleared;
        let index = ticket % key.cells.len() as int;
        let retirement = self.taken.unwrap();
        assert(self.head.positions().contains_key(self.head.tip()));
        clear_before_head_commit(self.head, retirement);
        self.retired.tracked_insert(index, Ghost(retirement));
        self.taken = None;
        self.cleared = self.cleared + 1;
        assert forall |i: int| #[trigger] self.retired.contains_key(i)
            implies self.valid_retirement(key, i) by {
            if i != index {
                assert(old(self).retired.contains_key(i));
                assert(old(self).valid_retirement(key, i));
            } else {
                assert(0 <= ticket % (key.cells.len() as int) < key.cells.len());
            }
        };
    }

    pub(in crate::queues) proof fn republish_taken<V>(
        tracked &mut self, key: BoundedKey, tracked right: R, tracked point: &AtomicPointsTo<V>,
        prior: AtomicPointsTo<V>, published: V, receipt: StoreData,
    )
        requires
            old(self).valid(key), old(self).taken.is_some(),
            point.loc() == old(self).taken.unwrap().loc,
            receipt.order == Ordering::Release, point.hist().is_max_timestamp(receipt.timestamp),
            store_insert_history(prior, *point, published, receipt.timestamp, receipt.message_view),
        ensures
            final(self).valid(key),
            final(self).claim.is_none(),
            !final(self).parked_claim,
            final(self).taken.is_none(),
            final(self).republished == Some(old(self).first() - 1),
            final(self).cleared == old(self).cleared,
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first() - 1, final(self).end() == old(self).end(),
            final(self).rights == old(self).rights.insert(old(self).first() - 1, (right, Ghost(receipt.timestamp))),
            final(self).retired == old(self).retired,
            final(self).reservation() == old(self).reservation(), final(self).released == old(self).released,
    {
        let ticket = self.head_ticket() + self.cleared;
        self.rights.tracked_insert(ticket, (right, Ghost(receipt.timestamp)));
        self.taken = None;
        self.republished = Some(ticket);
    }

    pub(in crate::queues) proof fn clear_front<V>(
        tracked &mut self, key: BoundedKey, tracked point: &AtomicPointsTo<V>,
        prior: AtomicPointsTo<V>, vacancy: V, clear: StoreData, seen: ThreadView,
    )
        requires
            old(self).valid(key), old(self).claim.is_some(), !old(self).parked_claim,
            old(self).claim.unwrap().loc == point.loc(),
            prior.hist().is_max_timestamp(old(self).claim.unwrap().stamp),
            sees_latest(*point, seen, clear.timestamp),
            clear.order == Ordering::Relaxed,
            store_insert_history(prior, *point, vacancy, clear.timestamp, clear.message_view),
        ensures final(self).valid(key), final(self).claim.is_none(), !final(self).parked_claim, final(self).taken.is_none(),
            final(self).republished == old(self).republished, final(self).cleared == old(self).cleared + 1,
            final(self).head == old(self).head, final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first(), final(self).end() == old(self).end(),
            final(self).rights == old(self).rights,
            final(self).reservation() == old(self).reservation(), final(self).released == old(self).released,
            final(self).retired == old(self).retired.insert(
                (old(self).head_ticket() + old(self).cleared) % key.cells.len() as int,
                Ghost(SlotRetirement {
                    loc: point.loc(), ticket: old(self).head_ticket() + old(self).cleared,
                    clear: clear.timestamp, seen,
                }),
            ),
            front_history(*point, clear.timestamp, vacancy, None),
    {
        let ticket = self.head_ticket() + self.cleared;
        let index = ticket % key.cells.len() as int;
        let retirement = SlotRetirement {
            loc: point.loc(), ticket, clear: clear.timestamp, seen,
        };
        record_retirement(prior, *point, self.claim.unwrap().stamp, vacancy, clear);
        assert(self.head.positions().contains_key(self.head.tip()));
        clear_before_head_commit(self.head, retirement);
        self.retired.tracked_insert(index, Ghost(retirement));
        self.claim = None;
        self.cleared = self.cleared + 1;
        assert forall |i: int| #[trigger] self.retired.contains_key(i)
            implies self.valid_retirement(key, i) by {
            if i != index {
                assert(old(self).retired.contains_key(i));
                assert(old(self).valid_retirement(key, i));
            } else {
                assert(0 <= ticket % (key.cells.len() as int) < key.cells.len());
            }
        };
    }

    pub(in crate::queues) proof fn park_claimed_front(tracked &mut self, key: BoundedKey)
        requires
            old(self).valid(key),
            old(self).claim.is_some(),
            !old(self).parked_claim,
            old(self).cleared == 0,
        ensures
            final(self).valid(key),
            final(self).parked_claim,
            final(self).claim == old(self).claim,
            final(self).taken == old(self).taken,
            final(self).republished == old(self).republished,
            final(self).head == old(self).head,
            final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first(),
            final(self).end() == old(self).end(),
            final(self).rights == old(self).rights,
            final(self).retired == old(self).retired,
            final(self).reservation() == old(self).reservation(),
            final(self).released == old(self).released,
            final(self).cleared == old(self).cleared,
    {
        self.parked_claim = true;
    }

    pub(in crate::queues) proof fn unpark_claimed_front(tracked &mut self, key: BoundedKey)
        requires
            old(self).valid(key),
            old(self).parked_claim,
        ensures
            final(self).valid(key),
            !final(self).parked_claim,
            final(self).claim == old(self).claim,
            final(self).taken == old(self).taken,
            final(self).republished == old(self).republished,
            final(self).head == old(self).head,
            final(self).tickets == old(self).tickets,
            final(self).first() == old(self).first(),
            final(self).end() == old(self).end(),
            final(self).rights == old(self).rights,
            final(self).retired == old(self).retired,
            final(self).reservation() == old(self).reservation(),
            final(self).released == old(self).released,
            final(self).cleared == old(self).cleared,
    {
        self.parked_claim = false;
    }

}

} // verus!
