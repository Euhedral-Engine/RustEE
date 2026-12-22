// verus: proven
//! Preservation of an outstanding renewal across further epoch writes.

use super::MpEpochHistory;
use crate::queues::sp_access::verus::{ResizeClaim, TicketEvidence};
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};
use crate::queues::verus::ticket_period::same_position_before_recurrence;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, store_insert_history,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

impl MpEpochHistory {
    /// Once a later grant bounds the delayed renewal, a further install preserves that bound.
    pub(in crate::queues) proof fn preserve_renewal_after_install(
        &self, prior: Self, before: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>,
        claim: &ResizeClaim, receipt: TicketEvidence, seen: ThreadView, grant: int,
    )
        requires
            prior.valid(before), self.valid(after),
            receipt.recorded(before, seen),
            prior.renewal_fits(before, seen, receipt.observation().ticket, grant),
            grant <= prior.positions()[prior.tip()],
            claim.installed().is_some(), claim.sample().epoch == before.loc(),
            {
                let write = claim.installed().unwrap().0;
                let position = claim.sample().logical_tail + claim.sample().window;
                &&& prior.tip() < write.timestamp
                &&& prior.positions()[prior.tip()] <= position
                &&& self.installed() == write.timestamp && self.tip() == write.timestamp
                &&& after.hist().contains_timestamp(write.timestamp)
                &&& store_insert_history(before, after, after.hist().value(write.timestamp),
                    write.timestamp, write.message_view)
                &&& self.positions() == prior.positions().insert(write.timestamp, position)
            },
        ensures
            receipt.recorded(after, seen),
            self.renewal_fits(after, seen, receipt.observation().ticket, grant),
            grant <= self.positions()[self.tip()],
    {
        let write = claim.installed().unwrap().0.timestamp;
        let sampled = receipt.observation();
        let floor = before.get_timestamp(seen).unwrap();
        before.get_timestamp_loc(after, seen);
        assert(before.hist().contains_timestamp(sampled.stamp));
        assert(receipt.recorded(after, seen));
        assert forall |read: nat, later: nat|
            #![trigger after.hist().get_value(read), self.positions()[later]]
            after.hist().get_value(read) == Some(sampled.ticket)
            && floor <= read && !after.hist().contains_timestamp(read + 1)
            && read < later && self.positions().contains_key(later)
            implies grant <= self.positions()[later] by {
            assert(after.hist().contains_timestamp(later));
            assert(read < later <= write);
            if later != write {
                assert(before.hist().get_value(read) == Some(sampled.ticket));
                assert(!before.hist().contains_timestamp(read + 1));
                assert(prior.positions().contains_key(later));
                assert(grant <= prior.positions()[later]);
            }
        };
    }

    /// A competing renewal either fills a candidate gap or inherits its existing bound.
    pub(in crate::queues) proof fn preserve_renewal_after_competing_cas(
        &self, prior: Self, before: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>,
        receipt: TicketEvidence, seen: ThreadView, step: UpdateData, position: int, grant: int,
    )
        requires
            prior.valid(before), self.valid(after),
            receipt.recorded(before, seen),
            prior.renewal_fits(before, seen, receipt.observation().ticket, grant),
            grant <= prior.positions()[prior.tip()],
            self.before_recurrence(receipt.observation().stamp),
            prior.positions().contains_key(step.load_timestamp),
            prior.positions()[step.load_timestamp] < position,
            after.hist().contains_timestamp(step.load_timestamp + 1),
            store_insert_history(before, after, after.hist().value(step.load_timestamp + 1),
                step.load_timestamp + 1, step.store_message_view),
            self.positions() == prior.positions().insert(step.load_timestamp + 1, position),
        ensures
            receipt.recorded(after, seen),
            self.renewal_fits(after, seen, receipt.observation().ticket, grant),
            grant <= self.positions()[self.tip()],
    {
        let read_by_competitor = step.load_timestamp;
        let write = read_by_competitor + 1;
        let sampled = receipt.observation();
        let floor = before.get_timestamp(seen).unwrap();
        before.get_timestamp_loc(after, seen);
        assert(before.hist().contains_timestamp(sampled.stamp));
        assert(receipt.recorded(after, seen));
        assert(after.hist().contains_timestamp(prior.tip()));
        assert(prior.tip() <= self.tip());
        if prior.tip() < self.tip() {
            assert(self.positions()[prior.tip()] <= self.positions()[self.tip()]);
        }

        // The write is fresh. If a delayed producer can read it, it is strictly
        // later than its real observation, even when it coincides with the view floor.
        assert(sampled.stamp <= write ==> after.hist().get_value(write) != Some(sampled.ticket)) by {
            if sampled.stamp <= write && after.hist().get_value(write) == Some(sampled.ticket) {
                assert(sampled.stamp != write);
                assert(sampled.stamp <= read_by_competitor);
                if sampled.stamp < read_by_competitor {
                    assert(prior.positions()[sampled.stamp] <= prior.positions()[read_by_competitor]);
                }
                assert(prior.positions()[sampled.stamp] < position);
                assert(write <= self.tip());
                if write < self.tip() {
                    assert(position <= self.positions()[self.tip()]);
                }
                assert(0 <= position - prior.positions()[sampled.stamp] < TICKET_PERIOD);
                assert(represents(sampled.ticket, prior.positions()[sampled.stamp]));
                assert(represents(sampled.ticket, position));
                same_position_before_recurrence(sampled.ticket, prior.positions()[sampled.stamp], position);
            }
        };

        assert forall |read: nat, later: nat|
            #![trigger after.hist().get_value(read), self.positions()[later]]
            after.hist().get_value(read) == Some(sampled.ticket)
            && floor <= read && !after.hist().contains_timestamp(read + 1)
            && read < later && self.positions().contains_key(later)
            implies grant <= self.positions()[later] by {
            assert(read != write);
            assert(before.hist().get_value(read) == Some(sampled.ticket));
            assert(!before.hist().contains_timestamp(read + 1));
            if later == write {
                // If read == read_by_competitor, the new write closed this gap.
                assert(read < read_by_competitor);
                assert(grant <= prior.positions()[read_by_competitor]);
            } else {
                assert(prior.positions().contains_key(later));
                assert(grant <= prior.positions()[later]);
            }
        };
    }
}

} // verus!
