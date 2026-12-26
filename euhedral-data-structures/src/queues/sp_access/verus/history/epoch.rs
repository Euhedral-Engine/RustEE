// verus: proven
//! Logical epoch history, installs, and renewal in timestamp gaps.

mod preserve;

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, UpdateData, group_view_history, store_insert_history,
    store_timestamp_in_view,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::super::multi_producer::ResizeClaim;
use super::TicketEvidence;
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};
use crate::queues::verus::ticket_period::same_position_before_recurrence;

verus! {

broadcast use group_view_history;

/// Epoch writes can share a logical position. CAS writes are consecutive after the last install.
pub(in crate::queues) tracked struct MpEpochHistory {
    ghost word: CellId,
    ghost positions: Map<nat, int>,
    ghost tip: nat,
    ghost installed: nat,
}

impl MpEpochHistory {
    /// Unpack the logical positions recorded beside the unique epoch word.
    pub(in crate::queues::sp_access) proof fn with_epoch(
        tracked record: Ghost<Self>, tracked epoch: &AtomicPointsTo<i64>,
    ) -> (tracked out: Self)
        requires record@.valid(*epoch),
        ensures out == record@,
    {
        Self {
            word: record@.word, positions: record@.positions,
            tip: record@.tip, installed: record@.installed,
        }
    }

    pub(in crate::queues) closed spec fn word(self) -> CellId { self.word }

    pub(in crate::queues) closed spec fn positions(self) -> Map<nat, int> { self.positions }

    pub(in crate::queues) closed spec fn tip(self) -> nat { self.tip }

    pub(in crate::queues) closed spec fn installed(self) -> nat { self.installed }

    pub(in crate::queues) closed spec fn valid(self, point: AtomicPointsTo<i64>) -> bool {
        &&& self.word() == point.loc()
        &&& self.positions().dom() == point.hist().dom()
        &&& point.hist().is_max_timestamp(self.tip())
        &&& self.positions().contains_key(self.installed())
        &&& forall |stamp: nat| #[trigger] self.positions().contains_key(stamp)
            ==> represents(point.hist().value(stamp), self.positions()[stamp])
        &&& forall |older: nat, newer: nat|
            #![trigger self.positions()[older], self.positions()[newer]]
            older < newer && self.positions().contains_key(older) && self.positions().contains_key(newer)
                ==> self.positions()[older] <= self.positions()[newer]
        &&& forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
            <==> self.positions().contains_key(stamp)
        &&& forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
            || !(self.installed() <= stamp <= self.tip())
    }

    pub(in crate::queues) open spec fn before_recurrence(self, stamp: nat) -> bool {
        &&& self.positions().contains_key(stamp)
        &&& self.positions()[self.tip()] - self.positions()[stamp] < TICKET_PERIOD
    }

    /// The positions cover exactly the written stamps and never fall as the stamp grows.
    pub(in crate::queues) proof fn positions_cover(self, point: AtomicPointsTo<i64>)
        requires self.valid(point),
        ensures
            forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
                <==> self.positions().contains_key(stamp),
            point.hist().is_max_timestamp(self.tip()),
            self.positions().contains_key(self.tip()),
            self.positions().contains_key(self.installed()),
            forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
                || !(self.installed() <= stamp <= self.tip()),
            forall |stamp: nat| #[trigger] self.positions().contains_key(stamp)
                ==> represents(point.hist().value(stamp), self.positions()[stamp]),
            forall |older: nat, newer: nat| older < newer && self.positions().contains_key(older)
                && self.positions().contains_key(newer)
                ==> #[trigger] self.positions()[older] <= #[trigger] self.positions()[newer],
    {
        assert(point.hist().contains_timestamp(self.tip()));
    }

    /// An observed epoch write carries the logical position the history records for its stamp.
    pub(in crate::queues) proof fn represents_observed(
        self, point: AtomicPointsTo<i64>, receipt: TicketEvidence, seen: ThreadView,
    )
        requires self.valid(point), receipt.recorded(point, seen),
        ensures
            self.positions().contains_key(receipt.observation().stamp),
            represents(receipt.observation().ticket, self.positions()[receipt.observation().stamp]),
    {
        assert(point.hist().contains_timestamp(receipt.observation().stamp));
    }

    pub(in crate::queues) open spec fn sees_install(self, point: AtomicPointsTo<i64>, seen: ThreadView) -> bool {
        point.get_timestamp(seen) matches Some(stamp) && self.installed() <= stamp
    }

    // A delayed CAS can only insert in a free timestamp immediately after its read.
    pub(in crate::queues) open spec fn renewal_fits(
        self, point: AtomicPointsTo<i64>, seen: ThreadView, expected: i64, position: int,
    ) -> bool {
        forall |read: nat, later: nat| #![trigger point.hist().get_value(read), self.positions()[later]]
            point.hist().get_value(read) == Some(expected)
            && (point.get_timestamp(seen) matches Some(floor) && floor <= read)
            && !point.hist().contains_timestamp(read + 1)
            && read < later && self.positions().contains_key(later)
            ==> position <= self.positions()[later]
    }

    pub(in crate::queues) proof fn renewal_after_install_fits(
        tracked &self, point: AtomicPointsTo<i64>, seen: ThreadView, expected: i64, position: int,
    )
        requires self.valid(point), self.sees_install(point, seen),
        ensures self.renewal_fits(point, seen, expected, position),
    {
        let floor = point.get_timestamp(seen).unwrap();
        assert forall |read: nat, later: nat| #![trigger point.hist().get_value(read), self.positions()[later]]
            point.hist().get_value(read) == Some(expected)
            && floor <= read
            && !point.hist().contains_timestamp(read + 1)
            && read < later && self.positions().contains_key(later)
            implies position <= self.positions()[later] by {
            assert(point.hist().contains_timestamp(later));
            assert(self.installed <= read + 1 <= self.tip);
            assert(point.hist().contains_timestamp(read + 1));
        };
    }

    /// Carries a renewal observation across one actual resize install.
    ///
    /// The former suffix is consecutive from the preceding install, so a delayed
    /// CAS can insert before the new install only after the former tip. The
    /// observed head bounds that renewal by the resize's frozen tail.
    pub(in crate::queues) proof fn renewal_across_install_fits(
        &self, prior: Self, before: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>,
        claim: &ResizeClaim, receipt: TicketEvidence, seen: ThreadView, head: int,
    )
        requires
            prior.valid(before), self.valid(after),
            prior.sees_install(before, seen), receipt.recorded(before, seen),
            claim.installed().is_some(),
            claim.sample().epoch == before.loc(),
            head <= claim.sample().logical_tail,
            {
                let write = claim.installed().unwrap().0;
                &&& prior.tip() < write.timestamp
                &&& self.installed() == write.timestamp && self.tip() == write.timestamp
                &&& after.hist().contains_timestamp(write.timestamp)
                &&& store_insert_history(before, after, after.hist().value(write.timestamp),
                    write.timestamp, write.message_view)
                &&& self.positions() == prior.positions().insert(
                    write.timestamp, claim.sample().logical_tail + claim.sample().window)
            },
        ensures
            receipt.recorded(after, seen),
            self.renewal_fits(after, seen, receipt.observation().ticket, head + claim.sample().window),
            head + claim.sample().window <= self.positions()[self.tip()],
    {
        let installed = claim.installed().unwrap().0.timestamp;
        let floor = before.get_timestamp(seen).unwrap();
        before.get_timestamp_loc(after, seen);
        assert(before.hist().contains_timestamp(receipt.observation().stamp));
        assert(receipt.recorded(after, seen));
        assert forall |read: nat, later: nat| #![trigger after.hist().get_value(read), self.positions()[later]]
            after.hist().get_value(read) == Some(receipt.observation().ticket)
            && floor <= read
            && !after.hist().contains_timestamp(read + 1)
            && read < later && self.positions().contains_key(later)
            implies head + claim.sample().window <= self.positions()[later] by {
            assert(after.hist().contains_timestamp(later));
            assert(later <= installed);
            if later != installed {
                assert(before.hist().contains_timestamp(later));
                assert(later <= prior.tip());
                assert(prior.installed() <= read + 1 <= prior.tip());
                assert(before.hist().contains_timestamp(read + 1));
                assert(after.hist().contains_timestamp(read + 1));
            }
        };
    }

    pub(in crate::queues::sp_access::verus) proof fn singleton(point: AtomicPointsTo<i64>, stamp: nat, position: int) -> (tracked history: Self)
        requires
            point.hist().is_singleton(stamp, (point.hist().value(stamp), point.hist().thread_view(stamp))),
            represents(point.hist().value(stamp), position),
        ensures
            history.valid(point),
            history.positions() == Map::empty().insert(stamp, position),
            history.installed() == stamp, history.tip() == stamp,
    {
        let tracked history = Self {
            word: point.loc(), positions: Map::empty().insert(stamp, position), tip: stamp, installed: stamp,
        };
        assert forall |at: nat| #[trigger] point.hist().contains_timestamp(at)
            implies at == stamp by {};
        assert(point.hist().dom() =~= history.positions.dom());
        history
    }

    pub(in crate::queues::sp_access) proof fn record_renewal(
        tracked &mut self, prior: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>, seen: ThreadView,
        receipt: TicketEvidence, value: i64, event: UpdateData, position: int,
    )
        requires
            old(self).valid(prior),
            receipt.recorded(prior, seen), old(self).before_recurrence(receipt.observation().stamp),
            old(self).positions()[receipt.observation().stamp] < position,
            old(self).renewal_fits(prior, seen, receipt.observation().ticket, position),
            prior.hist().get_value(event.load_timestamp) == Some(receipt.observation().ticket),
            prior.get_timestamp(seen) matches Some(floor) && floor <= event.load_timestamp,
            store_insert_history(prior, after, value, event.load_timestamp + 1, event.store_message_view),
            represents(value, position),
        ensures
            final(self).valid(after),
            old(self).positions().contains_key(event.load_timestamp),
            old(self).positions()[event.load_timestamp] == old(self).positions()[receipt.observation().stamp],
            final(self).installed() == old(self).installed(),
            final(self).tip() == if old(self).tip() < event.load_timestamp + 1 {
                event.load_timestamp + 1
            } else { old(self).tip() },
            final(self).positions() == old(self).positions().insert(event.load_timestamp + 1, position),
    {
        let read = event.load_timestamp;
        let write = read + 1;
        let observed = receipt.observation();
        let positions = self.positions;
        let tip = self.tip;
        assert(prior.hist().contains_timestamp(read));
        assert(positions.contains_key(read));
        assert(observed.stamp <= read <= tip);
        if observed.stamp < read {
            if read < tip {
                assert(positions[read] <= positions[tip]);
            }
            assert(0 <= positions[read] - positions[observed.stamp] < TICKET_PERIOD);
            same_position_before_recurrence(observed.ticket, positions[observed.stamp], positions[read]);
        }
        if self.installed <= read {
            if write <= tip {
                assert(prior.hist().contains_timestamp(write));
            }
            assert(write == tip + 1);
        } else {
            assert(write <= self.installed);
            if write == self.installed {
                assert(prior.hist().contains_timestamp(write));
            }
        }
        assert forall |other: nat| #![trigger positions[other]]
            positions.contains_key(other) implies {
                &&& other < write ==> positions[other] <= position
                &&& write < other ==> position <= positions[other]
            } by {
            if other < read {
                assert(positions[other] <= positions[read]);
            }
        };
        self.insert(prior, after, value, write, event.store_message_view, position, false);
    }

    pub(in crate::queues::sp_access) proof fn record_install(
        tracked &mut self, prior: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>,
        before: ThreadView, after_view: ThreadView, value: i64, write: StoreData, position: int,
    )
        requires
            old(self).valid(prior), old(self).sees_install(prior, before),
            old(self).positions()[old(self).tip()] <= position,
            store_timestamp_in_view(prior, after, before, after_view, write.message_view, write.timestamp),
            store_insert_history(prior, after, value, write.timestamp, write.message_view),
            represents(value, position),
        ensures
            final(self).valid(after), final(self).installed() == write.timestamp, final(self).tip() == write.timestamp,
            final(self).positions() == old(self).positions().insert(write.timestamp, position),
            after.hist().is_max_timestamp(write.timestamp),
            old(self).tip() < write.timestamp,
    {
        let positions = self.positions;
        let tip = self.tip;
        assert(self.installed < write.timestamp);
        if write.timestamp <= self.tip {
            assert(prior.hist().contains_timestamp(write.timestamp));
        }
        assert forall |other: nat| #![trigger positions[other]]
            positions.contains_key(other) implies {
                &&& other < write.timestamp ==> positions[other] <= position
                &&& write.timestamp < other ==> position <= positions[other]
            } by {
            assert(prior.hist().contains_timestamp(other));
            assert(other <= tip);
            if other < tip {
                assert(positions[other] <= positions[tip]);
            }
        };
        self.insert(prior, after, value, write.timestamp, write.message_view, position, true);
    }

    proof fn insert(
        tracked &mut self, prior: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>, value: i64,
        stamp: nat, message: ThreadView, position: int, install: bool,
    )
        requires
            old(self).valid(prior),
            store_insert_history(prior, after, value, stamp, message),
            represents(value, position),
            if install { old(self).tip() < stamp } else { stamp <= old(self).tip() + 1 },
            forall |other: nat| #![trigger old(self).positions()[other]]
                old(self).positions().contains_key(other) ==> {
                    &&& other < stamp ==> old(self).positions()[other] <= position
                    &&& stamp < other ==> position <= old(self).positions()[other]
                },
        ensures
            final(self).valid(after),
            final(self).positions() == old(self).positions().insert(stamp, position),
            final(self).tip() == if old(self).tip() < stamp { stamp } else { old(self).tip() },
            final(self).installed() == if install { stamp } else { old(self).installed() },
    {
        let prior_positions = self.positions;
        let prior_tip = self.tip;
        let prior_install = self.installed;
        self.positions = prior_positions.insert(stamp, position);
        if self.tip < stamp {
            self.tip = stamp;
        }
        if install {
            self.installed = stamp;
        }
        assert forall |at: nat| #[trigger] self.positions.contains_key(at)
            <==> after.hist().contains_timestamp(at) by {};
        assert(self.positions.dom() =~= after.hist().dom());
        assert forall |at: nat| #[trigger] after.hist().contains_timestamp(at) implies at <= self.tip by {
            if at != stamp {
                assert(prior.hist().contains_timestamp(at));
            }
        };
        assert forall |at: nat| #[trigger] after.hist().contains_timestamp(at)
            || !(self.installed <= at <= self.tip) by {
            if self.installed <= at <= self.tip && at != stamp {
                assert(!install);
                assert(prior_install <= at <= prior_tip);
                assert(prior.hist().contains_timestamp(at));
            }
        };
        assert forall |at: nat| #[trigger] self.positions.contains_key(at)
            implies represents(after.hist().value(at), self.positions[at]) by {
            if at != stamp {
                assert(prior_positions.contains_key(at));
                assert(after.hist().value(at) == prior.hist().value(at));
            }
        };
        assert forall |older: nat, newer: nat|
            #![trigger self.positions[older], self.positions[newer]]
            older < newer && self.positions.contains_key(older) && self.positions.contains_key(newer)
                implies self.positions[older] <= self.positions[newer] by {
            if older != stamp {
                assert(prior_positions.contains_key(older));
            }
            if newer != stamp {
                assert(prior_positions.contains_key(newer));
            }
        };
    }
}

} // verus!
