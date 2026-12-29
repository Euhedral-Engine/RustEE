// verus: proven
//! Strict logical progress through the physical MP tail history.

use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, store_insert_history,
};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

use super::{TicketEvidence, no_ticket_gaps, same_ticket};
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};
use crate::queues::verus::ticket_period::{
    same_position_before_recurrence, same_ticket_before_recurrence,
};

verus! {

broadcast use group_view_history;

/// The MP tail's logical encoding includes the low resize bit.
pub tracked struct MpTailHistory {
    ghost word: CellId,
    ghost positions: Map<nat, int>,
    ghost tip: nat,
}

impl MpTailHistory {
    /// Unpack the logical positions recorded beside the unique tail word.
    pub(in crate::queues) proof fn with_tail(
        tracked record: Ghost<Self>, tracked tail: &AtomicPointsTo<i64>,
    ) -> (tracked out: Self)
        requires record@.valid(*tail),
        ensures out == record@,
    {
        Self { word: record@.word, positions: record@.positions, tip: record@.tip }
    }

    pub(in crate::queues) closed spec fn word(self) -> CellId { self.word }

    pub(in crate::queues) closed spec fn positions(self) -> Map<nat, int> { self.positions }

    pub(in crate::queues) closed spec fn tip(self) -> nat { self.tip }

    pub(in crate::queues) closed spec fn valid(self, point: AtomicPointsTo<i64>) -> bool {
        &&& self.word() == point.loc()
        &&& no_ticket_gaps(point)
        &&& point.hist().is_max_timestamp(self.tip())
        &&& self.positions().dom() == point.hist().dom()
        &&& forall |stamp: nat| #[trigger] self.positions().contains_key(stamp)
            ==> represents(point.hist().value(stamp), self.positions()[stamp])
        &&& forall |older: nat, newer: nat|
            #![trigger self.positions()[older], self.positions()[newer]]
            older < newer && self.positions().contains_key(older) && self.positions().contains_key(newer)
                ==> self.positions()[older] < self.positions()[newer]
    }

    pub(in crate::queues) open spec fn before_recurrence(self, stamp: nat) -> bool {
        &&& self.positions().contains_key(stamp)
        &&& self.positions()[self.tip()] - self.positions()[stamp] < TICKET_PERIOD
    }

    /// The positions cover exactly the written stamps and grow strictly with the stamp.
    pub(in crate::queues) proof fn positions_cover(self, point: AtomicPointsTo<i64>)
        requires self.valid(point),
        ensures
            forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
                <==> self.positions().contains_key(stamp),
            point.hist().is_max_timestamp(self.tip()),
            self.positions().contains_key(self.tip()),
            forall |stamp: nat| #[trigger] self.positions().contains_key(stamp)
                ==> represents(point.hist().value(stamp), self.positions()[stamp]),
            forall |older: nat, newer: nat| older < newer && self.positions().contains_key(older)
                && self.positions().contains_key(newer)
                ==> #[trigger] self.positions()[older] < #[trigger] self.positions()[newer],
    {
        assert forall |stamp: nat| #[trigger] point.hist().contains_timestamp(stamp)
            <==> self.positions().contains_key(stamp) by {
            assert(self.positions().dom().contains(stamp) <==> point.hist().dom().contains(stamp));
        };
    }

    pub(in crate::queues) proof fn represents_observed(
        self, point: AtomicPointsTo<i64>, receipt: TicketEvidence, seen: ThreadView,
    )
        requires self.valid(point), receipt.recorded(point, seen),
        ensures represents(receipt.observation().ticket, self.positions()[receipt.observation().stamp]),
    {
        assert(point.hist().contains_timestamp(receipt.observation().stamp));
        assert(self.positions().contains_key(receipt.observation().stamp));
    }

    pub(in crate::queues::sp_access::verus) proof fn singleton(point: AtomicPointsTo<i64>, stamp: nat, position: int) -> (tracked history: Self)
        requires
            point.hist().is_singleton(stamp, (point.hist().value(stamp), point.hist().thread_view(stamp))),
            represents(point.hist().value(stamp), position),
        ensures
            history.valid(point),
            history.positions() == Map::empty().insert(stamp, position),
            history.tip() == stamp,
    {
        let tracked history = Self {
            word: point.loc(), positions: Map::empty().insert(stamp, position), tip: stamp,
        };
        assert forall |at: nat| #[trigger] point.hist().contains_timestamp(at)
            implies at == stamp by {};
        assert(point.hist().dom() =~= history.positions.dom());
        history
    }

    pub(in crate::queues) proof fn observed_before_recurrence(
        tracked &self, point: AtomicPointsTo<i64>, receipt: TicketEvidence, seen: ThreadView,
    )
        requires self.valid(point), receipt.recorded(point, seen), self.before_recurrence(receipt.observation().stamp),
        ensures same_ticket(point, receipt.observation().stamp, receipt.observation().ticket),
    {
        let observed = receipt.observation();
        let positions = self.positions();
        assert forall |other: nat| #[trigger] point.hist().get_value(other) == Some(observed.ticket)
            && observed.stamp < other implies {
            &&& positions.contains_key(other)
            &&& represents(observed.ticket, positions[other])
            &&& 0 < positions[other] - positions[observed.stamp] < TICKET_PERIOD
        } by {
            assert(point.hist().contains_timestamp(other));
            assert(other <= self.tip());
            if other < self.tip() {
                assert(positions[other] < positions[self.tip()]);
            }
        };
        same_ticket_before_recurrence(receipt, point, seen, positions);
    }

    /// The comparison and the sample identify the same write even when
    /// adding to the ticket has already crossed the signed boundary.
    pub(in crate::queues) proof fn match_tail_read(
        tracked &self, point: AtomicPointsTo<i64>, sample: TicketEvidence,
        view: ThreadView, matched: nat,
    )
        requires
            self.valid(point), sample.recorded(point, view),
            point.hist().get_value(matched) == Some(sample.observation().ticket),
            point.get_timestamp(view) matches Some(floor) && floor <= matched,
            self.positions()[matched] - self.positions()[sample.observation().stamp] < TICKET_PERIOD,
        ensures matched == sample.observation().stamp,
    {
        let saved = sample.observation();
        assert(point.hist().contains_timestamp(matched));
        assert(point.hist().contains_timestamp(saved.stamp));
        assert(saved.stamp <= matched);
        if saved.stamp < matched {
            assert(self.positions()[saved.stamp] < self.positions()[matched]);
            same_position_before_recurrence(
                saved.ticket, self.positions()[saved.stamp], self.positions()[matched],
            );
        }
    }

    pub(in crate::queues) proof fn update_is_current(
        tracked &self, prior: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>,
        value: i64, event: UpdateData,
    )
        requires
            self.valid(prior), prior.hist().contains_timestamp(event.load_timestamp),
            store_insert_history(prior, after, value, event.load_timestamp + 1, event.store_message_view),
        ensures
            event.load_timestamp == self.tip(),
            prior.hist().is_max_timestamp(event.load_timestamp),
            after.hist().is_max_timestamp(event.load_timestamp + 1),
    {
        mp_tail_step(prior, after, value, event);
    }

    pub(in crate::queues) proof fn append(
        tracked &mut self, prior: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>,
        value: i64, event: UpdateData, position: int,
    )
        requires
            old(self).valid(prior),
            prior.hist().contains_timestamp(event.load_timestamp),
            store_insert_history(prior, after, value, event.load_timestamp + 1, event.store_message_view),
            represents(value, position),
            old(self).positions()[old(self).tip()] < position,
        ensures
            final(self).valid(after), event.load_timestamp == old(self).tip(),
            final(self).tip() == event.load_timestamp + 1,
            final(self).positions() == old(self).positions().insert(event.load_timestamp + 1, position),
    {
        mp_tail_step(prior, after, value, event);
        assert(event.load_timestamp == self.tip());
        let old_positions = self.positions;
        let old_tip = self.tip;
        let write = event.load_timestamp + 1;
        self.positions = old_positions.insert(write, position);
        self.tip = write;
        assert forall |stamp: nat| #[trigger] self.positions.contains_key(stamp)
            <==> after.hist().contains_timestamp(stamp) by {
            if stamp != write {
                assert(old_positions.contains_key(stamp) <==> prior.hist().contains_timestamp(stamp));
            }
        };
        assert(self.positions.dom() =~= after.hist().dom());
        assert forall |stamp: nat| #[trigger] self.positions.contains_key(stamp)
            implies represents(after.hist().value(stamp), self.positions[stamp]) by {
            if stamp != write {
                assert(old_positions.contains_key(stamp));
                assert(after.hist().value(stamp) == prior.hist().value(stamp));
            }
        };
        assert forall |older: nat, newer: nat|
            #![trigger self.positions[older], self.positions[newer]]
            older < newer && self.positions.contains_key(older) && self.positions.contains_key(newer)
                implies self.positions[older] < self.positions[newer] by {
            assert(old_positions.contains_key(older));
            if newer == write {
                if older < old_tip {
                    assert(old_positions[older] < old_positions[old_tip]);
                }
            } else {
                assert(old_positions.contains_key(newer));
            }
        };
    }
}

pub(in crate::queues::sp_access) proof fn mp_tail_step(
    prior: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>, value: i64, event: UpdateData,
)
    requires
        no_ticket_gaps(prior), prior.hist().contains_timestamp(event.load_timestamp),
        store_insert_history(prior, after, value, event.load_timestamp + 1, event.store_message_view),
    ensures
        prior.hist().is_max_timestamp(event.load_timestamp),
        after.hist().is_max_timestamp(event.load_timestamp + 1),
        no_ticket_gaps(after),
{
    let read = event.load_timestamp;
    let write = read + 1;
    assert forall |stamp: nat| #[trigger] prior.hist().contains_timestamp(stamp) implies stamp <= read by {
        if read < stamp {
            assert(prior.hist().contains_timestamp(read + 1));
        }
    };
    assert forall |stamp: nat| #[trigger] after.hist().contains_timestamp(stamp) implies stamp <= write by {
        if stamp != write {
            assert(prior.hist().contains_timestamp(stamp));
        }
    };
    assert forall |older: nat, newer: nat|
        #![trigger after.hist().contains_timestamp(older), after.hist().contains_timestamp(newer)]
        after.hist().contains_timestamp(older) && after.hist().contains_timestamp(newer) && older < newer
        implies after.hist().contains_timestamp(older + 1) by {
        assert(prior.hist().contains_timestamp(older));
        if older < read {
            assert(prior.hist().contains_timestamp(older + 1));
        }
    };
}

} // verus!
