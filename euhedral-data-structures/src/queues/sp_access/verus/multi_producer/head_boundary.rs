// verus: proven
//! A head publication after crossing LINK carries the corresponding epoch install.

use super::ResizeClaim;
use crate::queues::chunk::successor::verus::{LinkHandoff, LinkPublication, SuccessorRead};
use crate::queues::sp_access::verus::{BoundaryHead, HeadFloor, HeadRight, TicketEvidence};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, group_view_history, store_release,
};
use euhedral_weak_memory::thread_view::ThreadView;
use std::sync::atomic::Ordering;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

impl ResizeClaim {
    /// The stamped boundary may follow an earlier write of the same head value.
    pub(in crate::queues) open spec fn head_carries_install(self, head: HeadRight, boundary: HeadFloor) -> bool {
        &&& self.installed().is_some()
        &&& head.valid()
        &&& head.word().loc() == self.head()
        &&& boundary.matches(head)
        &&& boundary.position == self.sample().logical_tail
        &&& forall|stamp: nat| #[trigger] head.word().hist().contains_timestamp(stamp)
            && boundary.stamp <= stamp ==>
                head.word().hist().thread_view(stamp).contains(self.installed().unwrap().1)
    }

    pub(in crate::queues) proof fn record_boundary_head<T, A>(
        &self, publication: &LinkPublication<T, A>, handoff: &LinkHandoff<T>, prior: HeadRight,
        head: HeadRight, boundary: &BoundaryHead, before: ThreadView, write: StoreData, value: i64,
    )
        requires
            self.installed().is_some(),
            self.linked() == Some(publication.receipt()),
            publication.successor().slot == self.sample().link_slot,
            publication.successor().cell.loc() == self.sample().successor_cell,
            publication.receipt().message_view.contains(self.installed().unwrap().1),
            handoff.acquired_from(publication, before),
            head.valid(), head.word().loc() == self.head(),
            boundary.floor().matches(head),
            boundary.floor().position == self.sample().logical_tail,
            boundary.floor().stamp == head.tip() == write.timestamp,
            write.order == Ordering::Release,
            store_release(prior.word(), head.word(), before, boundary.floor().seen,
                value, write.timestamp, write.message_view),
        ensures self.head_carries_install(head, boundary.floor()),
    {
        let installed = self.installed().unwrap().1;
        ThreadView::contains_trans(before, publication.receipt().message_view, installed);
        self.record_head_with_install(prior, head, boundary, before, write, value);
    }

    pub(in crate::queues) proof fn record_followed_boundary<T, A>(
        &self, publication: &LinkPublication<T, A>, followed: &SuccessorRead<T>, prior: HeadRight,
        head: HeadRight, boundary: &BoundaryHead, before: ThreadView, write: StoreData, value: i64,
    )
        requires
            self.installed().is_some(),
            self.linked() == Some(publication.receipt()),
            publication.successor().slot == self.sample().link_slot,
            publication.successor().cell.loc() == self.sample().successor_cell,
            publication.receipt().message_view.contains(self.installed().unwrap().1),
            followed.followed_link(publication),
            before.contains(followed.after()),
            head.valid(), head.word().loc() == self.head(),
            boundary.floor().matches(head),
            boundary.floor().position == self.sample().logical_tail,
            boundary.floor().stamp == head.tip() == write.timestamp,
            write.order == Ordering::Release,
            store_release(prior.word(), head.word(), before, boundary.floor().seen,
                value, write.timestamp, write.message_view),
        ensures self.head_carries_install(head, boundary.floor()),
    {
        ThreadView::contains_trans(before, followed.after(), publication.receipt().message_view);
        ThreadView::contains_trans(before, publication.receipt().message_view, self.installed().unwrap().1);
        self.record_head_with_install(prior, head, boundary, before, write, value);
    }

    proof fn record_head_with_install(
        &self, prior: HeadRight, head: HeadRight, boundary: &BoundaryHead,
        before: ThreadView, write: StoreData, value: i64,
    )
        requires
            self.installed().is_some(), before.contains(self.installed().unwrap().1),
            head.valid(), head.word().loc() == self.head(),
            boundary.floor().matches(head),
            boundary.floor().position == self.sample().logical_tail,
            boundary.floor().stamp == head.tip() == write.timestamp,
            write.order == Ordering::Release,
            store_release(prior.word(), head.word(), before, boundary.floor().seen,
                value, write.timestamp, write.message_view),
        ensures self.head_carries_install(head, boundary.floor()),
    {
        let installed = self.installed().unwrap().1;
        ThreadView::contains_strict_contains(write.message_view, before);
        ThreadView::contains_trans(write.message_view, before, installed);
        assert forall|stamp: nat| #[trigger] head.word().hist().contains_timestamp(stamp)
            && boundary.floor().stamp <= stamp implies
                head.word().hist().thread_view(stamp).contains(installed) by {
            assert(stamp <= head.tip());
            assert(stamp == write.timestamp);
        };
    }

    pub(in crate::queues) proof fn carry_install_over_head_release(
        &self, prior: HeadRight, head: HeadRight, boundary: HeadFloor,
        before: ThreadView, floor: HeadFloor, write: StoreData, value: i64,
    )
        requires
            self.head_carries_install(prior, boundary),
            head.valid(),
            head.positions() == prior.positions().insert(write.timestamp, floor.position),
            prior.tip() < write.timestamp == floor.stamp,
            before.contains(prior.word().hist().thread_view(prior.tip())),
            write.order == Ordering::Release,
            store_release(prior.word(), head.word(), before, floor.seen,
                value, write.timestamp, write.message_view),
        ensures self.head_carries_install(head, boundary),
    {
        let installed = self.installed().unwrap().1;
        let tip = prior.tip();
        assert(prior.word().hist().contains_timestamp(tip));
        assert(prior.word().hist().contains_timestamp(boundary.stamp));
        assert(boundary.stamp <= tip);
        assert(prior.word().hist().thread_view(tip).contains(installed));
        ThreadView::contains_trans(before, prior.word().hist().thread_view(tip), installed);
        ThreadView::contains_strict_contains(write.message_view, before);
        ThreadView::contains_trans(write.message_view, before, installed);
        head.word().get_timestamp_loc(prior.word(), boundary.seen);
        assert forall|stamp: nat| #[trigger] head.word().hist().contains_timestamp(stamp)
            && boundary.stamp <= stamp implies
                head.word().hist().thread_view(stamp).contains(installed) by {
            if stamp != write.timestamp {
                assert(prior.word().hist().contains_timestamp(stamp));
                assert(prior.word().hist().thread_view(stamp).contains(installed));
            }
        };
    }

    /// A producer can lag behind the boundary or acquire its install.
    pub(in crate::queues) proof fn observed_head_bounds_renewal(
        &self, head: HeadRight, boundary: Option<HeadFloor>, read: TicketEvidence, seen: ThreadView,
    )
        requires
            self.installed().is_some(),
            head.valid(), head.word().loc() == self.head(),
            match boundary {
                None => head.positions()[head.tip()] <= self.sample().logical_tail,
                Some(floor) => self.head_carries_install(head, floor),
            },
            read.recorded(head.word(), seen),
        ensures
            head.positions().contains_key(read.observation().stamp),
            boundary.is_none() ==> head.positions()[read.observation().stamp] <= self.sample().logical_tail,
            boundary matches Some(floor) && floor.stamp <= read.observation().stamp
                ==> seen.contains(self.installed().unwrap().1),
            head.positions()[read.observation().stamp] <= self.sample().logical_tail
                || seen.contains(self.installed().unwrap().1),
    {
        let observed = read.observation();
        let installed = self.installed().unwrap().1;
        assert(head.word().hist().contains_timestamp(observed.stamp));
        match boundary {
            None => {
                assert(head.word().hist().contains_timestamp(head.tip()));
                assert(observed.stamp <= head.tip());
                assert(head.positions()[observed.stamp] <= head.positions()[head.tip()]);
            },
            Some(floor) => {
                if observed.stamp < floor.stamp {
                    assert(head.positions()[observed.stamp] <= head.positions()[floor.stamp]);
                } else {
                    assert(observed.message == head.word().hist().thread_view(observed.stamp));
                    assert(observed.message.contains(installed));
                    ThreadView::contains_trans(observed.seen, observed.message, installed);
                    ThreadView::contains_trans(seen, observed.seen, installed);
                }
            },
        }
    }

    pub(in crate::queues) proof fn observed_install_floor(
        &self, epoch: AtomicPointsTo<i64>, seen: ThreadView,
    )
        requires
            self.installed().is_some(), epoch.loc() == self.sample().epoch,
            epoch.get_timestamp(self.installed().unwrap().1) matches Some(floor)
                && self.installed().unwrap().0.timestamp <= floor,
            seen.contains(self.installed().unwrap().1),
        ensures
            epoch.get_timestamp(seen) matches Some(floor) && self.installed().unwrap().0.timestamp <= floor,
    {
        epoch.get_timestamp_monotonic(seen, self.installed().unwrap().1);
    }
}

} // verus!
