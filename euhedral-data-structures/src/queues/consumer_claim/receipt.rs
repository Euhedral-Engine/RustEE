// verus: proven
//! Claim flag receipts. The checkout source audit ties each refusal to the actual failed CAS.

#[cfg(verus_keep_ghost)]
use crate::queues::chunk::compact_payload::ParkingMark;
use crate::queues::{ReleaseHistory, ReleaseObservation, ReleaseViewToken, RemovedPositions};
#[cfg(verus_keep_ghost)]
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{AtomicHistory, StoreData, UpdateData};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, store_release, update_fail};
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;
#[cfg(verus_keep_ghost)]
use vstd::tokens::ElementToken;
#[cfg(verus_keep_ghost)]
use vstd::tokens::InstanceId;

verus! {

/// The flag was cleared by the release store it names.
#[allow(dead_code, reason = "only the proof reads the receipt")]
pub tracked struct FlagReleased {
    ghost flag: Loc,
    ghost role: Option<Loc>,
    ghost cell: CellId,
    ghost acquired: nat,
    ghost store: StoreData,
    tracked history: ReleaseHistory,
    tracked entry: ReleaseObservation,
    tracked view_tok: ReleaseViewToken,
    tracked passed: RemovedPositions,
}

impl FlagReleased {
    pub(in crate::queues) closed spec fn flag(&self) -> Loc { self.flag }

    pub(in crate::queues) closed spec fn role(&self) -> Option<Loc> { self.role }

    pub(in crate::queues) closed spec fn cell(&self) -> CellId { self.cell }

    pub(in crate::queues) closed spec fn acquired(&self) -> nat { self.acquired }

    pub(in crate::queues) closed spec fn store(&self) -> StoreData { self.store }

    /// Timestamp of the Release store that cleared the role flag.
    pub closed spec fn stamp(&self) -> nat { self.store.timestamp }

    pub(in crate::queues) proof fn bind_stamp(&self)
        ensures self.stamp() == self.store().timestamp,
    {}

    /// The mark of the parking receipt the release left in the flag, when it left a marked one.
    pub(in crate::queues) closed spec fn parked(&self) -> Option<ParkingMark> { self.entry.element().1@.0 }

    /// SPSC reader progress `(published_ticket, held_peek, front_ready)` handed off by the release.
    pub closed spec fn spsc_progress(&self) -> Option<(int, bool, bool)> { self.entry.element().1@.1 }

    /// The next position handed back by the single writer at this release.
    pub closed spec fn writer_end(&self) -> Option<int> { self.entry.element().1@.2 }

    pub(in crate::queues) closed spec fn history(&self) -> InstanceId { self.history.id() }

    pub(in crate::queues) closed spec fn monotonic(&self) -> bool { self.history.monotonic() }

    #[verifier::type_invariant]
    spec fn recorded(&self) -> bool {
        &&& self.entry.instance_id() == self.history()
        &&& self.entry.element().0 == self.store().timestamp
        &&& self.view_tok.instance_id() == self.history()
        &&& self.view_tok.element() == (self.store().timestamp, self.store().message_view)
    }

    pub(in crate::queues) closed spec fn accounts_from(&self, prior: Option<int>) -> bool {
        &&& self.passed.instance_id() == self.history()
        &&& self.monotonic() ==> (self.spsc_progress() matches Some((end, _, _)) ==>
            forall |p: int| #[trigger] self.passed.contains(p) <==>
                (if prior.is_some() { prior.unwrap() } else { 0int }) <= p < end)
    }

    /// Leave an observation with the next reader and take the positions
    /// crossed under this claim. The observation has no removal rights.
    pub(in crate::queues) proof fn split_passed(tracked self, base: int, delivered: int)
        -> (tracked out: (Self, RemovedPositions))
        requires
            self.accounts_from(Some(base)),
            self.monotonic(),
            self.spsc_progress() matches Some((end, _, _)) && end == base + delivered,
            0 <= delivered,
        ensures
            out.0.flag() == self.flag(),
            out.0.cell() == self.cell(),
            out.0.history() == self.history(),
            out.0.monotonic() == self.monotonic(),
            out.0.store() == self.store(),
            out.0.spsc_progress() == self.spsc_progress(),
            out.1.instance_id() == self.history(),
            forall |p: int| #[trigger] out.1.contains(p) <==> base <= p < base + delivered,
    {
        let tracked observed = self.copy_observation();
        (observed, self.passed)
    }

    /// The signaled head and its view stay in the release log. A caller can retain
    /// that observation while returning the separate exclusive checkout.
    pub(in crate::queues) proof fn copy_observation(tracked &self) -> (tracked copy: Self)
        ensures
            copy.flag() == self.flag(),
            copy.cell() == self.cell(),
            copy.monotonic() == self.monotonic(),
            copy.history() == self.history(),
            copy.store() == self.store(),
            copy.spsc_progress() == self.spsc_progress(),
    {
        use_type_invariant(self);
        Self {
            flag: self.flag, role: self.role, cell: self.cell, acquired: self.acquired,
            store: self.store, history: self.history.clone(), entry: self.entry.clone(),
            view_tok: self.view_tok.clone(), passed: RemovedPositions::empty(self.history()),
        }
    }

    pub(super) proof fn borrow_view_tok(tracked &self) -> (tracked tok: &ReleaseViewToken)
        ensures
            tok.instance_id() == self.history(),
            tok.element() == (self.store().timestamp, self.store().message_view),
    {
        use_type_invariant(self);
        &self.view_tok
    }

    pub(in crate::queues) proof fn agrees(tracked &self, tracked read: &ReleaseObservation)
        requires read.instance_id() == self.history(), read.element().0 == self.store().timestamp,
        ensures
            read.element().1@.0 == self.parked(),
            read.element().1@.1 == self.spsc_progress(),
            read.element().1@.2 == self.writer_end(),
    {
        use_type_invariant(self);
        self.history.agrees(self.entry.element(), read.element(), &self.entry, read);
    }

    pub(super) proof fn order_before(tracked &self, tracked read: &ReleaseObservation)
        requires
            self.monotonic(),
            read.instance_id() == self.history(),
            self.store().timestamp <= read.element().0,
            self.spsc_progress().is_some(),
            read.element().1@.1.is_some(),
        ensures
            self.spsc_progress().unwrap().0 <= read.element().1@.1.unwrap().0,
    {
        use_type_invariant(self);
        self.history.ordered(self.entry.element(), read.element(), &self.entry, read);
    }

    /// Minted while the invariant is open, from the points-to before and after the release store.
    #[allow(clippy::too_many_arguments, reason = "proof-only receipt constructor")]
    pub(super) proof fn mint<V>(
        tracked authority: &GhostVarAuth<V>, role: Option<Loc>, acquired: nat,
        before: AtomicPointsTo<bool>, after: AtomicPointsTo<bool>, old_view: ThreadView, new_view: ThreadView,
        store: StoreData, tracked history: &ReleaseHistory, tracked entry: ReleaseObservation,
        tracked view_tok: ReleaseViewToken, tracked passed: RemovedPositions, prior: Option<int>,
    ) -> (tracked receipt: Self)
        requires
            entry.instance_id() == history.id(), entry.element().0 == store.timestamp,
            passed.instance_id() == history.id(),
            history.monotonic() ==> (entry.element().1@.1 matches Some((end, _, _)) ==>
                forall |p: int| #[trigger] passed.contains(p) <==>
                    (if prior.is_some() { prior.unwrap() } else { 0int }) <= p < end),
            view_tok.instance_id() == history.id(),
            view_tok.element() == (store.timestamp, store.message_view),
            before.hist().is_max_timestamp(acquired),
            before.hist().get_value(acquired) == Some(true),
            acquired < store.timestamp,
            store.order == Ordering::Release,
            store_release(before, after, old_view, new_view, false, store.timestamp, store.message_view),
        ensures
            receipt.flag() == authority.id(), receipt.role() == role, receipt.cell() == after.loc(),
            receipt.acquired() == acquired,
            receipt.store() == store, receipt.history() == history.id(),
            receipt.monotonic() == history.monotonic(),
            receipt.accounts_from(prior),
            receipt.parked() == entry.element().1@.0,
            receipt.spsc_progress() == entry.element().1@.1,
            receipt.writer_end() == entry.element().1@.2,
    {
        Self { flag: authority.id(), role, cell: after.loc(), acquired, store, history: history.clone(), entry, view_tok, passed }
    }
}

/// The flag was taken: the compare-exchange it names read `true`.
#[allow(dead_code, reason = "only the proof reads the receipt")]
pub tracked struct FlagRefused {
    ghost flag: Loc,
    ghost cell: CellId,
    ghost load: UpdateData,
    ghost before: ThreadView,
    ghost after: ThreadView,
    ghost history: AtomicHistory<bool>,
}

impl FlagRefused {
    pub(in crate::queues) closed spec fn flag(&self) -> Loc { self.flag }

    pub(in crate::queues) closed spec fn cell(&self) -> CellId { self.cell }

    pub(in crate::queues) closed spec fn load(&self) -> UpdateData { self.load }

    pub(in crate::queues) closed spec fn attempted(&self, before: ThreadView, after: ThreadView) -> bool {
        &&& self.before == before && self.after == after
        &&& self.load.success_order == Ordering::Acquire
        &&& self.load.failure_order == Some(Ordering::Relaxed)
        &&& self.load.weak == Some(false)
        &&& self.history.get(self.load.load_timestamp) == Some((true, self.load.load_message_view))
    }

    /// The history the refused load read from.
    pub(in crate::queues) closed spec fn history(&self) -> AtomicHistory<bool> { self.history }

    /// Minted while the invariant is open, from the points-to before and after the failed compare-exchange.
    pub(super) proof fn mint<V>(
        tracked authority: &GhostVarAuth<V>,
        before: AtomicPointsTo<bool>, after: AtomicPointsTo<bool>, old_view: ThreadView, new_view: ThreadView,
        load: UpdateData,
    ) -> (tracked receipt: Self)
        requires
            update_fail(before, after, old_view, new_view, true, Ordering::Relaxed, load),
            load.success_order == Ordering::Acquire, load.failure_order == Some(Ordering::Relaxed),
            load.weak == Some(false),
        ensures
            receipt.flag() == authority.id(), receipt.cell() == after.loc(),
            receipt.attempted(old_view, new_view),
            receipt.load() == load, receipt.history() == before.hist(),
            receipt.history().get(load.load_timestamp) == Some((true, load.load_message_view)),
    {
        Self { flag: authority.id(), cell: after.loc(), load, history: before.hist(), before: old_view, after: new_view }
    }
}

} // verus!
