// verus: proven
//! Custody of the bounded single producer's writer and entry cache.

use super::bounded_physical::live::PhysicalWriter;
use super::bounded_reuse_view::covers_head_message;
use super::sp_credit::represents;
use crate::queues::sp_access::verus::{EntryCache, HeadFloor, HeadRight};
use euhedral_weak_memory::atomic_weak::{LoadData, load_acquire};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;

verus! {

broadcast use group_thread_view_axioms;

pub(in crate::queues) tracked struct WriterState {
    tracked writer: PhysicalWriter,
    tracked entry: EntryCache,
    ghost startup: ThreadView,
    tracked cursor_park: Option<GhostVar<Option<(ThreadView, EntryCache)>>>,
}

impl WriterState {
    pub(in crate::queues) closed spec fn writer(self) -> PhysicalWriter { self.writer }

    pub(in crate::queues) closed spec fn entry(self) -> EntryCache { self.entry }

    pub(in crate::queues) closed spec fn startup(self) -> ThreadView { self.startup }

    pub(in crate::queues) closed spec fn cursor_park(self) -> Option<GhostVar<Option<(ThreadView, EntryCache)>>> {
        self.cursor_park
    }

    pub(in crate::queues) open spec fn valid(self) -> bool {
        let writer = self.writer()@;
        &&& !writer.reserved
        &&& writer.pending_refresh.is_none()
        &&& writer.tickets.valid()
        &&& writer.tickets.owns_tail()
        &&& writer.tickets.visible(writer.seen)
        &&& 2 * writer.end == writer.tickets.positions().tail
        &&& self.entry().current_for(writer.tickets)
        &&& (writer.tickets.positions().bounded ==> self.entry().floor().is_some() && self.startup() == writer.initial && writer.park_token.is_none())
        &&& (self.entry().floor().is_some() ==> self.entry().origin() == writer.floor)
        &&& (self.entry().floor().is_none() ==> self.entry().renewed().is_none())
        &&& writer.seen.contains(writer.floor.seen)
        &&& match (self.cursor_park(), writer.park_token) {
            (Some(token), Some(id)) => token.id() == id && (token@ matches Some((_, cached)) && cached == self.entry()),
            (None, None) => true,
            _ => false,
        }
    }

    pub(in crate::queues) open spec fn head(self) -> CellId {
        self.writer()@.tickets.positions().head
    }

    pub(in crate::queues) open spec fn required_view(self) -> ThreadView {
        let base = self.writer()@.seen.join(self.startup());
        match self.cursor_park() {
            Some(token) => match token@ {
                Some((parked, _)) => base.join(parked),
                None => base,
            },
            None => base,
        }
    }

    pub(in crate::queues) proof fn new(
        tracked writer: PhysicalWriter, tracked entry: EntryCache, startup: ThreadView,
    ) -> (tracked state: Self)
        ensures state.writer() == writer, state.entry() == entry, state.startup() == startup,
            state.cursor_park().is_none(),
    {
        Self { writer, entry, startup, cursor_park: None }
    }

    pub(in crate::queues) proof fn new_with_cursor(
        tracked writer: PhysicalWriter, tracked entry: EntryCache, startup: ThreadView,
        tracked cursor_park: GhostVar<Option<(ThreadView, EntryCache)>>,
    ) -> (tracked state: Self)
        ensures
            state.writer() == writer, state.entry() == entry, state.startup() == startup,
            state.cursor_park() == Some(cursor_park),
    {
        Self { writer, entry, startup, cursor_park: Some(cursor_park) }
    }

    pub(in crate::queues) proof fn borrow_writer(tracked &self) -> (tracked writer: &PhysicalWriter)
        ensures *writer == self.writer(),
    {
        &self.writer
    }

    pub(in crate::queues) proof fn into_parts(tracked self) -> (tracked parts: (PhysicalWriter, EntryCache))
        ensures parts == (self.writer(), self.entry()),
    {
        (self.writer, self.entry)
    }

    pub(in crate::queues) proof fn into_parts_with_cursor(
        tracked self,
    ) -> (tracked parts: (PhysicalWriter, EntryCache, Option<GhostVar<Option<(ThreadView, EntryCache)>>>))
        ensures parts == (self.writer(), self.entry(), self.cursor_park()),
    {
        (self.writer, self.entry, self.cursor_park)
    }
}

/// The acquire that found the current window exhausted.
pub(in crate::queues) tracked struct SpscRefusal {
    pub(in crate::queues) ghost observed: (HeadRight, HeadFloor, LoadData),
    pub(in crate::queues) ghost wire: i64,
    pub(in crate::queues) ghost before: ThreadView,
}

impl SpscRefusal {
    #[verifier::opaque]
    pub(in crate::queues) open spec fn read_at(
        self, head: CellId,
    ) -> bool {
        let (history, floor, read) = self.observed;
        &&& history.valid()
        &&& history.word().loc() == head
        &&& floor.stamp == read.timestamp
        &&& covers_head_message(history, floor)
        &&& represents(self.wire, floor.position)
        &&& load_acquire(history.word(), self.before, floor.seen, self.wire, read.timestamp, read.message_view)
    }

    pub(in crate::queues) open spec fn full(
        self, head: CellId, tail: int, capacity: Option<u64>, start: ThreadView, end: ThreadView,
    ) -> bool {
        &&& capacity matches Some(size)
        &&& self.observed.1.position + 2 * size as int == tail
        &&& self.read_at(head)
        &&& self.before.contains(start)
        &&& end.contains(self.observed.1.seen)
    }
}

pub(in crate::queues) tracked struct WriterLease {
    ghost flag: Loc,
    ghost stamp: nat,
    tracked progress: WriterState,
    tracked refusal: Option<SpscRefusal>,
}

impl WriterLease {
    pub(in crate::queues) closed spec fn progress(self) -> WriterState { self.progress }

    pub(in crate::queues) open spec fn writer_id(lease: Option<Self>) -> Option<Loc> {
        if lease.is_some() { Some(lease.unwrap().progress().writer().id()) } else { None }
    }

    pub(in crate::queues) closed spec fn matches(self, flag: Loc, stamp: nat) -> bool {
        self.flag == flag && self.stamp == stamp && self.progress().valid()
    }

    pub(in crate::queues) proof fn bind(flag: Loc, stamp: nat, tracked state: WriterState)
        -> (tracked lease: Self)
        requires state.valid(),
        ensures lease.matches(flag, stamp), lease.progress() == state,
    {
        Self::finish(flag, stamp, state, None)
    }

    pub(in crate::queues) closed spec fn refusal(self) -> Option<SpscRefusal> {
        self.refusal
    }

    pub(in crate::queues) proof fn finish(
        flag: Loc, stamp: nat, tracked state: WriterState, tracked refusal: Option<SpscRefusal>,
    ) -> (tracked lease: Self)
        requires state.valid(),
        ensures lease.matches(flag, stamp), lease.progress() == state, lease.refusal() == refusal,
    {
        Self { flag, stamp, progress: state, refusal }
    }

    pub(in crate::queues) proof fn valid_progress(&self, flag: Loc, stamp: nat)
        requires self.matches(flag, stamp),
        ensures self.progress().valid(),
    {}

    pub(in crate::queues) proof fn borrow_progress(tracked &self) -> (tracked progress: &WriterState)
        ensures *progress == self.progress(),
    {
        &self.progress
    }

    pub(in crate::queues) proof fn into_progress(
        tracked self, flag: Loc, stamp: nat,
    ) -> (tracked progress: WriterState)
        requires self.matches(flag, stamp),
        ensures progress == self.progress(), progress.valid(),
    {
        self.progress
    }

    pub(in crate::queues) proof fn park(
        tracked self, flag: Loc, stamp: nat, tracked view: ViewSeen,
    ) -> (tracked out: (ViewAt<WriterState>, ViewSeen))
        requires self.matches(flag, stamp), view@.contains(self.progress().required_view()),
        ensures
            out.0.value() == self.progress(), out.0.value().valid(),
            out.0.thread_view() == out.1@,
            out.1@.contains(view@),
            out.0.thread_view().contains(self.progress().required_view()),
    {
        let tracked (parked, seen) = ViewAt::new_incl(self.into_progress(flag, stamp), view);
        ThreadView::contains_trans(seen@, view@, self.progress().required_view());
        (parked, seen)
    }

    pub(in crate::queues) proof fn resume(
        flag: Loc, stamp: nat, tracked parked: ViewAt<WriterState>, tracked seen: ViewSeen,
    ) -> (tracked lease: Self)
        requires parked.value().valid(), seen@.contains(parked.thread_view()),
        ensures lease.matches(flag, stamp), lease.progress() == parked.value(),
            forall |other: nat| #[trigger] lease.matches(flag, other) ==> other == stamp,
    {
        Self::bind(flag, stamp, parked.into_inner(seen))
    }
}

} // verus!
