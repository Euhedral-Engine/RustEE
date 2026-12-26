// verus: proven
//! Constructor custody for the first chunk and its two cursors.

use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::{Chunk, SlotStorage};
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use std::ptr;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::cell::pcell::PointsTo;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

#[allow(dead_code, reason = "the allocation and cursor rights exist only in proofs")]
pub(in crate::queues) tracked struct InitialChunk<T, S: SlotStorage<T>> {
    tracked allocation: ChunkLease<T, S>,
    tracked visible: ViewSeen,
    tracked next: AtomicPointsTo<*mut Chunk<T, S>>,
    ghost next_stamp: nat,
    tracked next_view: ViewSeen,
    tracked head: PointsTo<*mut Chunk<T, S>>,
    tracked tail: AtomicPointsTo<*mut Chunk<T, S>>,
    ghost tail_stamp: nat,
    tracked tail_view: ViewSeen,
}

impl<T, S: SlotStorage<T>> InitialChunk<T, S> {
    pub(super) closed spec fn binds(
        &self, head: CellId, tail: CellId, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    ) -> bool {
        &&& self.allocation.binds(pointer)
        &&& self.visible@.contains(self.allocation.initialized_at())
        &&& self.next.loc() == self.allocation.chunk_value().successor_location()
        &&& self.next.hist().is_singleton(self.next_stamp, (ptr::null_mut::<Chunk<T, S>>(), self.next_view@))
        &&& self.next.get_timestamp(self.next_view@) == Some(self.next_stamp)
        &&& self.allocation.chunk_value().slot_values() == slots
        &&& self.allocation.chunk_value().terminal_empty()
        &&& self.allocation.chunk_value().recycle_view().is_none()
        &&& self.head.id() == head
        &&& *self.head.value() == pointer
        &&& self.tail.loc() == tail
        &&& self.tail.hist().is_singleton(self.tail_stamp, (pointer, self.tail_view@))
        &&& self.tail.get_timestamp(self.tail_view@) == Some(self.tail_stamp)
    }

    pub(super) closed spec fn pointer(&self) -> *mut Chunk<T, S> { *self.head.value() }

    pub(in crate::queues) closed spec fn head_cell(&self) -> CellId { self.head.id() }

    pub(super) proof fn bound_head(
        &self, head: CellId, tail: CellId, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    )
        requires self.binds(head, tail, pointer, slots),
        ensures self.head_cell() == head,
    {}

    /// Two custodies held at once belong to different queues.
    pub(in crate::queues) proof fn distinct_head(tracked &mut self, tracked other: &Self)
        ensures
            *final(self) == *old(self),
            final(self).head_cell() != other.head_cell(),
    {
        self.head.is_exclusive(&other.head);
    }

    pub(super) proof fn bound_pointer(
        &self, head: CellId, tail: CellId, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    )
        requires self.binds(head, tail, pointer, slots),
        ensures self.pointer() == pointer,
    {}

    pub(in crate::queues) closed spec fn entry_location(&self) -> CellId {
        self.allocation.chunk_value().entry_location()
    }

    pub(super) closed spec fn seen(&self) -> ThreadView { self.visible@ }

    pub(super) closed spec fn lease(&self) -> ChunkLease<T, S> { self.allocation }

    pub(super) closed spec fn tail_word(&self) -> AtomicPointsTo<*mut Chunk<T, S>> { self.tail }

    pub(super) closed spec fn tail_stamp(&self) -> nat { self.tail_stamp }

    pub(super) closed spec fn tail_view(&self) -> ThreadView { self.tail_view@ }

    pub(super) proof fn tail_view_copy(tracked &self) -> (tracked view: ViewSeen)
        ensures view@ == self.tail_view(),
    {
        self.tail_view
    }

    pub(super) proof fn expose_binds(
        &self, head: CellId, tail: CellId, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    )
        requires self.binds(head, tail, pointer, slots),
        ensures
            self.lease().binds(pointer),
            self.lease().chunk_value().slot_values() == slots,
            self.seen().contains(self.lease().initialized_at()),
            self.tail_word().loc() == tail,
            self.tail_word().hist().is_singleton(self.tail_stamp(), (pointer, self.tail_view())),
            self.tail_word().get_timestamp(self.tail_view()) == Some(self.tail_stamp()),
    {}

    pub(super) proof fn lease_ref<'a>(tracked &'a self) -> (tracked out: &'a ChunkLease<T, S>)
        ensures *out == self.lease(),
    {
        &self.allocation
    }

    pub(super) proof fn tail_word_ref<'a>(tracked &'a self) -> (tracked out: &'a AtomicPointsTo<*mut Chunk<T, S>>)
        ensures *out == self.tail_word(),
    {
        &self.tail
    }

    pub(super) proof fn tail_loan_full<'a>(
        tracked &'a self, head: CellId, tail: CellId, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    ) -> (tracked out: (&'a ChunkLease<T, S>, &'a AtomicPointsTo<*mut Chunk<T, S>>, &'a ViewSeen, Ghost<nat>))
        requires self.binds(head, tail, pointer, slots),
        ensures
            *out.0 == self.lease(), *out.1 == self.tail_word(), out.2@ == self.tail_view(), out.3@ == self.tail_stamp(),
            out.0.binds(pointer), out.0.chunk_value().slot_values() == slots,
            self.seen().contains(out.0.initialized_at()), out.1.loc() == tail,
            out.1.hist().is_singleton(out.3@, (pointer, out.2@)),
            out.1.get_timestamp(out.2@) == Some(out.3@),
    {
        (&self.allocation, &self.tail, &self.tail_view, Ghost(self.tail_stamp))
    }

    pub(super) proof fn head_loan<'a>(
        tracked &'a self, head: CellId, tail: CellId, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    ) -> (tracked out: (&'a ChunkLease<T, S>, &'a PointsTo<*mut Chunk<T, S>>))
        requires self.binds(head, tail, pointer, slots),
        ensures
            *out.0 == self.lease(),
            out.0.binds(pointer), out.0.chunk_value().slot_values() == slots,
            self.seen().contains(out.0.initialized_at()),
            out.1.id() == head, *out.1.value() == pointer,
    {
        (&self.allocation, &self.head)
    }

    pub(super) proof fn tail_loan<'a>(
        tracked &'a self, head: CellId, tail: CellId, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    ) -> (tracked out: (&'a ChunkLease<T, S>, &'a AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>))
        requires self.binds(head, tail, pointer, slots),
        ensures
            out.0.binds(pointer), out.0.chunk_value().slot_values() == slots,
            self.seen().contains(out.0.initialized_at()), out.1.loc() == tail,
            out.1.hist().contains_timestamp(out.2@), out.1.hist().value(out.2@) == pointer,
            forall |stamp: nat| #[trigger] out.1.hist().contains_timestamp(stamp) ==> stamp == out.2@,
    {
        assert forall |stamp: nat| #[trigger] self.tail.hist().contains_timestamp(stamp)
            implies stamp == self.tail_stamp by {};
        (&self.allocation, &self.tail, Ghost(self.tail_stamp))
    }

    /// Move each cursor and the sole allocation lease into the growing queue's protocol.
    pub(super) proof fn into_cursors(
        tracked self, head: CellId, tail: CellId, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    ) -> (tracked out: (
        ChunkLease<T, S>, ViewSeen, PointsTo<*mut Chunk<T, S>>,
        AtomicPointsTo<*mut Chunk<T, S>>, ViewSeen, Ghost<nat>,
        AtomicPointsTo<*mut Chunk<T, S>>, ViewSeen, Ghost<nat>,
    ))
        requires self.binds(head, tail, pointer, slots),
        ensures
            out.0.binds(pointer), out.0.chunk_value().slot_values() == slots,
            out.0.chunk_value().entry_location() == self.entry_location(),
            out.0.chunk_value().terminal_empty(),
            out.0.chunk_value().recycle_view().is_none(),
            out.1@.contains(out.0.initialized_at()),
            out.2.id() == head, *out.2.value() == pointer,
            out.3.loc() == tail, out.3.hist().is_singleton(out.5@, (pointer, out.4@)),
            out.3.get_timestamp(out.4@) == Some(out.5@),
            out.6.loc() == out.0.chunk_value().successor_location(),
            out.6.hist().is_singleton(out.8@, (ptr::null_mut::<Chunk<T, S>>(), out.7@)),
            out.6.get_timestamp(out.7@) == Some(out.8@),
    {
        (self.allocation, self.visible, self.head, self.tail, self.tail_view, Ghost(self.tail_stamp),
            self.next, self.next_view, Ghost(self.next_stamp))
    }

    pub(super) proof fn into_retirement(
        tracked self, head: CellId, tail: CellId, pointer: *mut Chunk<T, S>, slots: Seq<S>,
    ) -> (tracked out: (ChunkLease<T, S>, PointsTo<*mut Chunk<T, S>>, AtomicPointsTo<*mut Chunk<T, S>>))
        requires self.binds(head, tail, pointer, slots),
        ensures
            out.0.binds(pointer), out.0.chunk_value().slot_values() == slots,
            out.0.chunk_value().terminal_empty(),
            self.seen().contains(out.0.initialized_at()),
            out.1.id() == head, *out.1.value() == pointer,
            out.2.loc() == out.0.chunk_value().successor_location(),
            forall |stamp: nat| #[trigger] out.2.hist().contains_timestamp(stamp)
                ==> out.2.hist().value(stamp) == ptr::null_mut::<Chunk<T, S>>(),
    {
        assert forall |stamp: nat| #[trigger] self.next.hist().contains_timestamp(stamp)
            implies self.next.hist().value(stamp) == ptr::null_mut::<Chunk<T, S>>() by {
            broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
            assert(stamp == self.next_stamp);
        };
        (self.allocation, self.head, self.next)
    }

    pub(super) proof fn new(
        tracked allocation: ChunkLease<T, S>,
        tracked visible: ViewSeen,
        tracked next: AtomicPointsTo<*mut Chunk<T, S>>,
        next_stamp: nat, tracked next_view: ViewSeen,
        tracked head: PointsTo<*mut Chunk<T, S>>,
        tracked tail: AtomicPointsTo<*mut Chunk<T, S>>,
        tail_stamp: nat, tracked tail_view: ViewSeen,
    ) -> (tracked initial: Self)
        requires
            allocation.binds(allocation.pointer()),
            allocation.chunk_value().terminal_empty(),
            allocation.chunk_value().recycle_view().is_none(),
            visible@.contains(allocation.initialized_at()),
            next.loc() == allocation.chunk_value().successor_location(),
            next.hist().is_singleton(next_stamp, (ptr::null_mut::<Chunk<T, S>>(), next_view@)),
            next.get_timestamp(next_view@) == Some(next_stamp),
            *head.value() == allocation.pointer(),
            tail.hist().is_singleton(tail_stamp, (allocation.pointer(), tail_view@)),
            tail.get_timestamp(tail_view@) == Some(tail_stamp),
        ensures
            initial.binds(head.id(), tail.loc(), allocation.pointer(),
                allocation.chunk_value().slot_values()),
            initial.seen() == visible@,
            initial.entry_location() == allocation.chunk_value().entry_location(),
    {
        Self { allocation, visible, next, next_stamp, next_view, head, tail, tail_stamp, tail_view }
    }
}

/// Exclusive ghost identity minted once per Core allocation to distinguish queue instances.
#[allow(dead_code, reason = "only partition uniqueness proofs inspect this identity")]
pub(in crate::queues) tracked struct CoreIdentity {
    tracked auth: GhostVarAuth<bool>,
    tracked var: GhostVar<bool>,
}

impl CoreIdentity {
    pub(in crate::queues) closed spec fn valid(&self) -> bool {
        self.auth.id() == self.var.id() && !self.auth@ && !self.var@
    }

    pub(in crate::queues) closed spec fn id(&self) -> Loc {
        self.auth.id()
    }

    pub(in crate::queues) proof fn new() -> (tracked identity: Self)
        ensures identity.valid(),
    {
        let tracked (auth, var) = GhostVarAuth::new(false);
        Self { auth, var }
    }

    /// Two valid core identities held simultaneously belong to distinct queues.
    pub(in crate::queues) proof fn distinct(tracked &mut self, tracked other: &Self)
        requires old(self).valid(), other.valid(),
        ensures
            *final(self) == *old(self),
            final(self).id() != other.id(),
    {
        if self.auth.id() == other.auth.id() {
            self.auth.update(&mut self.var, true);
            self.auth.agree(&other.var);
            assert(false);
        }
    }
}

} // verus!
