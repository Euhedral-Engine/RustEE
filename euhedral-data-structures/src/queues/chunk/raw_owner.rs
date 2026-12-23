// verus: proven
//! Owns a detached chunk until it returns to boxed storage.

#[allow(
    clippy::type_complexity,
    reason = "the audited conversion names each concrete allocation and view permission"
)]
mod native;

use super::{Chunk, SlotStorage, TaggedSlot};
use crate::box_lease::{self, BoxLease};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, LoadData, load_relaxed};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use std::sync::atomic::Ordering;
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;
use vstd::raw_ptr::ptr_ref;

verus! {

#[allow(dead_code, reason = "the allocation permissions exist only in proofs")]
pub(in crate::queues) tracked struct ChunkLease<T, S: SlotStorage<T> = TaggedSlot<T>> {
    tracked lease: BoxLease<Chunk<T, S>>,
    tracked points: PointsTo<Chunk<T, S>>,
}

impl<T, S: SlotStorage<T>> ChunkLease<T, S> {
    pub(in crate::queues) closed spec fn binds(&self, pointer: *mut Chunk<T, S>) -> bool {
        &&& pointer.addr() != 0
        &&& self.lease.pointer() == pointer
        &&& self.points.ptr() == pointer
        &&& self.points.is_init()
        &&& self.points.value() == self.lease.value()
    }

    pub(in crate::queues) closed spec fn pointer(&self) -> *mut Chunk<T, S> {
        self.lease.pointer()
    }

    pub(in crate::queues) closed spec fn chunk_value(&self) -> Chunk<T, S> { self.lease.value() }

    pub(in crate::queues) closed spec fn initialized_at(&self) -> ThreadView { self.lease.initialized_at() }

    pub(in crate::queues) closed spec fn allocation_identity(&self) -> BoxLease<Chunk<T, S>> {
        self.lease
    }

    pub(in crate::queues) proof fn binds_pointer(&self, pointer: *mut Chunk<T, S>)
        requires self.binds(pointer),
        ensures pointer == self.pointer(), pointer.addr() != 0,
    {}

    pub(in crate::queues::chunk) proof fn expose_allocation_identity(&self)
        ensures
            self.allocation_identity().pointer() == self.pointer(),
            self.allocation_identity().initialized_at() == self.initialized_at(),
            self.allocation_identity().value() == self.chunk_value(),
    {}
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) struct DetachedChunk<T, S: SlotStorage<T> = TaggedSlot<T>> {
    pointer: *mut Chunk<T, S>,
    #[allow(dead_code, reason = "the native owner stores its raw pointer and erases the custody")]
    custody: Tracked<ChunkLease<T, S>>,
}

impl<T, S: SlotStorage<T>> DetachedChunk<T, S> {
    #[verifier::type_invariant]
    closed spec fn valid(&self) -> bool { self.custody@.binds(self.pointer) }

    pub(in crate::queues) closed spec fn chunk_value(&self) -> Chunk<T, S> { self.custody@.chunk_value() }

    pub(in crate::queues) closed spec fn initialized_at(&self) -> ThreadView { self.custody@.initialized_at() }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> DetachedChunk<T, S> {
    #[inline]
    #[verus_spec(owner =>
        with -> ready: Tracked<ViewSeen>
        ensures owner.chunk_value() == *owned, owner.initialized_at() == ready@@,
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn from_box(owned: Box<Chunk<T, S>>) -> Self {
        let (pointer, _lease, _points, _ready) = native::expose(owned);
        proof_decl! {
            let tracked custody = ChunkLease { lease: _lease.get(), points: _points.get() };
        }
        let custody = verus_exec_expr! { Tracked(custody) };
        proof_with! { |= _ready }
        Self { pointer, custody }
    }

    #[inline(always)]
    #[verus_spec(pointer =>
        with -> custody: Tracked<ChunkLease<T, S>>
        ensures
            pointer.addr() != 0,
            custody@.pointer() == pointer,
            custody@.binds(pointer),
            custody@.chunk_value() == self.chunk_value(),
            custody@.initialized_at() == self.initialized_at(),
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) fn into_raw_parts(self) -> *mut Chunk<T, S> {
        proof! { use_type_invariant(&self); }
        let Self {
            pointer,
            custody: _custody,
        } = self;
        proof_with! { |= _custody }
        pointer
    }

    #[inline(always)]
    #[verus_spec(chunk =>
        with Tracked(view): Tracked<&ViewSeen>
        requires view@.contains(self.initialized_at()),
        ensures *chunk == self.chunk_value(),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        reason = "the detached owner is exercised by the recovery controls"
    )]
    pub(super) fn borrow(&self) -> &Chunk<T, S> {
        proof! { use_type_invariant(self); }
        verus_exec_expr! { ptr_ref(self.pointer, Tracked(&self.custody.borrow().points)) }
    }

    #[inline]
    #[verus_spec(owned =>
        with Tracked(view): Tracked<ViewSeen>
        requires view@.contains(self.initialized_at()),
        ensures *owned == self.chunk_value(),
        opens_invariants none
        no_unwind
    )]
    #[allow(
        dead_code,
        reason = "the detached owner is exercised by the recovery controls"
    )]
    pub(super) fn recover(self) -> Box<Chunk<T, S>> {
        proof! { use_type_invariant(&self); }
        // SAFETY: Consuming the native owner ends shared borrows and transfers the exact allocation.
        verus_exec_expr! { unsafe { recover_raw(self.pointer, self.custody, Tracked(view)) } }
    }
}

verus! {

/// Borrows the allocation identified by an already-observed live pointer.
///
/// # Safety
/// The pointer must retain its original provenance, and initialization must happen before the
/// borrow. The allocation must remain owned and the shared reference valid throughout the loan.
#[inline(always)]
pub(in crate::queues) unsafe fn borrow_raw<'a, T, S: SlotStorage<T>>(
    pointer: *mut Chunk<T, S>, Tracked(custody): Tracked<&'a ChunkLease<T, S>>,
    Tracked(view): Tracked<&ViewSeen>,
) -> (chunk: &'a Chunk<T, S>)
    requires custody.binds(pointer), view@.contains(custody.initialized_at()),
    ensures *chunk == custody.chunk_value(),
    opens_invariants none
    no_unwind
{
    ptr_ref(pointer, Tracked(&custody.points))
}

/// Restores the uniquely owned box after all readers have finished.
///
/// # Safety
///
/// The pointer must still own the exact initialized allocation from the matching
/// conversion, with its original provenance. All references and concurrent
/// accesses must have ended, and initialization and earlier access must happen
/// before recovery.
#[inline(always)]
pub(in crate::queues) unsafe fn recover_raw<T, S: SlotStorage<T>>(
    pointer: *mut Chunk<T, S>, Tracked(custody): Tracked<ChunkLease<T, S>>,
    Tracked(view): Tracked<ViewSeen>,
) -> (owned: Box<Chunk<T, S>>)
    requires custody.binds(pointer), view@.contains(custody.initialized_at()),
    ensures *owned == custody.chunk_value(),
    opens_invariants none
    no_unwind
{
    let tracked ChunkLease { lease, points: _ } = custody;
    unsafe { box_lease::into_box(pointer, Tracked(lease), Tracked(view)) }
}

} // verus!

/// Recovers one retired allocation and reads its recorded successor.
///
/// # Safety
///
/// The caller must hold the exact live allocation and exclusive ownership of
/// its destruction. All shared borrows and earlier accesses must have ended
/// and be ordered before this call.
#[inline(always)]
#[verus_verify]
#[verus_spec(result =>
    with Tracked(custody): Tracked<ChunkLease<T, S>>,
        Tracked(next): Tracked<&AtomicPointsTo<*mut Chunk<T, S>>>,
        Tracked(view): Tracked<&mut ViewSeen> -> read: Ghost<LoadData>
    requires
        custody.binds(pointer),
        old(view)@.contains(custody.initialized_at()),
        next.loc() == custody.chunk_value().successor_location(),
    ensures
        *result.0 == custody.chunk_value(),
        read@.order == Ordering::Relaxed,
        load_relaxed(*next, old(view)@, final(view)@, result.1, read@.timestamp, read@.message_view),
    opens_invariants none
    no_unwind
)]
pub(in crate::queues) unsafe fn reclaim_chunk<T, S: SlotStorage<T>>(
    pointer: *mut Chunk<T, S>,
) -> (Box<Chunk<T, S>>, *mut Chunk<T, S>) {
    // SAFETY: The caller transfers the still-owned allocation for this exact pointer.
    let boxed =
        verus_exec_expr! { unsafe { recover_raw(pointer, Tracked(custody), Tracked(*view)) } };
    proof_decl! { let ghost read; }
    let successor = {
        proof_with! { Tracked(next), Tracked(view) => Ghost(read) }
        boxed.successor().load(Ordering::Relaxed)
    };
    proof_with! { |= Ghost(read) }
    (boxed, successor)
}

#[cfg(test)]
#[path = "../../../tests/unit/queues/chunk/raw_owner.rs"]
mod tests;
