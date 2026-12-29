// verus: proven
//! Ending a chunk at one vacant slot and continuing in its successor.

use super::growth::Growing;
use super::{Chunk, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::borrow_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::exchange::{Exchange, Progress};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::{LinkPublication, StagedSuccessor};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::EntryRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::successor_activation;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::entry_markers::{ActiveClaim, MarkerInvariant, release};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::store_insert_history;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::ptr;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

/// Exclusive ownership of the vacant slot's payload cell and LINK word.
/// Earlier payloads may still be live in other slots of the chunk.
#[verifier::reject_recursive_types(T)]
#[allow(dead_code, reason = "the right erases from native Rust")]
pub(in crate::queues) tracked struct SlotRight<T, S: SlotStorage<T>> {
    pub phantom: core::marker::PhantomData<T>,
    pub tracked cell: S::LinkCell,
    pub tracked tag: AtomicPointsTo<S::MarkerWord>,
}

impl<T, S: SlotStorage<T>> SlotRight<T, S> {
    pub(in crate::queues) open spec fn link_test() -> spec_fn(S::MarkerWord) -> bool {
        |word| S::is_link(word)
    }

    /// The right is for the slot at `index` of `chunk`, whose LINK word holds the vacancy
    /// recorded at `stamp`, the latest write to that word.
    pub(in crate::queues) open spec fn vacant_at(self, chunk: Chunk<T, S>, index: int, stamp: nat) -> bool {
        &&& 0 <= index < chunk.slot_values().len()
        &&& S::link_cell_vacant(chunk.slot_values(), index as usize, self.cell)
        &&& self.tag.loc() == chunk.slot_values()[index].link_location()
        &&& self.tag.hist().is_max_timestamp(stamp)
        &&& self.tag.hist().get_value(stamp) == Some(S::link_vacancy())
    }
}

/// Extract the two permissions from a single slot's vacancy at the view that saw it.
pub(in crate::queues) proof fn slot_right<T, S: SlotStorage<T>>(
    chunk: Chunk<T, S>, index: usize, seen: ThreadView, tracked slot: S::VacantSlot,
) -> (tracked built: (SlotRight<T, S>, Ghost<nat>))
    requires
        index < chunk.slot_values().len(),
        S::slot_vacant(chunk.slot_values(), index, slot, seen),
    ensures
        built.0.vacant_at(chunk, index as int, built.1@),
        sees_latest(built.0.tag, seen, built.1@),
        seen.contains(built.0.tag.hist().thread_view(built.1@)),
        built.0.tag.covers_writes(built.1@, seen),
{
    let tracked (cell, tag, stamp) = S::slot_parts(chunk.slot_values(), index, slot, seen);
    (SlotRight { phantom: core::marker::PhantomData, cell, tag }, stamp)
}

/// A view that contains the one the right is seen under sees the same latest write.
pub(in crate::queues) proof fn slot_right_seen<M>(
    tag: AtomicPointsTo<M>, seen: ThreadView, view: ThreadView, stamp: nat,
)
    requires
        view.contains(seen), sees_latest(tag, seen, stamp), seen.contains(tag.hist().thread_view(stamp)),
    ensures
        sees_latest(tag, view, stamp), view.contains(tag.hist().thread_view(stamp)),
{
    tag.get_timestamp_monotonic(view, seen);
    ThreadView::contains_trans(view, seen, tag.hist().thread_view(stamp));
}

} // verus!

#[verus_verify]
impl<'a, T, S: SlotStorage<T>> Growing<'a, T, S> {
    /// Ends `prev` at the slot for `position` and continues in `next`.
    ///
    /// # Safety
    ///
    /// The caller must own that slot, which is free, and hold the vacant successor `next` exclusively.
    #[allow(
        dead_code,
        clippy::unused_unit,
        reason = "checked LINK publication path exercised by linked_handoff proof"
    )]
    #[verus_spec(
        with Tracked(prior): Tracked<&ChunkLease<T, S>>, Tracked(next_lease): Tracked<ChunkLease<T, S>>,
            Tracked(ready): Tracked<ViewSeen>, Tracked(successor): Tracked<&mut AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(entry): Tracked<Option<&EntryRight>>,
            Tracked(active): Tracked<Option<(&MarkerInvariant, ActiveClaim, OpenInvariantCredit)>>,
            Tracked(shared): Tracked<&Exchange<Chunk<T, S>, S::MarkerWord>>,
            Tracked(writer): Tracked<&mut Progress<Chunk<T, S>, S::MarkerWord>>,
            Tracked(cell): Tracked<&S::LinkCell>, Ghost(empty): Ghost<nat>, Ghost(vacant): Ghost<nat>
            -> linked: (Tracked<StagedSuccessor<T, S>>,
                Ghost<LinkPublication<Chunk<T, S>, S::MarkerWord>>,
                Ghost<AtomicPointsTo<S::MarkerWord>>)
        requires
            prior.binds(prev), self.target().backed_by(&prior.chunk_value()),
            old(view)@.contains(prior.initialized_at()),
            old(writer).id() == shared.constant().sender, old(writer)@.is_none(),
            shared.constant().link == SlotRight::<T, S>::link_test(),
            shared.constant().marker == (match active { Some((marker, _, _)) => Some(*marker), None => None }),
            (SlotRight::<T, S> { phantom: core::marker::PhantomData, cell: *cell, tag: shared.constant().prior })
                .vacant_at(prior.chunk_value(), self.target().slot_index(position), vacant),
            sees_latest(shared.constant().prior, old(view)@, vacant),
            old(view)@.contains(shared.constant().prior.hist().thread_view(vacant)),
            old(successor).loc() == prior.chunk_value().successor_location(),
            old(successor).hist().is_max_timestamp(empty),
            old(successor).hist().get_value(empty) == Some(ptr::null_mut::<Chunk<T, S>>()),
            old(successor).get_timestamp(old(view)@) matches Some(seen) && empty <= seen,
            next_lease.binds(next), next == next_lease.pointer(), next.addr() != 0,
            ready@ == next_lease.initialized_at(),
            entry matches Some(right) ==> {
                &&& right.valid()
                &&& !right.initial_entered() ==> active.is_some()
                &&& next_lease.chunk_value().entry_location() == right.activation().0
                &&& old(view)@.contains(right.reset_seen())
            },
            active matches Some((marker, claim, _)) ==> {
                &&& claim.of(*marker)
                &&& marker.constant().activation.0 == prior.chunk_value().entry_location()
                &&& marker.constant().head == self.target().head_counter().loc()
            },
        ensures
            final(writer).id() == shared.constant().sender, final(writer)@ == Some((linked.1@, linked.2@)),
            final(view)@.contains(old(view)@),
            linked.2@.loc() == shared.constant().prior.loc(),
            final(successor).loc() == old(successor).loc(),
            linked.0@.matches(*final(successor)),
            linked.0@.custody() == next_lease,
            linked.0@.write() == linked.1@.successor(),
            linked.0@.write().cell.loc() == old(successor).loc(),
            linked.0@.write().activation == successor_activation(entry),
            linked.1@.recorded_by(linked.2@),
            S::is_link(linked.1@.marker()),
            linked.1@.successor().slot
                == S::physical_cell(prior.chunk_value().slot_values()[self.target().slot_index(position)]),
            sees_latest(linked.2@, final(view)@, linked.1@.receipt().timestamp),
            vacant < linked.1@.receipt().timestamp,
            linked.1@.receipt().message_view.contains(old(view)@),
            linked.1@.receipt().message_view == final(view)@,
            linked.2@.writer_view(linked.1@.receipt().timestamp) == final(view)@,
            store_insert_history(shared.constant().prior, linked.2@, linked.1@.marker(),
                linked.1@.receipt().timestamp, linked.1@.receipt().message_view),
        opens_invariants any
    )]
    pub(in crate::queues::core) unsafe fn link(
        &self,
        prev: *mut Chunk<T, S>,
        next: *mut Chunk<T, S>,
        position: i64,
    ) {
        proof_decl! {
            let ghost before = view@;
            let tracked staged;
            let tracked staged_link;
            let ghost stored;
        }
        // SAFETY: The caller's lease matches the old chunk, which stays live through the link.
        let chunk =
            verus_exec_expr! { unsafe { borrow_raw(prev, Tracked(prior), Tracked(&*view)) } };
        {
            proof_with! { Tracked(&mut *successor), Tracked(&mut *view), Tracked(next_lease), Tracked(ready), Tracked(entry),
            Ghost(shared.constant().prior.loc()), Ghost(empty) => (Tracked(staged), Tracked(staged_link), Ghost(stored)) }
            // Published by the release store on the slot just below.
            chunk.successor().stage(next);
        }
        // SAFETY: The caller owns this slot of the old chunk's own ring layout.
        let slot_word = unsafe { self.core().slot_at(chunk, position) };
        proof_decl! { S::physical_is_link_word(*slot_word); }
        proof_decl! {
            let tracked claim = if active.is_some() {
                let tracked (marker, claim, credit) = active.tracked_unwrap();
                let tracked (held, seen) = ViewAt::new_incl(release(marker, claim, credit), *view);
                *view = seen;
                Some(held)
            } else {
                None
            };
            slot_right_seen(shared.constant().prior, before, view@, vacant);
        }
        // SAFETY: The caller owns this slot, which is vacant.
        #[allow(unused_variables, reason = "the receipts are read only by the proof")]
        let (published, written, _freed) = verus_exec_expr! { unsafe {
            slot_word.publish_linked::<Chunk<T, S>>(
                Tracked(shared), Tracked(writer), Tracked(claim), Tracked(&mut *view), Tracked(staged_link), Tracked(&*successor), Ghost(vacant),
            )
        } };
        proof_with! { |= (Tracked(staged), published, written) }
        ()
    }
}
