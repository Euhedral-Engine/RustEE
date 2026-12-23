// verus: proven
//! Ending a chunk at one vacant slot and continuing in its successor.

use super::growth::Growing;
use super::{Chunk, SlotStorage};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::borrow_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::{LinkHandoff, LinkPublication, StagedSuccessor};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::EntryRight;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_access::successor_activation;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::entry_markers::{ActiveClaim, MarkerInvariant, ReleasedClaim, release};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::store_insert_history;
use euhedral_weak_memory::thread_view::ViewAt;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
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

/// One predecessor claim sealed to the view and receipt of the LINK store.
#[allow(dead_code, reason = "the marker claim erases from native Rust")]
pub(in crate::queues) tracked struct LinkedClaim<C, P> {
    held: ViewAt<C>,
    source: Ghost<P>,
}

pub(in crate::queues) closed spec fn claim_for<T, A>(
    linked: LinkedClaim<ReleasedClaim, LinkPublication<T, A>>, marker: MarkerInvariant, publication: LinkPublication<T, A>,
) -> bool {
    &&& linked.source@ == publication
    &&& linked.held.value().of(marker)
    &&& publication.receipt().message_view.contains(linked.held.thread_view())
}

/// Repeated reads of LINK can recover the claim only once.
pub(in crate::queues) proof fn acquire_claim<T, A>(
    tracked linked: LinkedClaim<ReleasedClaim, LinkPublication<T, A>>, tracked marker: &MarkerInvariant,
    tracked publication: &LinkPublication<T, A>, tracked link: &LinkHandoff<T>, tracked seen: ViewSeen,
) -> (tracked claim: ReleasedClaim)
    requires claim_for(linked, *marker, *publication), link.acquired_from(publication, seen@),
    ensures claim.of(*marker),
{
    ThreadView::contains_trans(seen@, publication.receipt().message_view, linked.held.thread_view());
    linked.held.into_inner(seen)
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
        clippy::unused_unit,
        reason = "the proof returns the staged and published receipts"
    )]
    #[verus_spec(
        with Tracked(prior): Tracked<&ChunkLease<T, S>>, Tracked(next_lease): Tracked<ChunkLease<T, S>>,
            Tracked(ready): Tracked<ViewSeen>, Tracked(successor): Tracked<&mut AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(entry): Tracked<Option<&EntryRight>>,
            Tracked(active): Tracked<Option<(&MarkerInvariant, ActiveClaim, OpenInvariantCredit)>>,
            Tracked(slot): Tracked<&mut SlotRight<T, S>>, Ghost(empty): Ghost<nat>, Ghost(vacant): Ghost<nat>
            -> linked: (Tracked<StagedSuccessor<T, S>>,
                Tracked<LinkPublication<Chunk<T, S>, S::MarkerWord>>,
                Tracked<Option<LinkedClaim<ReleasedClaim, LinkPublication<Chunk<T, S>, S::MarkerWord>>>>)
        requires
            prior.binds(prev), self.target().backed_by(&prior.chunk_value()),
            old(view)@.contains(prior.initialized_at()),
            old(slot).vacant_at(prior.chunk_value(), self.target().slot_index(position), vacant),
            sees_latest(old(slot).tag, old(view)@, vacant),
            old(view)@.contains(old(slot).tag.hist().thread_view(vacant)),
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
            linked.2@.is_some() == active.is_some(),
            active matches Some((marker, _, _)) ==> claim_for(linked.2@.unwrap(), *marker, linked.1@),
            final(view)@.contains(old(view)@),
            final(slot).cell == old(slot).cell,
            final(slot).tag.loc() == old(slot).tag.loc(),
            final(successor).loc() == old(successor).loc(),
            linked.0@.matches(*final(successor)),
            linked.0@.custody() == next_lease,
            linked.0@.write() == linked.1@.successor(),
            linked.0@.write().activation == successor_activation(entry),
            linked.1@.recorded_by(final(slot).tag),
            S::is_link(linked.1@.marker()),
            linked.1@.successor().slot
                == S::physical_cell(prior.chunk_value().slot_values()[self.target().slot_index(position)]),
            sees_latest(final(slot).tag, final(view)@, linked.1@.receipt().timestamp),
            vacant < linked.1@.receipt().timestamp,
            linked.1@.receipt().message_view.contains(old(view)@),
            store_insert_history(old(slot).tag, final(slot).tag, linked.1@.marker(),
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
            Ghost(slot.tag.loc()), Ghost(empty) => (Tracked(staged), Tracked(staged_link), Ghost(stored)) }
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
            slot_right_seen(slot.tag, before, view@, vacant);
        }
        // SAFETY: The caller owns this slot, which is vacant.
        #[allow(unused_variables, reason = "the receipts are read only by the proof")]
        let (published, _freed) = verus_exec_expr! { unsafe {
            slot_word.publish_linked::<Chunk<T, S>>(
                Tracked(&mut slot.tag), Tracked(&mut *view), Tracked(staged_link), Tracked(&*successor), Ghost(vacant),
            )
        } };
        proof_decl! {
            let tracked publication = published.get();
            let tracked linked = if claim.is_some() {
                Some(LinkedClaim { held: claim.tracked_unwrap(), source: Ghost(publication) })
            } else {
                None
            };
        }
        proof_with! { |= (Tracked(staged), Tracked(publication), Tracked(linked)) }
        ()
    }
}
