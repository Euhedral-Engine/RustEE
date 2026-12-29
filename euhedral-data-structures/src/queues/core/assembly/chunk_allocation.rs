// verus: proven
//! The chunk a growing queue links next: a retired one proved vacant, or a fresh one.

use super::growth::Growing;
use super::{Chunk, SlotStorage};
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::raw_owner::DetachedChunk;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::vacancy::{
    VacantChunk, entry_changed, later_vacancy, live_accepts, live_required_view, vacant_chunk,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::ProducerTickets;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::entry_markers::{ActiveClaim, MarkerInvariant, distinct};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;

#[verus_verify]
impl<'a, T, S: SlotStorage<T>> Growing<'a, T, S> {
    /// A chunk to link after the current one, with the proof that every slot is vacant.
    ///
    /// A single-producer queue (`!CONSUMER_ENTERED`) resets the entry marker of a reused chunk for the
    /// producer's tickets. The active marker is in its chunk's shared invariant, because the consumer stores to
    /// it; the call opens that invariant once and compares it with the candidate marker, which is exclusively
    /// in the packet, so the two words differ. The producer's claim is only borrowed. A multi-producer queue
    /// keeps every marker entered and only moves its start.
    #[verus_spec(pointer =>
        with Tracked(ring): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(take): Tracked<&mut SideRight>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(tickets): Tracked<&mut Option<ProducerTickets>>,
            Tracked(active): Tracked<Option<(&MarkerInvariant, &ActiveClaim, OpenInvariantCredit)>>,
            Ghost(start): Ghost<int>
            -> allocated: (Tracked<ChunkLease<T, S>>, Tracked<VacantChunk<T, S>>)
        requires
            self.target().growing_recycler().ring_matches(*ring),
            ring.constant().accepts
                == live_accepts::<T, S>(CONSUMER_ENTERED, self.target().ring_layout().slots(), self.target().head_counter().loc()),
            ring.constant().required_view == live_required_view::<T, S>(),
            old(take).id() == ring.constant().head_owner, !old(take)@.pending,
            old(view)@.contains(old(take)@.view),
            CONSUMER_ENTERED ==> old(tickets).is_none(),
            !CONSUMER_ENTERED ==> {
                &&& old(tickets).is_some()
                &&& old(tickets).unwrap().ready_to_stage(start)
                &&& old(tickets).unwrap().visible(old(view)@)
                &&& old(tickets).unwrap().positions().head == self.target().head_counter().loc()
                &&& active matches Some((marker, claim, _))
                &&& claim.of(*marker)
                &&& marker.constant().activation == old(tickets).unwrap().active()
            },
        ensures
            pointer.addr() != 0,
            allocated.0@.binds(pointer),
            allocated.0@.chunk_value().slot_values().len() == self.target().ring_layout().slots(),
            allocated.0@.chunk_value().terminal_empty(),
            allocated.0@.chunk_value().recycle_view().is_none(),
            final(view)@.contains(allocated.0@.initialized_at()),
            final(view)@.contains(old(view)@),
            final(view)@.contains(final(take)@.view),
            final(take).id() == old(take).id(), !final(take)@.pending,
            vacant_chunk(allocated.0@.chunk_value(), allocated.1@, final(view)@),
            allocated.1@.3.initial_entered() == CONSUMER_ENTERED,
            allocated.1@.3.entry().is_none(),
            allocated.1@.3.start() == start,
            if CONSUMER_ENTERED {
                &&& *final(tickets) == *old(tickets)
                &&& (allocated.1@.3.owner() is None
                    || allocated.1@.3.owner() == Some(self.target().head_counter().loc()))
            } else {
                &&& allocated.1@.3.word().loc() != old(tickets).unwrap().active().0
                &&& final(tickets).is_some()
                &&& final(tickets).unwrap().staged(old(tickets).unwrap(), allocated.1@.3.activation())
                &&& allocated.1@.3.owner() == Some(old(tickets).unwrap().positions().head)
            },
    )]
    pub(in crate::queues::core) fn allocate_chunk<const CONSUMER_ENTERED: bool>(
        &self,
    ) -> *mut Chunk<T, S> {
        let core = self.core();
        proof_decl! {
            let ghost len = core.ring_layout().slots();
            let ghost head = core.head_counter().loc();
            let ghost before = view@;
            let ghost transfer;
            let tracked mut packet;
            let tracked fresh_view;
            core.expose_growing_recycler();
        }
        let popped = {
            proof_with! { Tracked(ring), Tracked(&mut *take), Tracked(&mut *view), Ghost(CONSUMER_ENTERED), Ghost(len), Ghost(head) => Ghost(transfer) }
            padded_get(&core.shared).pool.pop()
        };
        proof_decl! {
            let ghost after_pop = view@;
            ThreadView::contains_refl(after_pop);
        }
        #[allow(
            clippy::unnecessary_unwrap,
            reason = "moving the payload out with `if let` leaves a resolved-value assumption in the proof log"
        )]
        let chunk = if popped.is_some() {
            let mut chunk = popped.unwrap();
            {
                proof_with! { Tracked(&*view), Ghost(CONSUMER_ENTERED), Ghost(len), Ghost(head) => Tracked(packet) }
                chunk.recover_vacancy();
            }
            proof_decl! {
                let ghost popped_lease = transfer.unwrap().1.lease;
                assert(popped_lease.value().holds_vacancy(packet));
                assert(chunk.same_cells(&popped_lease.value()));
            }
            if !CONSUMER_ENTERED {
                proof_decl! {
                    let tracked live = tickets.tracked_borrow_mut();
                    live.visible_later(before, view@);
                    let tracked (marker, claim, credit) = active.tracked_unwrap();
                    distinct(marker, claim, &mut packet.3, credit);
                    assert(packet.3.word().loc() == chunk.entry_location());
                    let ghost prior = packet;
                    let ghost prior_view = view@;
                    let ghost write;
                }
                {
                    proof_with! { Tracked(&mut packet.3), Tracked(&mut *view), Tracked(&mut *live), Ghost(start) => Ghost(write) }
                    chunk.entry_marker().reset();
                }
                proof_decl! {
                    ThreadView::contains_strict_contains(view@, prior_view);
                    ThreadView::contains_refl(view@);
                    entry_changed(*chunk, prior, packet.3, prior_view, view@);
                }
            }
            proof_decl! {
                if CONSUMER_ENTERED {
                    let ghost prior = packet;
                    packet.3.restart(start);
                    entry_changed(*chunk, prior, packet.3, view@, view@);
                }
            }
            chunk
        } else {
            padded_get(&core.shared)
                .chunks_allocated
                .fetch_add(1, Ordering::Relaxed);
            let fresh = {
                proof_with! { Tracked(&mut *tickets), Ghost(start) => (Tracked(packet), Tracked(fresh_view)) }
                Chunk::with_consumer_entry(core.ring_config().len(), CONSUMER_ENTERED)
            };
            proof_decl! {
                if !CONSUMER_ENTERED {
                    let tracked (marker, claim, credit) = active.tracked_unwrap();
                    distinct(marker, claim, &mut packet.3, credit);
                }
                ThreadView::join_contains(view@, fresh_view@);
                later_vacancy(*fresh, packet, fresh_view@, view@.join(fresh_view@));
                *view = view.join(fresh_view);
            }
            fresh
        };
        proof_decl! {
            let ghost mid = view@;
            let tracked ready;
            let tracked lease;
        }
        let owner = {
            proof_with! { => Tracked(ready) }
            DetachedChunk::from_box(chunk)
        };
        let pointer = {
            proof_with! { => Tracked(lease) }
            owner.into_raw_parts()
        };
        proof_decl! {
            ThreadView::join_contains(view@, ready@);
            later_vacancy(lease.chunk_value(), packet, view@, view@.join(ready@));
            *view = view.join(ready);
            ThreadView::contains_trans(view@, mid, after_pop);
            ThreadView::contains_trans(view@, after_pop, before);
            ThreadView::contains_trans(view@, after_pop, take@.view);
        }
        proof_with! { |= (Tracked(lease), Tracked(packet)) }
        pointer
    }
}
