// verus: proven
//! A frozen MP tail reopens only after publishing its staged successor.

#[cfg(verus_keep_ghost)]
use super::chunk_link::{SlotRight, slot_right_seen};
use super::growth::Growing;
use super::{Chunk, SlotStorage};
use crate::atomics::padding::padded_get;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::raw_owner::ChunkLease;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::exchange::{Exchange, Progress, writer_publication};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::successor::verus::{LinkPublication, StagedSuccessor};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::vacancy::{
    VacantChunk, later_vacancy, live_accepts, live_required_view, vacant_chunk,
};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{INCREMENT, RESIZING};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::{
    ChunkGenerations, HeadRight, MpEpochHistory, MpTailHistory, ResizeClaim, TicketEvidence,
    producer_state, state_later,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, update_success,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::ptr;
#[cfg(verus_keep_ghost)]
use std::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::invariant::OpenInvariantCredit;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::wrapping::i64_specs::wrapping_add;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
impl<'a, T, S: SlotStorage<T>> Growing<'a, T, S> {
    /// Installs a new tail chunk after the caller sets the resizing flag for `tail`.
    ///
    /// # Safety
    ///
    /// The caller owns the freeze and the vacant LINK slot on its live predecessor.
    #[cold]
    #[inline(never)]
    #[verus_spec(next =>
        with Tracked(claim): Tracked<ResizeClaim>,
            Tracked(counter): Tracked<&mut AtomicPointsTo<i64>>, Tracked(progress): Tracked<&mut MpTailHistory>,
            Tracked(epoch): Tracked<&mut AtomicPointsTo<i64>>, Tracked(epochs): Tracked<&mut MpEpochHistory>,
            Tracked(head): Tracked<&HeadRight>, Ghost(head_read): Ghost<TicketEvidence>,
            Tracked(ledger): Tracked<&mut ChunkGenerations<T, S>>,
            Tracked(chunk): Tracked<&mut AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen>, Tracked(ring): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(take): Tracked<&mut SideRight>, Tracked(prior): Tracked<&ChunkLease<T, S>>,
            Tracked(successor): Tracked<&mut AtomicPointsTo<*mut Chunk<T, S>>>,
            Tracked(shared): Tracked<&Exchange<Chunk<T, S>, S::MarkerWord>>,
            Tracked(writer): Tracked<&mut Progress<Chunk<T, S>, S::MarkerWord>>,
            Tracked(cell): Tracked<&S::LinkCell>, Tracked(credit): Tracked<OpenInvariantCredit>,
            Ghost(empty): Ghost<nat>, Ghost(vacant): Ghost<nat>
            -> linked: (Tracked<StagedSuccessor<T, S>>, Tracked<VacantChunk<T, S>>,
                Ghost<LinkPublication<Chunk<T, S>, S::MarkerWord>>, Ghost<UpdateData>)
        requires
            old(counter).loc() == self.target().tail_counter().loc(),
            old(epoch).loc() == self.target().epoch_counter().loc(),
            head.word().loc() == self.target().head_counter().loc(),
            old(chunk).loc() == self.target().tail_chunk_loc(),
            claim.head() == head.word().loc(), claim.sample().epoch == old(epoch).loc(),
            claim.frozen(*old(counter), old(view)@),
            claim.installed().is_none(), claim.linked().is_none(),
            claim.sample().ticket == tail, tail & RESIZING == 0,
            claim.sample().window == self.target().configuration().credit_window(),
            2 <= claim.sample().window, claim.sample().window % 2 == 0,
            claim.sample().logical_tail % 2 == 0, represents(tail, claim.sample().logical_tail),
            producer_state(*old(progress), *old(counter), *old(epochs), *old(epoch), *head,
                claim.sample().window as int, old(view)@),
            old(progress).tip() == claim.freeze().load_timestamp + 1,
            old(progress).positions()[old(progress).tip()] == claim.sample().logical_tail + RESIZING,
            old(epochs).sees_install(*old(epoch), old(view)@),
            old(epochs).positions()[claim.sample().epoch_stamp] == claim.sample().logical_tail,
            old(epoch).hist().get_value(claim.sample().epoch_stamp) == Some(tail),
            old(epoch).get_timestamp(old(view)@) matches Some(seen) && claim.sample().epoch_stamp <= seen,
            head_read.recorded(head.word(), old(view)@),
            head.positions().contains_key(head_read.observation().stamp),
            claim.sample().logical_tail + claim.sample().window
                - head.positions()[head_read.observation().stamp] < TICKET_PERIOD,
            old(ledger).valid(*old(chunk), *old(counter)), old(ledger).staged().is_none(),
            old(ledger).tip() == old(progress).tip(),
            old(ledger).identity(old(ledger).generation_at(old(ledger).tip())) == *prior,
            old(ledger).slots() == self.target().ring_layout().slots(),
            old(view)@.contains(old(ledger).base()),
            self.target().growing_recycler().ring_matches(*ring),
            ring.constant().accepts == live_accepts::<T, S>(true, self.target().ring_layout().slots(), claim.head()),
            ring.constant().required_view == live_required_view::<T, S>(),
            old(take).id() == ring.constant().head_owner, !old(take)@.pending,
            old(view)@.contains(old(take)@.view),
            prior.binds(prev), self.target().backed_by(&prior.chunk_value()),
            old(view)@.contains(prior.initialized_at()),
            old(writer).id() == shared.constant().sender, old(writer)@.is_none(),
            shared.constant().link == SlotRight::<T, S>::link_test(), shared.constant().marker.is_none(),
            shared.constant().prior.loc() == claim.sample().link_slot,
            (SlotRight::<T, S> { phantom: core::marker::PhantomData, cell: *cell, tag: shared.constant().prior })
                .vacant_at(prior.chunk_value(), self.target().slot_index(tail), vacant),
            sees_latest(shared.constant().prior, old(view)@, vacant),
            old(view)@.contains(shared.constant().prior.hist().thread_view(vacant)),
            old(successor).loc() == prior.chunk_value().successor_location(),
            old(successor).loc() == claim.sample().successor_cell,
            old(successor).hist().is_max_timestamp(empty),
            old(successor).hist().get_value(empty) == Some(ptr::null_mut::<Chunk<T, S>>()),
            old(successor).get_timestamp(old(view)@) matches Some(seen) && empty <= seen,
        ensures
            final(view)@.contains(old(view)@),
            final(view)@.contains(final(take)@.view),
            final(take).id() == old(take).id(), !final(take)@.pending,
            final(counter).loc() == old(counter).loc(), final(epoch).loc() == old(epoch).loc(),
            final(chunk).loc() == old(chunk).loc(),
            producer_state(*final(progress), *final(counter), *final(epochs), *final(epoch), *head,
                claim.sample().window as int, final(view)@),
            final(ledger).valid(*final(chunk), *final(counter)), final(ledger).staged().is_none(),
            final(ledger).tip() == old(ledger).tip() + 1,
            final(ledger).tip() == final(progress).tip(),
            final(ledger).slots() == old(ledger).slots(), final(ledger).base() == old(ledger).base(),
            final(ledger).knows(final(ledger).generation_at(final(ledger).tip())),
            final(ledger).identity(final(ledger).generation_at(final(ledger).tip())) == linked.0@.custody(),
            final(ledger).extends(*old(ledger)),
            linked.0@.custody().binds(next), linked.0@.matches(*final(successor)),
            linked.0@.write() == linked.2@.successor(),
            vacant_chunk(linked.0@.custody().chunk_value(), linked.1@, final(view)@),
            linked.1@.3.initial_entered(), linked.1@.3.start() == claim.sample().logical_tail,
            final(writer).id() == old(writer).id(), final(writer)@.is_some(),
            final(writer)@.unwrap().0 == linked.2@,
            linked.2@.recorded_by(final(writer)@.unwrap().1),
            S::is_link(linked.2@.marker()),
            linked.2@.receipt().order == Ordering::Release,
            linked.2@.receipt().timestamp > vacant,
            linked.2@.successor().slot == claim.sample().link_slot,
            linked.2@.successor().cell.loc() == claim.sample().successor_cell,
            linked.2@.receipt().message_view.contains(old(view)@),
            linked.3@.store_message_view.contains(linked.2@.receipt().message_view),
            linked.3@.load_timestamp == claim.freeze().load_timestamp + 1,
            update_success(*old(counter), *final(counter), linked.2@.receipt().message_view, final(view)@,
                tail | RESIZING, wrapping_add(tail | RESIZING, RESIZING), Ordering::Release, linked.3@),
            final(epochs).positions()[final(epochs).installed()] == claim.sample().logical_tail + claim.sample().window,
            final(progress).positions().contains_key(final(progress).tip()),
            final(progress).positions()[final(progress).tip()] == claim.sample().logical_tail + INCREMENT,
        opens_invariants any
    )]
    pub(in crate::queues::core) unsafe fn mp_resize(
        self,
        prev: *mut Chunk<T, S>,
        tail: i64,
    ) -> *mut Chunk<T, S> {
        let core = self.core();
        proof_decl! {
            let ghost before = view@;
            let ghost original = *ledger;
            let ghost sample = claim.sample();
            let ghost window = sample.window as int;
            let tracked mut claim = claim;
            let tracked mut tickets = None;
            let tracked lease;
            let tracked packet;
        }
        let next = {
            proof_with! { Tracked(ring), Tracked(&mut *take), Tracked(&mut *view),
            Tracked(&mut tickets), Tracked(None), Ghost(sample.logical_tail) => (Tracked(lease), Tracked(packet)) }
            self.allocate_chunk::<true>()
        };
        proof_decl! {
            let ghost allocated = view@;
            let ghost previous = *chunk;
            let ghost wrote;
        }
        {
            proof_with! { Tracked(&mut *chunk), Tracked(&mut *view) => Ghost(wrote) }
            padded_get(&core.producer).write_chunk(next);
        }
        proof_decl! {
            let ghost staged_view = view@;
            ThreadView::contains_trans(staged_view, allocated, before);
            counter.get_timestamp_monotonic(allocated, before);
            ledger.stage_chunk(&lease, &claim, *counter, previous, *chunk, allocated, staged_view, next, wrote);
            state_later(*progress, *counter, *epochs, *epoch, *head, window, before, staged_view);
            head.word().get_timestamp_monotonic(staged_view, before);
            epoch.get_timestamp_monotonic(staged_view, before);
            counter.get_timestamp_monotonic(staged_view, before);
            let ghost installed;
        }
        {
            proof_with! { Tracked(&mut claim), Tracked(&mut *epoch), Tracked(&mut *epochs), Tracked(&*counter),
            Tracked(&*progress), Tracked(head), Tracked(&mut *view), Ghost(head_read), Ghost(window) => Ghost(installed) }
            core.epoch_word()
                .mp_install_won(tail, padded_get(&core.config).window());
        }
        proof_decl! {
            let ghost installed_view = view@;
            let tracked ready = view.weaken(lease.initialized_at());
            successor.get_timestamp_monotonic(installed_view, before);
            slot_right_seen(shared.constant().prior, before, installed_view, vacant);
            lease.binds_pointer(next);
            let tracked staged;
            let ghost published;
            let ghost written;
        }
        // SAFETY: The frozen producer has the live predecessor and its vacant LINK slot.
        unsafe {
            proof_with! { Tracked(prior), Tracked(lease), Tracked(ready), Tracked(&mut *successor),
            Tracked(&mut *view), Tracked(None), Tracked(None), Tracked(shared), Tracked(&mut *writer),
            Tracked(cell), Ghost(empty), Ghost(vacant) => (Tracked(staged), Ghost(published), Ghost(written)) }
            self.link(prev, next, tail);
        }
        proof_decl! {
            let ghost linked_view = view@;
            let tracked receipt = writer_publication(shared, writer, credit);
            receipt.expose_record(written);
            assert(staged.custody() == ledger.identity(ledger.staged().unwrap()));
            assert(receipt.successor() == staged.write());
            claim.record_link(&receipt, written);
            state_later(*progress, *counter, *epochs, *epoch, *head, window, installed_view, linked_view);
            counter.get_timestamp_monotonic(linked_view, installed_view);
            chunk.get_timestamp_monotonic(linked_view, staged_view);
            let ghost frozen = *counter;
            let ghost staged_ledger = *ledger;
            let ghost event;
        }
        // Reopen the tail after LINK and take the first slot of the successor.
        let _previous = {
            proof_with! { Tracked(claim), Tracked(&mut *counter), Tracked(&mut *progress),
            Tracked(&*epoch), Tracked(&*epochs), Tracked(head), Tracked(&mut *view), Ghost(window) => Ghost(event) }
            core.tail_word().mp_finish_won()
        };
        proof_decl! {
            ledger.reopen(*chunk, frozen, *counter, linked_view, view@, _previous,
                wrapping_add(_previous, RESIZING), event);
            assert(ledger.knows(wrote.timestamp));
            ledger.extends_transitive(original, staged_ledger);
            later_vacancy(staged.custody().chunk_value(), packet, allocated, view@);
        }
        proof_with! { |= (Tracked(staged), Tracked(packet), Ghost(published), Ghost(event)) }
        next
    }
}
