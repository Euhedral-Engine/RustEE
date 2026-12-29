// verus: proven
//! A frozen MP tail reopens only after publishing its staged successor and constructing
//! the new generation's `Life` from its `VacantChunk`, claiming the resizer's first slot.

use super::growth::Growing;
use super::{Chunk, SlotStorage};
use crate::atomics::padding::padded_get;
use crate::queues::chunk::raw_owner::borrow_raw;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::returned::MpLinkRequest;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::vacancy::{
    later_vacancy, live_accepts, live_required_view, vacant_chunk,
};
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::{INCREMENT, MAX_SIZE, RESIZING};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::cycle_budget::{
    CycleBudgetTok, budget_count, budget_id,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::live::{
    FreezeCustody, GenFixed, LiveBatch, LiveLease, LiveShared, LiveWitness, MpLinkOut,
    MpLinkPayload, witness_id,
};
#[cfg(verus_keep_ghost)]
use crate::queues::sp_access::verus::multi_producer::observations::{self, StartBound, TailRead};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::chunk_window::RingInvariant;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_physical::shares::remaining;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{UpdateData, group_view_history};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use std::ptr;
use vstd::prelude::*;

verus! {
broadcast use {group_view_history, group_thread_view_axioms};
}

#[verus_verify]
impl<'a, T, S: SlotStorage<T>> Growing<'a, T, S> {
    /// Installs a new tail chunk after the caller sets the resizing flag for `tail`,
    /// builds the new generation's `Life` pre-reopen, reopens `tail`, and returns the
    /// resizer's own 1-item `LiveBatch` at `(tail / 2) % slots`.
    ///
    /// # Safety
    ///
    /// The caller owns the freeze and the vacant LINK slot on its live predecessor.
    #[cold]
    #[inline(never)]
    #[verus_spec(next =>
        with Tracked(shared): Tracked<&LiveShared<T, S>>,
            Tracked(ring): Tracked<&RingInvariant<Chunk<T, S>>>,
            Tracked(budget): Tracked<&mut CycleBudgetTok>,
            Tracked(custody): Tracked<FreezeCustody<T, S>>,
            Tracked(witness): Tracked<&mut LiveWitness<T, S>>,
            Tracked(view): Tracked<&mut ViewSeen>
            -> out: (Tracked<LiveBatch<T, S>>, Tracked<StartBound>, Tracked<TailRead>, Ghost<UpdateData>)
        requires
            !shared.constant().words.bounded(),
            shared.constant().observer == witness_id(*old(witness)),
            self.target().tail_counter().loc() == shared.constant().words.tail(),
            self.target().epoch_counter().loc() == shared.constant().words.epoch(),
            self.target().head_counter().loc() == shared.constant().words.head(),
            self.target().tail_chunk_loc() == shared.constant().chunk_loc,
            self.target().ring_layout().slots() == shared.constant().slots,
            2 <= shared.constant().slots <= MAX_SIZE,
            0 <= self.target().slot_index(tail) < shared.constant().slots,
            self.target().configuration().credit_window() == shared.constant().words.window(),
            shared.constant().ring == Some(*ring),
            shared.constant().take_id == Some(ring.constant().head_owner),
            self.target().growing_recycler().ring_matches(*ring),
            ring.constant().accepts == live_accepts::<T, S>(true, self.target().ring_layout().slots(), shared.constant().words.head()),
            ring.constant().required_view == live_required_view::<T, S>(),
            budget_id(*old(budget)) == shared.constant().cycle.id(),
            budget_count(*old(budget)) >= RESIZING as nat,
            old(view)@.contains(shared.constant().base),
            old(view)@.contains(custody.claim.freeze().store_message_view),
            custody.claim.sample().tail == shared.constant().words.tail(),
            custody.claim.sample().epoch == shared.constant().words.epoch(),
            custody.claim.sample().ticket == tail,
            tail & RESIZING == 0,
            custody.claim.sample().window == shared.constant().words.window(),
            custody.claim.head() == shared.constant().words.head(),
            custody.claim.installed().is_none(),
            custody.claim.linked().is_none(),
            crate::queues::verus::sp_credit::represents(tail, custody.claim.sample().logical_tail),
            custody.claim.sample().logical_tail % 2 == 0,
            custody.phase.id() == shared.constant().phase_id,
            custody.phase@.frozen_at == Some(custody.claim.sample().logical_tail),
            custody.phase@.freeze_stamp == Some(custody.claim.freeze().load_timestamp + 1),
            custody.phase@.freeze_ticket == Some(tail),
            custody.phase@.freeze_view == Some(custody.claim.freeze().store_message_view),
            custody.phase@.freeze_epoch_stamp == Some(custody.claim.sample().epoch_stamp),
            custody.phase@.freeze_link_point == Some(custody.link_point@),
            custody.phase@.freeze_successor_loc == Some(custody.claim.sample().successor_cell),
            custody.phase@.freeze_meta == Some(custody.old_meta),
            custody.phase@.installed_epoch.is_none(),
            custody.phase@.staged_gen.is_none(),
            custody.phase@.staged_lease.is_none(),
            custody.phase@.staged_view.is_none(),
            custody.phase@.staged_meta.is_none(),
            custody.phase@.link_published.is_none(),
            custody.old_meta.pointer == prev,
            custody.old_meta.owner.0 == Some(custody.old_meta.owner.1@),
            custody.old_meta.owner.1@.binds(prev),
            custody.old_meta.owner.1@.chunk_value().slot_values().len() == shared.constant().slots,
            custody.old_meta.key.slots() == shared.constant().slots,
            custody.old_meta.key.index(custody.claim.sample().logical_tail / 2) as int == self.target().slot_index(tail),
            old(view)@.contains(custody.old_meta.owner.1@.initialized_at()),
            custody.take.id() == shared.constant().take_id.unwrap(),
            !custody.take@.pending,
            old(view)@.contains(custody.take@.view),
            custody.share.valid(
                custody.old_meta.share_id,
                remaining((self.target().slot_index(tail) + 1) as nat),
            ),
            custody.share.resource() == custody.old_meta.owner,
            custody.link_right.position == custody.claim.sample().logical_tail / 2,
            S::link_cell_vacant(
                custody.old_meta.owner.1@.chunk_value().slot_values(),
                self.target().slot_index(tail) as usize,
                custody.cell,
            ),
            custody.successor.loc() == custody.old_meta.owner.1@.chunk_value().successor_location(),
            custody.successor.loc() == custody.claim.sample().successor_cell,
            custody.successor.hist().is_max_timestamp(custody.successor_empty),
            custody.successor.hist().get_value(custody.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>()),
            sees_latest(custody.successor, old(view)@, custody.successor_empty),
            custody.link_point@.loc() == custody.claim.sample().link_slot,
            custody.link_point@.loc()
                == custody.old_meta.owner.1@.chunk_value().slot_values()[self.target().slot_index(tail) as int].link_location(),
            custody.link_point@.hist().get_value(custody.vacant_stamp) == Some(S::link_vacancy()),
            sees_latest(custody.link_point@, old(view)@, custody.vacant_stamp),
            old(view)@.contains(custody.link_point@.hist().thread_view(custody.vacant_stamp)),
            observations::start_bound_issued(custody.start_bound, shared.constant().start_bounds),
        ensures
            witness_id(*final(witness)) == witness_id(*old(witness)),
            final(view)@.contains(old(view)@),
            budget_id(*final(budget)) == shared.constant().cycle.id(),
            budget_count(*final(budget)) == budget_count(*old(budget)) - RESIZING as nat,
            shared.constant().batch_ok(
                out.0@, next, custody.claim.sample().logical_tail, INCREMENT as int, final(view)@,
            ),
            out.1@ == custody.start_bound,
            observations::start_bound_issued(out.1@, shared.constant().start_bounds),
            observations::issued(out.2@, shared.constant().tail_reads),
            out.2@.1@.0.observation().seen == final(view)@,
            out.2@.1@.1 == custody.claim.sample().logical_tail + RESIZING,
            observations::reopened(out.2@),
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
            let tracked FreezeCustody {
                mut claim, mut phase, mut take, share, link_right, cell,
                link_point, vacant_stamp, mut successor, successor_empty,
                head_read: _, start_bound, old_gen, old_meta,
            } = custody;
            let ghost sample = claim.sample();
            let tracked mut tickets = None;
            let tracked lease;
            let tracked packet;
        }
        let next = {
            proof_with! { Tracked(ring), Tracked(&mut take), Tracked(&mut *view),
            Tracked(&mut tickets), Tracked(None), Ghost(sample.logical_tail) => (Tracked(lease), Tracked(packet)) }
            self.allocate_chunk::<true>()
        };
        proof_decl! {
            let ghost allocated = view@;
            ThreadView::contains_trans(allocated, before, shared.constant().base);
            ThreadView::contains_trans(allocated, before, claim.freeze().store_message_view);
            let ghost wrote;
        }
        {
            proof_with! { Tracked(shared), Tracked(&mut phase), Tracked(&lease), Tracked(&claim),
            Tracked(&mut *witness), Tracked(&mut *view) => Ghost(wrote) }
            padded_get(&core.producer).mp_write_chunk(next);
        }
        proof_decl! {
            let ghost staged_view = view@;
            ThreadView::contains_trans(staged_view, allocated, before);
            ThreadView::contains_trans(staged_view, before, shared.constant().base);
            ThreadView::contains_trans(staged_view, before, claim.freeze().store_message_view);
            let ghost installed;
        }
        {
            proof_with! { Tracked(shared), Tracked(&mut claim), Tracked(&mut phase),
            Tracked(&mut *witness), Tracked(&mut *view) => Ghost(installed) }
            core.epoch_word()
                .mp_install_shared::<T, S>(tail, padded_get(&core.config).window());
        }
        proof_decl! {
            let ghost installed_view = view@;
            ThreadView::contains_trans(installed_view, staged_view, allocated);
            ThreadView::contains_trans(installed_view, allocated, before);
            ThreadView::contains_trans(installed_view, allocated, lease.initialized_at());
            ThreadView::contains_trans(installed_view, before, old_meta.owner.1@.initialized_at());
            let tracked ready = view.weaken(lease.initialized_at());
            successor.get_timestamp_monotonic(installed_view, before);
            lease.binds_pointer(next);
            let tracked staged;
            let tracked staged_link;
            let ghost stage_write;
        }
        {
            proof_decl! {
                let tracked prior_lease = share.borrow().0.tracked_borrow();
            }
            // SAFETY: The frozen producer holds `share`, keeping `prev` live while staging `next`.
            let prev_chunk = verus_exec_expr! { unsafe {
                borrow_raw(prev, Tracked(prior_lease), Tracked(&*view))
            } };
            proof_with! { Tracked(&mut successor), Tracked(&mut *view), Tracked(lease), Tracked(ready),
            Tracked(None), Ghost(sample.link_slot), Ghost(successor_empty)
            => (Tracked(staged), Tracked(staged_link), Ghost(stage_write)) }
            prev_chunk.successor().stage(next);
        }
        proof_decl! {
            let ghost succ_stored_view = view@;
            let ghost succ_stamp = stage_write.timestamp;
            ThreadView::contains_trans(succ_stored_view, installed_view, allocated);
            let tracked lease_new = staged.into_mp_lease(successor, *view);
            later_vacancy(lease_new.chunk_value(), packet, allocated, succ_stored_view);
            let tracked (slots_vac, succ_new, Ghost(succ_empty_new), entry_new) = packet;
            let ghost slots_new = lease_new.chunk_value().slot_values();
            let ghost owner_new: LiveLease<T, S> = (Some(lease_new), Ghost(lease_new));
            let tracked (life_new, consumer_share_new, reader_new, Ghost(key_new)) =
                S::begin_vacant_life::<LiveLease<T, S>>(
                    slots_new, slots_vac, (Some(lease_new), Ghost(lease_new)), sample.logical_tail / 2, view,
                );
            let ghost after_life = view@;
            ThreadView::contains_trans(after_life, succ_stored_view, installed_view);
            ThreadView::contains_trans(after_life, installed_view, staged_view);
            ThreadView::contains_trans(after_life, staged_view, allocated);
            ThreadView::contains_trans(after_life, allocated, before);
            ThreadView::contains_trans(after_life, succ_stored_view, entry_new.reset_seen());
            entry_new.word().get_timestamp_monotonic(after_life, entry_new.reset_seen());
            let tracked (consumer_start_new, after_cs) = ViewAt::new_incl(
                (consumer_share_new, reader_new, entry_new), *view,
            );
            *view = after_cs;
            let tracked (link_right_va, after_lr) = ViewAt::new_incl(link_right, *view);
            *view = after_lr;
            let tracked (cell_va, after_cell) = ViewAt::new_incl(cell, *view);
            *view = after_cell;
            let ghost pre_link = view@;
            ThreadView::contains_trans(pre_link, after_lr@, after_cs@);
            ThreadView::contains_trans(pre_link, after_cs@, after_life);
            ThreadView::contains_trans(pre_link, after_life, key_new.initial);
            ThreadView::contains_trans(pre_link, after_life, succ_stored_view);
            ThreadView::contains_trans(pre_link, succ_stored_view, installed_view);
            ThreadView::contains_trans(pre_link, installed_view, staged_view);
            ThreadView::contains_trans(pre_link, staged_view, allocated);
            ThreadView::contains_trans(pre_link, allocated, before);
            ThreadView::contains_trans(pre_link, before, shared.constant().base);
            ThreadView::contains_trans(pre_link, before, claim.freeze().store_message_view);
            ThreadView::contains_trans(pre_link, before, old_meta.owner.1@.initialized_at());
            ThreadView::contains_trans(pre_link, allocated, lease_new.initialized_at());
            ThreadView::contains_trans(pre_link, allocated, take@.view);
            ThreadView::contains_trans(pre_link, after_cs@, consumer_start_new.thread_view());
            ThreadView::contains_trans(pre_link, after_lr@, link_right_va.thread_view());
            super::chunk_link::slot_right_seen(link_point@, before, pre_link, vacant_stamp);
            succ_new.get_timestamp_monotonic(pre_link, succ_stored_view);
            entry_new.word().get_timestamp_monotonic(consumer_start_new.thread_view(), after_life);
            ThreadView::contains_trans(consumer_start_new.thread_view(), after_life, entry_new.reset_seen());
            lease_new.expose_allocation_identity();
            lease_new.binds_pointer(next);
            assert(successor.hist().contains_timestamp(succ_stamp));
            assert(successor.hist().get_value(succ_stamp) == Some(next));
            let ghost meta_new = GenFixed {
                key: key_new,
                owner: owner_new,
                share_id: consumer_share_new.id(),
                instance: life_new.instance,
                pointer: next,
                born_tail_stamp: claim.freeze().load_timestamp + 2,
                born_epoch_stamp: installed.timestamp,
                successor_empty: succ_empty_new,
            };
            let tracked payload = MpLinkPayload {
                phase, claim,
                link_right: link_right_va,
                cell: cell_va,
                successor, staged_link, life_new, succ_new, consumer_start_new,
                old_gen, old_meta,
                new_gen: wrote.timestamp,
                meta_new,
                vacant_stamp,
                succ_stamp,
                succ_stored_at: succ_stored_view,
                staged_view,
                link_point: link_point@,
            };
            let tracked request = MpLinkRequest { share, payload };
        }
        // SAFETY: The frozen producer owns `prev`'s LINK slot and stages `next` atomically under `LiveShared`.
        let _link_out = verus_exec_expr! { unsafe {
            let tracked obj = shared.objective();
            S::publish_mp_link(core, prev, tail, Tracked(obj), Tracked(request), Tracked(&mut *view))
        } };
        proof_decl! {
            let ghost linked_view = view@;
            let tracked MpLinkOut { phase, claim, link_msg_view: _ } = _link_out.get();
            ThreadView::contains_trans(linked_view, pre_link, before);
            ThreadView::contains_trans(linked_view, before, claim.freeze().store_message_view);
            ThreadView::contains_trans(linked_view, pre_link, take@.view);
            let tracked batch;
            let tracked end_read;
            let ghost event;
        }
        // Reopen the tail after LINK and take the first slot of the successor.
        let _previous = {
            proof_with! {
                Tracked(shared), Tracked(&mut *budget), Tracked(claim), Tracked(phase),
                Tracked(take), Ghost(meta_new), Ghost(wrote.timestamp),
                Tracked(&mut *witness), Tracked(&mut *view)
                => (Tracked(batch), Tracked(end_read), Ghost(event))
            }
            core.tail_word().mp_finish_shared::<T, S>()
        };
        proof_decl! {
            ThreadView::contains_trans(view@, linked_view, before);
        }
        proof_with! { |= (Tracked(batch), Tracked(start_bound), Tracked(end_read), Ghost(event)) }
        next
    }
}
