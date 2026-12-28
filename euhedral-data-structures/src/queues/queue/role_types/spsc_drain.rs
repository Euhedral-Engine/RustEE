// verus: proven
//! Verified bounded single-consumer drain and clear operations on `Consumer<T, Single, S>`.

use super::{Consumer, Single, TaggedSlot};
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
use crate::queues::Retired;
use crate::queues::chunk::bounded_mp_ops::BoundedMpSlot;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::bounded_mp_slot::LinkWord;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::bounded_mp_types::Occurrence;
use crate::queues::chunk::bounded_mp_types::{
    BoundedMpAccess, EmptyFrontRead, OwnsOccurrence, QueueRead, ReadBatch,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

#[allow(dead_code, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(crate) type BoundedDrainIntoResult<T> = (
    Ghost<ReadBatch<T>>,
    Tracked<Seq<OwnsOccurrence<T>>>,
    Ghost<Option<EmptyFrontRead<u8>>>,
);

#[allow(dead_code, private_bounds, private_interfaces, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(crate) type BoundedClearResult<T, S> = (
    Ghost<ReadBatch<T>>,
    Ghost<EmptyFrontRead<<S as crate::queues::chunk::bounded_mp_slot::LinkWord>::MarkerWord>>,
    Tracked<Seq<Retired<T>>>,
);

impl<T> Consumer<T, Single, TaggedSlot<T>> {
    /// Drains up to `limit` published items into a pre-reserved `buffer` without unwinding.
    #[inline(always)]
    pub(crate) fn drain_bounded_into(
        &mut self,
        buffer: &mut Vec<T>,
        limit: usize,
        Tracked(access): Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        Tracked(read_cred): Tracked<QueueRead<'_>>,
    ) -> (out: BoundedDrainIntoResult<T>)
        requires
            access.matches_single_consumer(old(self)),
            old(buffer)@.len() + limit <= allocated_capacity(*old(buffer)),
            read_cred.id() == access.credential_id(),
        ensures
            final(self).queue_id() == old(self).queue_id(),
            final(self).permits_shared(None) == old(self).permits_shared(None),
            access.matches_single_consumer(final(self)),
            allocated_capacity(*final(buffer)) == allocated_capacity(*old(buffer)),
            out.0@.ledger == access.ledger_id(),
            read_cred is Fresh ==> out.0@.items().len() == 0,
            out.0@.observes(access.queue_id(), access.capacity(), limit as nat),
            final(buffer)@ == old(buffer)@ + out.0@.items().map_values(|item: Occurrence<T>| item.value),
            out.1@.map_values(|item: OwnsOccurrence<T>| item.occurrence()) == out.0@.items(),
            out.0@.released(out.1@),
            out.0@.entered.head == old(self).bounded_ticket(),
            final(self).bounded_ticket() == old(self).bounded_ticket() + out.0@.steps.len(),
            out.0@.steps.len() > 0 ==> read_cred.within_tail(final(self).bounded_ticket()),
            out.0@.steps.len() < limit as nat ==> read_cred.exhausted(final(self).bounded_ticket()),
            out.0@.steps.len() < limit as nat ==> out.2@.is_some(),
            out.2@ matches Some(empty_read) ==> access.witnesses_empty_front(empty_read, out.0@.stopped),
        opens_invariants [access.namespace()]
        no_unwind
    {
        proof {
            self.bind_arc();
            self.expose_consumption(None);
            access.expose_single_consumer_match(self);
            self.expose_mp_ready(access.consumer_id());
            access.expose_key();
        }
        let ghost role_req = self.carried().unwrap().required_view();
        let tracked (mut physical, mut view) = self.take_single_mp_parts(access.consumer_id());
        let ghost orig_view = view@;
        proof {
            view = read_cred.join(view);
            ThreadView::contains_trans(view@, orig_view, physical@.seen);
        }
        let ghost joined = view@;
        // SAFETY: `&mut self` on `Consumer<T, Single, _>` grants exclusive consumer access.
        let (Ghost(batch), Tracked(owned), Ghost(empty_read)) = unsafe {
            self.core.sc_drain_bounded_into(
                buffer, limit, Tracked(access), Tracked(&mut physical), Tracked(&read_cred), Tracked(&mut view),
            )
        };
        proof {
            ThreadView::contains_trans(view@, joined, orig_view);
            ThreadView::contains_trans(view@, orig_view, role_req);
            self.restore_single_mp_parts(access.consumer_id(), physical, view);
            self.expose_consumption(None);
            access.expose_single_consumer_match(self);
            if let Some(er) = empty_read {
                access.expose_empty_front(er, batch.stopped);
            }
        }
        (Ghost(batch), Tracked(owned), Ghost(empty_read))
    }
}

#[allow(private_bounds, reason = "bounded multi-producer slot trait stays inside crate::queues")]
impl<T, S: BoundedMpSlot<T>> Consumer<T, Single, S> {
    /// Removes published items in FIFO order until a pass makes no progress.
    #[verifier::spinoff_prover]
    #[inline(always)]
    #[allow(private_bounds, private_interfaces, reason = "slot operations stay inside crate::queues")]
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn clear_bounded(
        &mut self,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(read_cred): Tracked<QueueRead<'_>>,
    ) -> (out: BoundedClearResult<T, S>)
        requires
            access.matches_single_consumer(old(self)),
            read_cred.id() == access.credential_id(),
        ensures
            final(self).queue_id() == old(self).queue_id(),
            final(self).permits_shared(None) == old(self).permits_shared(None),
            access.matches_single_consumer(final(self)),
            out.0@.ledger == access.ledger_id(),
            out.0@.disposed(out.2@),
            out.0@.entered.head == old(self).bounded_ticket(),
            final(self).bounded_ticket() == old(self).bounded_ticket() + out.0@.steps.len(),
            read_cred.exhausted(final(self).bounded_ticket()),
            read_cred is Fresh ==> out.0@.items().len() == 0,
            out.0@.observes(access.queue_id(), access.capacity(), out.0@.steps.len() + 1),
            access.witnesses_empty_front(out.1@, out.0@.stopped),
        opens_invariants any
    {
        proof {
            self.bind_arc();
            self.expose_consumption(None);
            access.expose_single_consumer_match(self);
            self.expose_mp_ready(access.consumer_id());
            access.expose_key();
        }
        let ghost role_req = self.carried().unwrap().required_view();
        let tracked (mut physical, mut view) = self.take_single_mp_parts(access.consumer_id());
        let ghost previous = view@;
        proof {
            view = read_cred.join(view);
            ThreadView::contains_trans(view@, previous, physical@.seen);
            ThreadView::contains_trans(view@, previous, role_req);
        }
        let ghost orig_view = view@;

        // SAFETY: `&mut self` on `Consumer<T, Single, _>` grants exclusive consumer access.
        let (mut drained, Ghost(mut combined), Tracked(mut last_snap), Ghost(mut last_empty), Tracked(mut retired)) = unsafe {
            self.core.sc_drain_bounded_drop(
                u64::MAX, Tracked(access), Tracked(&mut physical), Tracked(&read_cred),
                Tracked(None), Tracked(&mut view),
            )
        };
        proof {
            ThreadView::contains_trans(view@, orig_view, role_req);
        }
        while drained > 0
            invariant
                access.matches_core(&self.arc()),
                access.key().key_valid(),
                self.arc() == self.core,
                self.arc() == old(self).arc(),
                self.queue_id() == old(self).queue_id(),
                self.carried() == old(self).carried(),
                self.held_front().is_none(),
                self.carried_reader().is_none(),
                self.carried_view().is_none(),
                read_cred.id() == access.credential_id(),
                physical.id() == access.consumer_id(),
                !physical@.parked,
                !physical@.loaned(),
                physical@.at_published_head(),
                view@.contains(physical@.seen),
                view@.contains(role_req),
                combined.ledger == access.ledger_id(),
                combined.disposed(retired),
                combined.entered.head == old(self).bounded_ticket(),
                physical@.ticket == old(self).bounded_ticket() + combined.steps.len(),
                view@.contains(orig_view),
                read_cred.visible(orig_view),
                drained == 0 ==> read_cred.exhausted(physical@.ticket),
                read_cred is Fresh ==> combined.items().len() == 0 && drained == 0,
                combined.observes(
                    access.queue_id(), access.capacity(),
                    if drained == u64::MAX { combined.steps.len() } else { combined.steps.len() + 1 },
                ),
                crate::queues::verus::bounded_mp::logs::window_snap_valid(last_snap, access.key().win_log),
                last_snap.1@ == combined.stopped,
                last_snap.1@.head == physical@.ticket as nat,
                (drained < u64::MAX) == last_empty.is_some(),
                last_empty matches Some(empty_read) ==> {
                    &&& empty_read.slot_index < access.slots().len()
                    &&& empty_read.witnesses_empty(
                        access.slots()[empty_read.slot_index as int].link_location(),
                        S::link_vacancy(),
                    )
                    &&& empty_read.front_published_stamp.is_none() == combined.stopped.blocks_read()
                },
        {
            let ghost v_before = view@;
            // SAFETY: `&mut self` continues to hold exclusive consumer access.
            let (next_drained, Ghost(next_batch), Tracked(next_snap), Ghost(next_empty), Tracked(more)) = unsafe {
                self.core.sc_drain_bounded_drop(
                    u64::MAX, Tracked(access), Tracked(&mut physical), Tracked(&read_cred),
                    Tracked(Some(&last_snap)), Tracked(&mut view),
                )
            };
            proof {
                ThreadView::contains_trans(view@, v_before, role_req);
                ThreadView::contains_trans(view@, v_before, orig_view);
                read_cred.carry(v_before, orig_view);
                let ghost old_steps = combined.steps.len();
                let ghost prev_limit = if drained == u64::MAX {
                    old_steps
                } else {
                    old_steps + 1
                };
                let ghost earlier = combined;
                combined = combined.concat(
                    next_batch, access.queue_id(), access.capacity(), prev_limit, u64::MAX as nat,
                );
                retired = earlier.combine_disposed(next_batch, combined, retired, more);
                assert(combined.stopped == next_batch.stopped);
                assert(combined.steps.len() == old_steps + next_batch.steps.len());
            }
            drained = next_drained;
            proof {
                last_snap = next_snap;
                last_empty = next_empty;
            }
        }
        proof {
            assert(drained == 0);
            assert(last_empty.is_some());
            self.restore_single_mp_parts(access.consumer_id(), physical, view);
            self.expose_consumption(None);
            access.expose_single_consumer_match(self);
            access.expose_empty_front(last_empty.unwrap(), combined.stopped);
        }
        (Ghost(combined), Ghost(last_empty.unwrap()), Tracked(retired))
    }
}

} // verus!
