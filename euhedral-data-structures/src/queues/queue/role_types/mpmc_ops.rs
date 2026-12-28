// verus: proven
//! Verified bounded multi-producer and multi-consumer operations on `Producer` and `Consumer`.

use super::{Consumer, Multi, Producer, TaggedSlot};
use crate::queues::QueueWrite;
use crate::queues::Retired;
use crate::queues::chunk::bounded_mp_ops::BoundedMpSlot;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::bounded_mp_slot::LinkWord;
use crate::queues::chunk::bounded_mp_types::{
    BoundedMpAccess, EmptyFrontRead, OwnsOccurrence, QueueRead, QueueShared, ReadBatch, Refusal,
    Reservation,
};
use crate::queues::consumer_claim::{Checkout, McIdle};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_claim::{claim_namespace, close_mc_reader, open_mc_reader};
use crate::queues::core::consumer_lock::finish_consumer_lock;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

#[allow(dead_code, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(crate) type BoundedOfferResult<T> = (
    Result<(), T>,
    Tracked<Option<Reservation<T>>>,
    Ghost<Option<Refusal<T>>>,
    Tracked<Option<OwnsOccurrence<T>>>,
);

#[allow(dead_code, private_bounds, private_interfaces, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(crate) type BoundedPollResult<T, S> = (
    Option<T>,
    Ghost<Option<ReadBatch<T>>>,
    Tracked<Option<OwnsOccurrence<T>>>,
    Ghost<Option<EmptyFrontRead<<S as crate::queues::chunk::bounded_mp_slot::LinkWord>::MarkerWord>>>,
    Tracked<Option<McIdle>>,
);

#[allow(dead_code, private_bounds, private_interfaces, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(crate) type BoundedSharedClearResult<T, S> = (
    bool,
    Ghost<Option<ReadBatch<T>>>,
    Ghost<Option<EmptyFrontRead<<S as crate::queues::chunk::bounded_mp_slot::LinkWord>::MarkerWord>>>,
    Tracked<Seq<Retired<T>>>,
);

impl<T> Producer<T, Multi, TaggedSlot<T>> {
    /// Verified bounded multi-producer offer opening only `access.namespace()`.
    #[inline(always)]
    pub(crate) fn offer_bounded_tagged(
        &self,
        item: T,
        Tracked(access): Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        Tracked(writer): Tracked<&mut QueueWrite>,
        Tracked(owned): Tracked<OwnsOccurrence<T>>,
    ) -> (out: BoundedOfferResult<T>)
        requires
            access.matches_producer(self),
            old(writer).id() == access.credential_id(), old(writer).ready(),
            owned.occurrence().value == item,
        ensures
            old(writer).offered(final(writer), access.capacity(), out.1@),
            out.0.is_ok() == out.1@.is_some(),
            out.0.is_err() == out.2@.is_some(),
            out.0.is_err() == out.3@.is_some(),
            out.1@ matches Some(res) ==> owned.precedes(access.ledger_id(), res.before.tail() as int),
            out.1@ matches Some(res) ==> res.transfers(
                access.ledger_id(), access.queue_id(), access.capacity(), owned.occurrence(),
            ),
            out.2@ matches Some(refusal) ==> refusal.observes(
                access.ledger_id(), access.queue_id(), access.capacity(),
            ),
            out.0 matches Err(rejected) ==> rejected == item && out.3@.unwrap() == owned,
        opens_invariants [access.namespace()]
        no_unwind
    {
        proof {
            self.bind_arc();
            access.expose_producer_match(self);
        }
        let tracked mut view = writer.seen();
        proof { ThreadView::contains_refl(view@); }
        // SAFETY: `Producer<T, Multi, _>` guarantees only multi-producer methods run on this core.
        unsafe {
            self.core.mp_offer_bounded_tagged(
                item, Tracked(access), Tracked(writer), Tracked(owned), Tracked(&mut view),
            )
        }
    }
}

#[allow(private_bounds, reason = "bounded multi-producer slot trait stays inside crate::queues")]
impl<T, S: BoundedMpSlot<T>> Producer<T, Multi, S> {
    /// Verified bounded multi-producer offer for any slot storage (tagged or compact).
    #[inline(always)]
    #[allow(dead_code, reason = "verified clients exercise compact and tagged bounded offers")]
    pub(in crate::queues) fn offer_bounded(
        &self,
        item: T,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(shared_cred): Tracked<&QueueShared>,
        Tracked(owned): Tracked<OwnsOccurrence<T>>,
    ) -> (out: BoundedOfferResult<T>)
        requires
            access.matches_core(&self.arc()),
            shared_cred.id() == access.credential_id(),
            owned.occurrence().value == item,
        ensures
            out.0.is_ok() == out.1@.is_some(),
            out.0.is_err() == out.2@.is_some(),
            out.0.is_err() == out.3@.is_some(),
            out.1@ matches Some(res) ==> owned.precedes(access.ledger_id(), res.before.tail() as int),
            out.1@ matches Some(res) ==> res.transfers(
                access.ledger_id(), access.queue_id(), access.capacity(), owned.occurrence(),
            ),
            out.2@ matches Some(refusal) ==> refusal.observes(
                access.ledger_id(), access.queue_id(), access.capacity(),
            ),
            out.0 matches Err(rejected) ==> rejected == item && out.3@.unwrap() == owned,
        opens_invariants any
        no_unwind
    {
        proof { self.bind_arc(); }
        let tracked mut view = euhedral_weak_memory::thread_view::ViewSeen::new();
        let tracked mut writer = shared_cred.writer();
        // SAFETY: `Producer<T, Multi, _>` guarantees only multi-producer methods run on this core.
        unsafe {
            self.core.mp_offer_bounded(
                item, Tracked(access), Tracked(&mut writer), Tracked(owned), Tracked(&mut view),
            )
        }
    }
}

impl<T> Consumer<T, Multi, TaggedSlot<T>> {
    /// Verified non-blocking multi-consumer poll opening only `access.namespace()` and `claim_namespace()`.
    #[inline(always)]
    pub(crate) fn poll_bounded_tagged(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        Tracked(read_cred): Tracked<QueueRead<'_>>,
        Tracked(extra): Tracked<Option<&Checkout>>,
        Tracked(current): Tracked<&mut ViewSeen>,
        Tracked(idle): Tracked<Option<McIdle>>,
    ) -> (out: BoundedPollResult<T, TaggedSlot<T>>)
        requires
            idle.is_none() ==> self.permits_shared(extra),
            idle matches Some(token) ==> self.reserved_consumption(token),
            access.matches_multi_consumer(self),
            read_cred.id() == access.credential_id(),
        ensures
            out.4@.is_some() == idle.is_some(),
            idle matches Some(token) ==> {
                &&& out.1@.is_some()
                &&& out.0.is_none() ==> read_cred.exhausted(token.published())
                &&& out.0.is_some() ==> read_cred.within_tail(token.published() + 1)
                &&& out.1@.unwrap().entered.head == token.published()
                &&& self.reserved_consumption(out.4@.unwrap())
                &&& out.4@.unwrap().published() == token.published() + (if out.0.is_some() { 1int } else { 0int })
            },
            final(current)@.contains(old(current)@),
            read_cred is Fresh ==> out.0.is_none(),
            out.1@ matches Some(batch) ==> batch.ledger == access.ledger_id(),
            out.1@ is None ==> out.0 is None && out.3@ is None,
            out.1@ matches Some(batch) ==> batch.observes(access.queue_id(), access.capacity(), 1)
                && batch.items().len() == out.0.is_some() as nat,
            out.2@.is_some() == out.0.is_some(),
            out.0 matches Some(value) ==> {
                &&& out.2@.unwrap().occurrence().value == value
                &&& out.1@.unwrap().items()[0] == out.2@.unwrap().occurrence()
                &&& out.2@.unwrap().removed_at(access.ledger_id(), out.1@.unwrap().steps[0].before.head)
            },
            out.1@ is Some && out.0 is None ==> out.3@.is_some(),
            out.3@ matches Some(empty_read) ==> {
                &&& access.witnesses_empty_front(empty_read, out.1@.unwrap().stopped)
                &&& empty_read.position == out.1@.unwrap().entered.head
                &&& empty_read.slot_index == access.front_index(empty_read.position)
            },
        opens_invariants [access.namespace(), claim_namespace()]
        no_unwind
    {
        proof {
            self.bind_arc();
            access.expose_multi_consumer_match(self);
            self.expose_mp_ready(access.consumer_id());
            access.expose_key();
            self.expose_consumption(extra);
        }
        let ghost before = current@;
        let (acquired, Tracked(right_opt), Tracked(_refused), Tracked(mut exclusive)) = self.try_take_claim(
            Tracked(extra), Tracked(*current), Tracked(idle), Tracked(None),
        );
        if !acquired {
            proof { ThreadView::contains_refl(before); }
            return (None, Ghost(None), Tracked(None), Ghost(None), Tracked(None));
        }
        let tracked (claim, mut view, mut physical, Ghost(head_id)) =
            open_mc_reader(right_opt.tracked_unwrap(), self.arc().claim_flag());
        let ghost orig_view = view@;
        proof {
            view = read_cred.join(view);
            ThreadView::contains_trans(view@, orig_view, physical@.seen);
        }
        let ghost joined = view@;
        // SAFETY: The multi-consumer claim grants exclusive consumer access while held.
        let (item, Ghost(batch), Tracked(owned), Ghost(empty_read)) = unsafe {
            self.core.sc_poll_bounded_tagged(
                Tracked(access), Tracked(&mut physical), Tracked(&read_cred), Tracked(&mut view),
            )
        };
        proof {
            ThreadView::contains_trans(view@, joined, orig_view);
            ThreadView::contains_trans(view@, orig_view, claim@.2);
            if let Some(er) = empty_read {
                access.expose_front_index(er.position);
                access.expose_empty_front(er, batch.stopped);
            }
        }
        let tracked returned = close_mc_reader(claim, view, physical, head_id, self.arc().claim_flag());
        let _released = self.release_claim_right(Tracked(returned), Tracked(&mut view), Tracked(&mut exclusive));
        let tracked next_idle = if exclusive.is_some() {
            Some(McIdle::after_release(exclusive.tracked_unwrap(), view, _released.get()))
        } else {
            None
        };
        proof {
            ThreadView::contains_trans(view@, returned.1@, orig_view);
            ThreadView::contains_trans(view@, orig_view, before);
            *current = view;
        }
        (item, Ghost(Some(batch)), Tracked(owned), Ghost(empty_read), Tracked(next_idle))
    }
}

#[allow(private_bounds, reason = "bounded multi-producer slot trait stays inside crate::queues")]
impl<T, S: BoundedMpSlot<T>> Consumer<T, Multi, S> {
    /// Verified non-blocking multi-consumer poll for any slot storage (tagged or compact).
    #[inline(always)]
    #[allow(dead_code, reason = "verified clients exercise compact and tagged bounded polls")]
    pub(in crate::queues) fn poll_bounded(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(read_cred): Tracked<QueueRead<'_>>,
        Tracked(extra): Tracked<Option<&Checkout>>,
    ) -> (out: BoundedPollResult<T, S>)
        requires
            self.permits_shared(extra),
            access.matches_core(&self.arc()),
            self.shared_mp_ready(access.consumer_id()),
            read_cred.id() == access.credential_id(),
        ensures
            read_cred is Fresh ==> out.0.is_none(),
            out.1@ matches Some(batch) ==> batch.ledger == access.ledger_id(),
            out.1@ is None ==> out.0 is None && out.3@ is None,
            out.1@ matches Some(batch) ==> batch.observes(access.queue_id(), access.capacity(), 1)
                && batch.items().len() == out.0.is_some() as nat,
            out.2@.is_some() == out.0.is_some(),
            out.0 matches Some(value) ==> {
                &&& out.2@.unwrap().occurrence().value == value
                &&& out.1@.unwrap().items()[0] == out.2@.unwrap().occurrence()
                &&& out.2@.unwrap().removed_at(access.ledger_id(), out.1@.unwrap().steps[0].before.head)
            },
            out.1@ is Some && out.0 is None ==> out.3@.is_some(),
            out.3@ matches Some(empty_read) ==> {
                &&& empty_read.slot_index < access.slots().len()
                &&& empty_read.witnesses_empty(
                    access.slots()[empty_read.slot_index as int].link_location(),
                    S::link_vacancy(),
                )
                &&& empty_read.front_published_stamp.is_none() == out.1@.unwrap().stopped.blocks_read()
            },
        opens_invariants any
        no_unwind
    {
        proof {
            self.bind_arc();
            self.expose_mp_ready(access.consumer_id());
            access.expose_key();
        }
        let (acquired, Tracked(right_opt), Tracked(_refused), Tracked(mut exclusive)) = self.try_take_claim(
            Tracked(extra), Tracked(ViewSeen::new()), Tracked(None), Tracked(None),
        );
        if !acquired {
            return (None, Ghost(None), Tracked(None), Ghost(None), Tracked(None));
        }
        let tracked (claim, mut view, mut physical, Ghost(head_id)) =
            open_mc_reader(right_opt.tracked_unwrap(), self.arc().claim_flag());
        let ghost orig_view = view@;
        // SAFETY: The multi-consumer claim grants exclusive consumer access while held.
        let (item, Ghost(batch), Tracked(owned), Ghost(empty_read)) = unsafe {
            self.core.sc_poll_bounded(
                Tracked(access), Tracked(&mut physical), Tracked(&read_cred), Tracked(&mut view),
            )
        };
        proof {
            ThreadView::contains_trans(view@, orig_view, claim@.2);
        }
        let tracked returned = close_mc_reader(claim, view, physical, head_id, self.arc().claim_flag());
        let _released = self.release_claim_right(Tracked(returned), Tracked(&mut view), Tracked(&mut exclusive));
        (item, Ghost(Some(batch)), Tracked(owned), Ghost(empty_read), Tracked(None))
    }

    /// Acquires the multi-consumer lock once without blocking and drains published items until empty.
    #[verifier::spinoff_prover]
    #[inline(always)]
    #[allow(private_bounds, private_interfaces, reason = "slot operations stay inside crate::queues")]
    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn clear_bounded_single(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(read_cred): Tracked<QueueRead<'_>>,
        Tracked(extra): Tracked<Option<&Checkout>>,
    ) -> (out: BoundedSharedClearResult<T, S>)
        requires
            self.permits_shared(extra),
            access.matches_multi_consumer(self),
            read_cred.id() == access.credential_id(),
        ensures
            out.1@.is_some() == out.0,
            out.1@ matches Some(batch) ==> batch.disposed(out.3@),
            !out.0 ==> out.3@.len() == 0,
            out.2@.is_some() == out.0,
            out.1@ matches Some(batch) ==> {
                &&& batch.ledger == access.ledger_id()
                &&& (read_cred is Fresh ==> batch.items().len() == 0)
                &&& batch.observes(access.queue_id(), access.capacity(), batch.steps.len() + 1)
            },
            out.2@ matches Some(empty_read) ==> access.witnesses_empty_front(empty_read, out.1@.unwrap().stopped),
        opens_invariants any
    {
        proof {
            self.bind_arc();
            access.expose_multi_consumer_match(self);
            self.expose_mp_ready(access.consumer_id());
            access.expose_key();
        }
        let (acquired, Tracked(right_opt), Tracked(_refused), _) = self.try_take_claim(
            Tracked(extra), Tracked(ViewSeen::new()), Tracked(None), Tracked(None),
        );
        if !acquired {
            return (false, Ghost(None), Ghost(None), Tracked(Seq::tracked_empty()));
        }
        let mut lock = self.core.guard_consumer_claim();
        let tracked (claim, mut view, mut physical, Ghost(head_id)) =
            open_mc_reader(right_opt.tracked_unwrap(), self.arc().claim_flag());
        let ghost orig_view = view@;

        // SAFETY: `lock` holds exclusive consumer access for this multi-consumer core.
        let (mut drained, Ghost(mut combined), Tracked(mut last_snap), Ghost(mut last_empty), Tracked(mut retired)) = unsafe {
            self.core.sc_drain_bounded_drop(
                u64::MAX, Tracked(access), Tracked(&mut physical), Tracked(&read_cred),
                Tracked(None), Tracked(&mut view),
            )
        };
        proof {
            ThreadView::contains_trans(view@, orig_view, claim@.2);
        }
        while drained == u64::MAX
            invariant
                access.matches_core(&self.arc()),
                access.key().key_valid(),
                self.arc() == self.core,
                read_cred.id() == access.credential_id(),
                physical.id() == access.consumer_id(),
                !physical@.parked,
                !physical@.loaned(),
                physical@.at_published_head(),
                claim@.5 matches Some(prev) ==> prev <= physical@.published,
                view@.contains(physical@.seen),
                view@.contains(claim@.2),
                combined.ledger == access.ledger_id(),
                combined.disposed(retired),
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
            // SAFETY: `lock` continues to hold exclusive consumer access.
            let (next_drained, Ghost(next_batch), Tracked(next_snap), Ghost(next_empty), Tracked(more)) = unsafe {
                self.core.sc_drain_bounded_drop(
                    u64::MAX, Tracked(access), Tracked(&mut physical), Tracked(&read_cred),
                    Tracked(Some(&last_snap)), Tracked(&mut view),
                )
            };
            proof {
                ThreadView::contains_trans(view@, v_before, claim@.2);
                let ghost prev_limit = combined.steps.len();
                let ghost earlier = combined;
                combined = combined.concat(
                    next_batch, access.queue_id(), access.capacity(), prev_limit, u64::MAX as nat,
                );
                retired = earlier.combine_disposed(next_batch, combined, retired, more);
                assert(combined.stopped == next_batch.stopped);
                if next_drained == u64::MAX {
                    assert(combined.steps.len() == prev_limit + u64::MAX as nat);
                }
            }
            drained = next_drained;
            proof {
                last_snap = next_snap;
                last_empty = next_empty;
            }
        }
        let tracked returned = close_mc_reader(claim, view, physical, head_id, self.arc().claim_flag());
        lock.put_right(Tracked(returned));
        let _released = finish_consumer_lock(lock);
        proof {
            if let Some(er) = last_empty {
                access.expose_empty_front(er, combined.stopped);
            }
        }
        (true, Ghost(Some(combined)), Ghost(last_empty), Tracked(retired))
    }
}

} // verus!
