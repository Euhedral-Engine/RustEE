// verus: proven
//! Verified bounded single-consumer poll and drain operations on `Core` under `BoundedMpAccess`.

use super::assembly::BoundedMpCoreLoan;
use super::trusted_drop::{BoundedHeadCommit, forget_bounded_head_commit};
use super::{Core, QueueWord, TaggedSlot};
#[cfg(verus_keep_ghost)]
use crate::collections::vec_support::allocated_capacity;
use crate::collections::vec_support::vec_push_reserved;
use crate::queues::Retired;
use crate::queues::chunk::bounded_mp_ops::BoundedMpSlot;
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::bounded_mp_slot::LinkWord;
use crate::queues::chunk::bounded_mp_types::{
    BoundedMpAccess, EmptyFrontRead, OwnsOccurrence, QueueRead, ReadBatch, WindowSnap,
};
#[cfg(verus_keep_ghost)]
use crate::queues::chunk::bounded_mp_types::{Occurrence, QueueEvent, Removal, Window};
use crate::queues::consumer_reader::PhysicalReader;
use crate::queues::queue_utils::INCREMENT;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::logs::window_snap_valid;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::ownership::window_producers_advance_refl;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{exact_wrapping_credit, represents};
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use group_thread_view_axioms;

#[allow(dead_code, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(in crate::queues) type BoundedMpPollOutcome<T, S> = (
    Option<T>,
    Ghost<ReadBatch<T>>,
    Tracked<Option<OwnsOccurrence<T>>>,
    Ghost<Option<EmptyFrontRead<<S as super::super::chunk::bounded_mp_slot::LinkWord>::MarkerWord>>>,
);

#[allow(dead_code, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(in crate::queues) type BoundedMpDrainIntoOutcome<T> = (
    Ghost<ReadBatch<T>>,
    Tracked<Seq<OwnsOccurrence<T>>>,
    Ghost<Option<EmptyFrontRead<u8>>>,
);

#[allow(dead_code, clippy::type_complexity, reason = "ghost receipts erase from native Rust")]
pub(in crate::queues) type BoundedMpDrainDropOutcome<T, S> = (
    u64,
    Ghost<ReadBatch<T>>,
    Tracked<WindowSnap<T>>,
    Ghost<Option<EmptyFrontRead<<S as super::super::chunk::bounded_mp_slot::LinkWord>::MarkerWord>>>,
    Tracked<Seq<Retired<T>>>,
);

impl<T> Core<T, TaggedSlot<T>> {
    /// Polls one item from a tagged bounded multi-producer core opening only `access.namespace()`.
    ///
    /// # Safety
    /// The caller must hold exclusive consumer access matching `reader` for this bounded core.
    #[inline(always)]
    pub(in crate::queues) unsafe fn sc_poll_bounded_tagged(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(read_cred): Tracked<&QueueRead<'_>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: BoundedMpPollOutcome<T, TaggedSlot<T>>)
        requires
            access.matches_core(self),
            old(reader).id() == access.consumer_id(),
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            old(reader)@.at_published_head(),
            read_cred.id() == access.credential_id(),
            old(view)@.contains(old(reader)@.seen),
        ensures
            final(view)@.contains(old(view)@),
            final(reader).id() == old(reader).id(),
            0 <= old(reader)@.ticket,
            !final(reader)@.parked,
            final(reader)@.at_published_head(),
            old(reader)@.published <= final(reader)@.published,
            final(reader)@.published == old(reader)@.published + (if out.0.is_some() { 1int } else { 0int }),
            final(view)@.contains(final(reader)@.seen),
            *read_cred is Fresh ==> out.0.is_none(),
            out.1@.ledger == access.ledger_id(),
            out.1@.entered.head == old(reader)@.ticket,
            final(reader)@.ticket == old(reader)@.ticket + out.1@.steps.len(),
            out.0.is_some() ==> read_cred.within_tail(final(reader)@.ticket),
            out.0.is_none() && read_cred.visible(old(view)@) ==> read_cred.exhausted(final(reader)@.ticket),
            out.1@.entered.head == old(reader)@.published,
            out.1@.observes(access.queue_id(), access.capacity(), 1),
            out.1@.items().len() == out.0.is_some() as nat,
            out.2@.is_some() == out.0.is_some(),
            out.3@.is_some() == out.0.is_none(),
            out.0 matches Some(value) ==> {
                &&& out.2@.unwrap().occurrence().value == value
                &&& out.1@.items()[0] == out.2@.unwrap().occurrence()
                &&& out.2@.unwrap().removed_at(access.ledger_id(), out.1@.steps[0].before.head)
            },
            out.3@ matches Some(empty_read) ==> {
                &&& empty_read.position == final(reader)@.ticket
                &&& empty_read.slot_index == access.key().life_key.index(final(reader)@.ticket)
                &&& empty_read.slot_index < access.slots().len()
                &&& empty_read.witnesses_empty(
                    access.slots()[empty_read.slot_index as int].link_location(),
                    TaggedSlot::<T>::link_vacancy(),
                )
                &&& empty_read.front_published_stamp.is_none() == out.1@.stopped.blocks_read()
            },
        opens_invariants [access.namespace()]
        no_unwind
    {
        proof { access.expose_key(); }
        let (Ghost(entered), Tracked(entry_cert), Tracked(entry_snap)) = QueueWord::sc_enter_bounded::<T, TaggedSlot<T>>(
            Tracked(access), Tracked(&*reader), Tracked(read_cred), Tracked(None), Tracked(&*view),
        );
        let ghost after_enter = view@;
        let head = self.head_word().sc_load_head_bounded::<T, TaggedSlot<T>>(
            Tracked(access), Tracked(&*reader), Tracked(view),
        );
        self.ring_config().slots_are_power_of_two();
        proof {
            self.index_matches_ticket(head, reader@.ticket);
            access.key().life_key.index_is_mod(reader@.ticket);
            ThreadView::contains_trans(view@, after_enter, access.allocation_view());
            ThreadView::contains_trans(view@, after_enter, reader@.seen);
            if read_cred.visible(old(view)@) {
                read_cred.carry(view@, old(view)@);
            }
        }
        // SAFETY: The caller holds exclusive consumer access to the stationary bounded head chunk.
        let slot = unsafe {
            self.bounded_mp_head_slot(head, Ghost(access.binding()), Tracked(&*view))
        };
        // SAFETY: `reader` owns the front slot position for this bounded core.
        let (word_opt, Tracked(loan_opt), Ghost(empty_opt), Tracked(stop_cert), Tracked(_stop_snap)) = unsafe {
            slot.observe_bounded_mp(
                Tracked(access), Tracked(reader), Tracked(read_cred),
                Tracked(&entry_snap), Tracked(view),
            )
        };
        if let Some(word) = word_opt {
            let tracked loan = loan_opt.tracked_unwrap();
            // SAFETY: `loan` grants exclusive read and clear custody of this published front slot.
            let (item, Ghost(removal), Tracked(_after_snap), Tracked(owned)) = unsafe {
                slot.clear_bounded_mp_in(
                    word, Tracked(access), Tracked(reader), Tracked(loan),
                    Tracked(&entry_snap), Tracked(view),
                )
            };
            let next_head = head.wrapping_add(INCREMENT);
            proof {
                assert(INCREMENT == 2) by (compute);
                exact_wrapping_credit(head, head, INCREMENT, 2 * (reader@.ticket - 1), 2 * (reader@.ticket - 1));
            }
            self.head_word().sc_publish_head_bounded::<T, TaggedSlot<T>>(
                next_head, Tracked(access), Tracked(reader), Tracked(view),
            );
            let ghost batch = ReadBatch {
                ledger: access.ledger_id(),
                entered,
                entry: entry_cert,
                steps: seq![removal],
                stopped: removal.after,
                stop: None,
            };
            proof {
                window_producers_advance_refl(removal.after);
                assert(batch.steps.len() == 1);
                assert(batch.steps[0] == removal);
                assert(batch.items().len() == 1);
                assert(batch.items()[0] == removal.item());
                assert(batch.observes(access.queue_id(), access.capacity(), 1));
            }
            (Some(item), Ghost(batch), Tracked(Some(owned)), Ghost(None))
        } else {
            let ghost (stopped, empty_read) = empty_opt.unwrap();
            let ghost batch = ReadBatch {
                ledger: access.ledger_id(),
                entered,
                entry: entry_cert,
                steps: Seq::empty(),
                stopped,
                stop: stop_cert,
            };
            proof {
                assert(batch.steps.len() == 0);
                assert(batch.items().len() == 0);
                assert(batch.observes(access.queue_id(), access.capacity(), 1));
            }
            (None, Ghost(batch), Tracked(None), Ghost(Some(empty_read)))
        }
    }

    /// Drains up to `limit` published items into a pre-reserved `buffer` without unwinding.
    ///
    /// # Safety
    /// The caller must hold exclusive consumer access matching `reader` for this bounded core.
    #[inline(always)]
    pub(in crate::queues) unsafe fn sc_drain_bounded_into(
        &self,
        buffer: &mut Vec<T>,
        limit: usize,
        Tracked(access): Tracked<&BoundedMpAccess<T, TaggedSlot<T>>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(read_cred): Tracked<&QueueRead<'_>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: BoundedMpDrainIntoOutcome<T>)
        requires
            access.matches_core(self),
            old(buffer)@.len() + limit <= allocated_capacity(*old(buffer)),
            old(reader).id() == access.consumer_id(),
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            old(reader)@.at_published_head(),
            read_cred.id() == access.credential_id(),
            old(view)@.contains(old(reader)@.seen),
        ensures
            final(view)@.contains(old(view)@),
            final(reader).id() == old(reader).id(),
            0 <= old(reader)@.ticket,
            !final(reader)@.parked,
            final(reader)@.at_published_head(),
            final(view)@.contains(final(reader)@.seen),
            allocated_capacity(*final(buffer)) == allocated_capacity(*old(buffer)),
            out.0@.ledger == access.ledger_id(),
            out.0@.entered.head == old(reader)@.ticket,
            final(reader)@.ticket == old(reader)@.ticket + out.0@.steps.len(),
            out.0@.steps.len() > 0 ==> read_cred.within_tail(final(reader)@.ticket),
            out.0@.steps.len() < limit as nat && read_cred.visible(old(view)@) ==> read_cred.exhausted(final(reader)@.ticket),
            *read_cred is Fresh ==> out.0@.items().len() == 0,
            out.0@.observes(access.queue_id(), access.capacity(), limit as nat),
            final(buffer)@ == old(buffer)@ + out.0@.items().map_values(|item: Occurrence<T>| item.value),
            out.1@.map_values(|item: OwnsOccurrence<T>| item.occurrence()) == out.0@.items(),
            out.0@.released(out.1@),
            out.0@.steps.len() < limit as nat ==> out.2@.is_some(),
            out.2@ matches Some(empty_read) ==> {
                &&& empty_read.position == final(reader)@.ticket
                &&& empty_read.slot_index == access.key().life_key.index(final(reader)@.ticket)
                &&& empty_read.slot_index < access.slots().len()
                &&& empty_read.witnesses_empty(
                    access.slots()[empty_read.slot_index as int].link_location(),
                    TaggedSlot::<T>::link_vacancy(),
                )
                &&& empty_read.front_published_stamp.is_none() == out.0@.stopped.blocks_read()
            },
        opens_invariants [access.namespace()]
        no_unwind
    {
        proof { access.expose_key(); }
        let (Ghost(entered), Tracked(entry_cert), Tracked(mut cur_snap)) = QueueWord::sc_enter_bounded::<T, TaggedSlot<T>>(
            Tracked(access), Tracked(&*reader), Tracked(read_cred), Tracked(None), Tracked(&*view),
        );
        let ghost after_enter = view@;
        let mut head = self.head_word().sc_load_head_bounded::<T, TaggedSlot<T>>(
            Tracked(access), Tracked(&*reader), Tracked(view),
        );
        self.ring_config().slots_are_power_of_two();
        proof {
            ThreadView::contains_trans(view@, after_enter, access.allocation_view());
            ThreadView::contains_trans(view@, after_enter, reader@.seen);
            if read_cred.visible(old(view)@) {
                read_cred.carry(view@, old(view)@);
            }
        }

        let mut total: usize = 0;
        let ghost mut steps: Seq<Removal<T>> = Seq::empty();
        let tracked mut owned_seq: Seq<OwnsOccurrence<T>> = Seq::tracked_empty();
        let ghost mut stopped_win: Window<T> = entered;
        let tracked mut stop_cert: Option<QueueEvent> = None;
        let ghost mut empty_obs: Option<EmptyFrontRead<u8>> = None;

        while total < limit
            invariant_except_break
                stopped_win == cur_snap.1@,
                stop_cert.is_none(),
                empty_obs.is_none(),
            invariant
                access.matches_core(self),
                access.key().key_valid(),
                total <= limit,
                steps.len() == total as nat,
                owned_seq.len() == total as nat,
                forall|i: int| 0 <= i < owned_seq.len() ==> #[trigger] owned_seq[i].removed_at(
                    access.ledger_id(), steps[i].before.head),
                allocated_capacity(*buffer) == allocated_capacity(*old(buffer)),
                old(buffer)@.len() + limit <= allocated_capacity(*old(buffer)),
                buffer@ == old(buffer)@ + steps.map_values(|r: Removal<T>| r.item().value),
                owned_seq.map_values(|o: OwnsOccurrence<T>| o.occurrence())
                    == steps.map_values(|r: Removal<T>| r.item()),
                reader.id() == access.consumer_id(),
                !reader@.parked,
                !reader@.loaned(),
                !reader@.claimed(),
                0 <= reader@.ticket,
                reader@.ticket == old(reader)@.ticket + steps.len(),
                entered.head == old(reader)@.ticket,
                steps.len() > 0 ==> read_cred.within_tail(reader@.ticket),
                represents(head, 2 * reader@.ticket),
                view@.contains(old(view)@),
                view@.contains(reader@.seen),
                view@.contains(access.allocation_view()),
                exists|shift: nat| shift <= 30 && self.ring_layout().slots() == #[trigger] vstd::arithmetic::power2::pow2(shift),
                read_cred.id() == access.credential_id(),
                *read_cred is Fresh ==> total == 0,
                entered.valid(),
                entered.queue == access.queue_id(),
                entered.capacity == access.capacity(),
                entry_cert.attests(
                    access.ledger_id(),
                    crate::queues::verus::ownership::LedgerEvent::Read { observed: entered.identities_only() },
                ),
                window_snap_valid(cur_snap, access.key().win_log),
                cur_snap.1@.valid(),
                cur_snap.1@.queue == access.queue_id(),
                cur_snap.1@.capacity == access.capacity(),
                cur_snap.1@.head == reader@.ticket as nat,
                if steps.len() == 0 {
                    cur_snap.1@ == entered
                } else {
                    cur_snap.1@ == steps.last().after
                },
                forall|i: int| 0 <= i < steps.len() ==> {
                    let step = #[trigger] steps[i];
                    &&& step.transfers(access.ledger_id(), access.queue_id(), access.capacity())
                    &&& if i == 0 {
                        entered.producers_advance(step.before)
                    } else {
                        steps[i - 1].after.producers_advance(step.before)
                    }
                },
            ensures
                stop_cert.is_none() ==> total == limit && stopped_win == cur_snap.1@ && empty_obs.is_none(),
                stop_cert.is_some() ==> {
                    &&& total < limit
                    &&& read_cred.visible(old(view)@) ==> read_cred.exhausted(reader@.ticket)
                    &&& cur_snap.1@.producers_advance(stopped_win)
                    &&& stopped_win.valid()
                    &&& stopped_win.queue == access.queue_id()
                    &&& stopped_win.capacity == access.capacity()
                    &&& stopped_win.head == reader@.ticket as nat
                    &&& stop_cert.unwrap().attests(
                        access.ledger_id(),
                        crate::queues::verus::ownership::LedgerEvent::ObservedEmpty {
                            empty_observed: stopped_win.identities_only(),
                        },
                    )
                    &&& empty_obs matches Some(empty_read) && {
                        &&& empty_read.position == reader@.ticket
                        &&& empty_read.slot_index == access.key().life_key.index(reader@.ticket)
                        &&& empty_read.slot_index < access.slots().len()
                        &&& empty_read.witnesses_empty(
                            access.slots()[empty_read.slot_index as int].link_location(),
                            TaggedSlot::<T>::link_vacancy(),
                        )
                        &&& empty_read.front_published_stamp.is_none() == stopped_win.blocks_read()
                    }
                },
            decreases limit - total,
        {
            proof {
                access.expose_key();
                self.index_matches_ticket(head, reader@.ticket);
                access.key().life_key.index_is_mod(reader@.ticket);
            }
            // SAFETY: The caller holds exclusive consumer access to the stationary bounded head chunk.
            let slot = unsafe {
                self.bounded_mp_head_slot(head, Ghost(access.binding()), Tracked(&*view))
            };
            let ghost v_before_obs = view@;
            // SAFETY: `reader` owns the front slot position for this bounded core.
            let (word_opt, Tracked(loan_opt), Ghost(empty_opt), Tracked(cert_opt), Tracked(_stop_snap)) = unsafe {
                slot.observe_bounded_mp(
                    Tracked(access), Tracked(reader), Tracked(read_cred),
                    Tracked(&cur_snap), Tracked(view),
                )
            };
            proof {
                ThreadView::contains_trans(view@, v_before_obs, old(view)@);
                if read_cred.visible(old(view)@) {
                    read_cred.carry(v_before_obs, old(view)@);
                }
                ThreadView::contains_trans(view@, v_before_obs, access.allocation_view());
            }
            let Some(word) = word_opt else {
                proof {
                    let (sw, er) = empty_opt.unwrap();
                    stopped_win = sw;
                    stop_cert = cert_opt;
                    empty_obs = Some(er);
                }
                break;
            };
            let tracked loan = loan_opt.tracked_unwrap();
            let ghost v_before_clr = view@;
            // SAFETY: `loan` grants exclusive read and clear custody of this published front slot.
            let (item, Ghost(removal), Tracked(next_snap), Tracked(owned)) = unsafe {
                slot.clear_bounded_mp_in(
                    word, Tracked(access), Tracked(reader), Tracked(loan),
                    Tracked(&cur_snap), Tracked(view),
                )
            };
            vec_push_reserved(buffer, item);
            let old_head = head;
            head = old_head.wrapping_add(INCREMENT);
            total += 1;
            proof {
                assert(INCREMENT == 2) by (compute);
                exact_wrapping_credit(old_head, old_head, INCREMENT, 2 * (reader@.ticket - 1), 2 * (reader@.ticket - 1));
                ThreadView::contains_trans(view@, v_before_clr, old(view)@);
                ThreadView::contains_trans(view@, v_before_clr, access.allocation_view());
                if *read_cred is Fresh {
                    // Fresh implies entered.slots.len() == 0, and cur_snap == entered with
                    // producers_advance(removal.before), while activated is None so end == 0.
                    assert(false);
                }
                let ghost prev_steps = steps;
                let ghost prev_owned = owned_seq;
                steps = prev_steps.push(removal);
                owned_seq.tracked_push(owned);
                assert forall|i: int| 0 <= i < owned_seq.len() implies #[trigger] owned_seq[i].removed_at(
                    access.ledger_id(), steps[i].before.head) by {
                    if i < prev_owned.len() {
                        assert(owned_seq[i] == prev_owned[i]);
                    }
                }
                cur_snap = next_snap;
                stopped_win = next_snap.1@;
                assert(steps.map_values(|r: Removal<T>| r.item().value)
                    =~= prev_steps.map_values(|r: Removal<T>| r.item().value).push(item));
                assert(buffer@ =~= old(buffer)@ + steps.map_values(|r: Removal<T>| r.item().value));
                assert(owned_seq.map_values(|o: OwnsOccurrence<T>| o.occurrence())
                    =~= prev_owned.map_values(|o: OwnsOccurrence<T>| o.occurrence()).push(removal.item()));
                assert(steps.map_values(|r: Removal<T>| r.item())
                    =~= prev_steps.map_values(|r: Removal<T>| r.item()).push(removal.item()));
            }
        }

        let ghost v_before_pub = view@;
        self.head_word().sc_publish_head_bounded::<T, TaggedSlot<T>>(
            head, Tracked(access), Tracked(reader), Tracked(view),
        );
        proof {
            ThreadView::contains_trans(view@, v_before_pub, old(view)@);
        }
        let ghost batch = ReadBatch {
            ledger: access.ledger_id(),
            entered,
            entry: entry_cert,
            steps,
            stopped: stopped_win,
            stop: stop_cert,
        };
        proof {
            if stop_cert.is_none() {
                assert(total == limit);
                if steps.len() == 0 {
                    window_producers_advance_refl(entered);
                } else {
                    window_producers_advance_refl(steps.last().after);
                }
            }
            assert(batch.items().map_values(|item: Occurrence<T>| item.value)
                =~= steps.map_values(|r: Removal<T>| r.item().value));
            assert(buffer@ =~= old(buffer)@ + batch.items().map_values(|item: Occurrence<T>| item.value));
            assert(owned_seq.map_values(|o: OwnsOccurrence<T>| o.occurrence()) =~= batch.items());
            assert(batch.observes(access.queue_id(), access.capacity(), limit as nat));
        }
        (Ghost(batch), Tracked(owned_seq), Ghost(empty_obs))
    }
}

impl<T, S: BoundedMpSlot<T>> Core<T, S> {
    /// Polls one item from any bounded multi-producer core (tagged or compact).
    ///
    /// # Safety
    /// The caller must hold exclusive consumer access matching `reader` for this bounded core.
    #[inline(always)]
    pub(in crate::queues) unsafe fn sc_poll_bounded(
        &self,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(read_cred): Tracked<&QueueRead<'_>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: BoundedMpPollOutcome<T, S>)
        requires
            access.matches_core(self),
            old(reader).id() == access.consumer_id(),
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            old(reader)@.at_published_head(),
            read_cred.id() == access.credential_id(),
            old(view)@.contains(old(reader)@.seen),
        ensures
            final(view)@.contains(old(view)@),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            final(reader)@.at_published_head(),
            old(reader)@.published <= final(reader)@.published,
            final(view)@.contains(final(reader)@.seen),
            *read_cred is Fresh ==> out.0.is_none(),
            out.1@.ledger == access.ledger_id(),
            out.1@.observes(access.queue_id(), access.capacity(), 1),
            out.1@.items().len() == out.0.is_some() as nat,
            out.2@.is_some() == out.0.is_some(),
            out.3@.is_some() == out.0.is_none(),
            out.0 matches Some(value) ==> {
                &&& out.2@.unwrap().occurrence().value == value
                &&& out.1@.items()[0] == out.2@.unwrap().occurrence()
                &&& out.2@.unwrap().removed_at(access.ledger_id(), out.1@.steps[0].before.head)
            },
            out.3@ matches Some(empty_read) ==> {
                &&& empty_read.position == final(reader)@.ticket
                &&& empty_read.slot_index == access.key().life_key.index(final(reader)@.ticket)
                &&& empty_read.slot_index < access.slots().len()
                &&& empty_read.witnesses_empty(
                    access.slots()[empty_read.slot_index as int].link_location(),
                    S::link_vacancy(),
                )
                &&& empty_read.front_published_stamp.is_none() == out.1@.stopped.blocks_read()
            },
        opens_invariants any
        no_unwind
    {
        proof { access.expose_key(); }
        let (Ghost(entered), Tracked(entry_cert), Tracked(entry_snap)) = QueueWord::sc_enter_bounded::<T, S>(
            Tracked(access), Tracked(&*reader), Tracked(read_cred), Tracked(None), Tracked(&*view),
        );
        let ghost after_enter = view@;
        let head = self.head_word().sc_load_head_bounded::<T, S>(
            Tracked(access), Tracked(&*reader), Tracked(view),
        );
        self.ring_config().slots_are_power_of_two();
        proof {
            self.index_matches_ticket(head, reader@.ticket);
            access.key().life_key.index_is_mod(reader@.ticket);
            ThreadView::contains_trans(view@, after_enter, access.allocation_view());
            ThreadView::contains_trans(view@, after_enter, reader@.seen);
        }
        // SAFETY: The caller holds exclusive consumer access to the stationary bounded head chunk.
        let slot = unsafe {
            self.bounded_mp_head_slot(head, Ghost(access.binding()), Tracked(&*view))
        };
        // SAFETY: `reader` owns the front slot position for this bounded core.
        let (word_opt, Tracked(loan_opt), Ghost(empty_opt), Tracked(stop_cert), Tracked(_stop_snap)) = unsafe {
            slot.observe_bounded_mp(
                Tracked(access), Tracked(reader), Tracked(read_cred),
                Tracked(&entry_snap), Tracked(view),
            )
        };
        if let Some(word) = word_opt {
            let tracked loan = loan_opt.tracked_unwrap();
            // SAFETY: `loan` grants exclusive read and clear custody of this published front slot.
            let (item, Ghost(removal), Tracked(_after_snap), Tracked(owned)) = unsafe {
                slot.clear_bounded_mp(
                    word, Tracked(access), Tracked(reader), Tracked(loan),
                    Tracked(&entry_snap), Tracked(view),
                )
            };
            let next_head = head.wrapping_add(INCREMENT);
            proof {
                assert(INCREMENT == 2) by (compute);
                exact_wrapping_credit(head, head, INCREMENT, 2 * (reader@.ticket - 1), 2 * (reader@.ticket - 1));
            }
            self.head_word().sc_publish_head_bounded::<T, S>(
                next_head, Tracked(access), Tracked(reader), Tracked(view),
            );
            let ghost batch = ReadBatch {
                ledger: access.ledger_id(),
                entered,
                entry: entry_cert,
                steps: seq![removal],
                stopped: removal.after,
                stop: None,
            };
            proof {
                window_producers_advance_refl(removal.after);
                assert(batch.steps.len() == 1);
                assert(batch.steps[0] == removal);
                assert(batch.items().len() == 1);
                assert(batch.items()[0] == removal.item());
                assert(batch.observes(access.queue_id(), access.capacity(), 1));
            }
            (Some(item), Ghost(batch), Tracked(Some(owned)), Ghost(None))
        } else {
            let ghost (stopped, empty_read) = empty_opt.unwrap();
            let ghost batch = ReadBatch {
                ledger: access.ledger_id(),
                entered,
                entry: entry_cert,
                steps: Seq::empty(),
                stopped,
                stop: stop_cert,
            };
            proof {
                assert(batch.steps.len() == 0);
                assert(batch.items().len() == 0);
                assert(batch.observes(access.queue_id(), access.capacity(), 1));
            }
            (None, Ghost(batch), Tracked(None), Ghost(Some(empty_read)))
        }
    }

    /// Drains and drops up to `limit` published items, committing the consumer head even on unwind.
    ///
    /// # Safety
    /// The caller must hold exclusive consumer access matching `reader` for this bounded core.
    #[inline(always)]
    #[verifier::spinoff_prover]
    #[allow(clippy::too_many_arguments, reason = "ghost receipts erase from native Rust")]
    pub(in crate::queues) unsafe fn sc_drain_bounded_drop(
        &self,
        limit: u64,
        Tracked(access): Tracked<&BoundedMpAccess<T, S>>,
        Tracked(reader): Tracked<&mut PhysicalReader>,
        Tracked(read_cred): Tracked<&QueueRead<'_>>,
        Tracked(prev_snap): Tracked<Option<&WindowSnap<T>>>,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> (out: BoundedMpDrainDropOutcome<T, S>)
        requires
            access.matches_core(self),
            old(reader).id() == access.consumer_id(),
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            old(reader)@.at_published_head(),
            read_cred.id() == access.credential_id(),
            old(view)@.contains(old(reader)@.seen),
            prev_snap matches Some(snap) ==> {
                &&& window_snap_valid(*snap, access.key().win_log)
                &&& snap.1@.head == old(reader)@.ticket as nat
            },
        ensures
            final(view)@.contains(old(view)@),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            final(reader)@.at_published_head(),
            old(reader)@.published <= final(reader)@.published,
            final(view)@.contains(final(reader)@.seen),
            out.0 as nat == out.1@.steps.len(),
            out.1@.disposed(out.4@),
            out.1@.entered.head == old(reader)@.ticket,
            final(reader)@.ticket == old(reader)@.ticket + out.1@.steps.len(),
            out.0 < limit && read_cred.visible(old(view)@) ==> read_cred.exhausted(final(reader)@.ticket),
            out.1@.ledger == access.ledger_id(),
            *read_cred is Fresh ==> out.1@.items().len() == 0 && out.0 == 0,
            out.1@.observes(access.queue_id(), access.capacity(), limit as nat),
            prev_snap matches Some(snap) ==> snap.1@.producers_advance(out.1@.entered),
            window_snap_valid(out.2@, access.key().win_log),
            out.2@.1@ == out.1@.stopped,
            out.2@.1@.head == final(reader)@.ticket as nat,
            (out.0 < limit) == out.3@.is_some(),
            out.3@ matches Some(empty_read) ==> {
                &&& empty_read.position == final(reader)@.ticket
                &&& empty_read.slot_index == access.key().life_key.index(final(reader)@.ticket)
                &&& empty_read.slot_index < access.slots().len()
                &&& empty_read.witnesses_empty(
                    access.slots()[empty_read.slot_index as int].link_location(),
                    S::link_vacancy(),
                )
                &&& empty_read.front_published_stamp.is_none() == out.1@.stopped.blocks_read()
            },
        opens_invariants any
    {
        proof { access.expose_key(); }
        let (Ghost(entered), Tracked(entry_cert), Tracked(mut cur_snap)) = QueueWord::sc_enter_bounded::<T, S>(
            Tracked(access), Tracked(&*reader), Tracked(read_cred), Tracked(prev_snap), Tracked(&*view),
        );
        let ghost after_enter = view@;
        let initial_head = self.head_word().sc_load_head_bounded::<T, S>(
            Tracked(access), Tracked(&*reader), Tracked(view),
        );
        self.ring_config().slots_are_power_of_two();
        proof {
            ThreadView::contains_trans(view@, after_enter, access.allocation_view());
            ThreadView::contains_trans(view@, after_enter, reader@.seen);
        }

        let mut commit = BoundedHeadCommit {
            cell: self.head_word(),
            head: initial_head,
        };
        let mut total: u64 = 0;
        let ghost mut steps: Seq<Removal<T>> = Seq::empty();
        let tracked mut retired: Seq<Retired<T>> = Seq::tracked_empty();
        let ghost mut stopped_win: Window<T> = entered;
        let tracked mut stop_cert: Option<QueueEvent> = None;
        let ghost mut empty_obs: Option<EmptyFrontRead<S::MarkerWord>> = None;

        while total < limit
            invariant_except_break
                stopped_win == cur_snap.1@,
                stop_cert.is_none(),
                empty_obs.is_none(),
                if steps.len() == 0 {
                    cur_snap.1@ == entered
                } else {
                    cur_snap.1@ == steps.last().after
                },
            invariant
                access.matches_core(self),
                access.key().key_valid(),
                total <= limit,
                steps.len() == total as nat,
                entered.head == old(reader)@.ticket,
                reader@.ticket == old(reader)@.ticket + steps.len(),
                retired.len() == steps.len(),
                forall|i: int| 0 <= i < retired.len() ==>
                    #[trigger] retired[i].removed_at(access.ledger_id(), steps[i].before.head, steps[i].item()),
                reader.id() == access.consumer_id(),
                !reader@.parked,
                !reader@.loaned(),
                !reader@.claimed(),
                0 <= reader@.ticket,
                old(reader)@.published <= reader@.ticket,
                represents(commit.head, 2 * reader@.ticket),
                view@.contains(old(view)@),
                view@.contains(reader@.seen),
                view@.contains(access.allocation_view()),
                exists|shift: nat| shift <= 30 && self.ring_layout().slots() == #[trigger] vstd::arithmetic::power2::pow2(shift),
                read_cred.id() == access.credential_id(),
                *read_cred is Fresh ==> total == 0,
                entered.valid(),
                entered.queue == access.queue_id(),
                entered.capacity == access.capacity(),
                entry_cert.attests(
                    access.ledger_id(),
                    crate::queues::verus::ownership::LedgerEvent::Read { observed: entered.identities_only() },
                ),
                window_snap_valid(cur_snap, access.key().win_log),
                cur_snap.1@.valid(),
                cur_snap.1@.queue == access.queue_id(),
                cur_snap.1@.capacity == access.capacity(),
                cur_snap.1@.head == reader@.ticket as nat,
                forall|i: int| 0 <= i < steps.len() ==> {
                    let step = #[trigger] steps[i];
                    &&& step.transfers(access.ledger_id(), access.queue_id(), access.capacity())
                    &&& if i == 0 {
                        entered.producers_advance(step.before)
                    } else {
                        steps[i - 1].after.producers_advance(step.before)
                    }
                },
            ensures
                cur_snap.1@ == stopped_win,
                stop_cert.is_none() ==> {
                    &&& total == limit
                    &&& empty_obs.is_none()
                    &&& if steps.len() == 0 {
                        stopped_win == entered
                    } else {
                        stopped_win == steps.last().after
                    }
                },
                stop_cert.is_some() ==> {
                    &&& total < limit
                    &&& read_cred.visible(old(view)@) ==> read_cred.exhausted(reader@.ticket)
                    &&& if steps.len() == 0 {
                        entered.producers_advance(stopped_win)
                    } else {
                        steps.last().after.producers_advance(stopped_win)
                    }
                    &&& stop_cert.unwrap().attests(
                        access.ledger_id(),
                        crate::queues::verus::ownership::LedgerEvent::ObservedEmpty {
                            empty_observed: stopped_win.identities_only(),
                        },
                    )
                    &&& empty_obs matches Some(empty_read) && {
                        &&& empty_read.position == reader@.ticket
                        &&& empty_read.slot_index == access.key().life_key.index(reader@.ticket)
                        &&& empty_read.slot_index < access.slots().len()
                        &&& empty_read.witnesses_empty(
                            access.slots()[empty_read.slot_index as int].link_location(),
                            S::link_vacancy(),
                        )
                        &&& empty_read.front_published_stamp.is_none() == stopped_win.blocks_read()
                    }
                },
            decreases limit - total,
        {
            proof {
                access.expose_key();
                self.index_matches_ticket(commit.head, reader@.ticket);
                access.key().life_key.index_is_mod(reader@.ticket);
            }
            // SAFETY: The caller holds exclusive consumer access to the stationary bounded head chunk.
            let slot = unsafe {
                self.bounded_mp_head_slot(commit.head, Ghost(access.binding()), Tracked(&*view))
            };
            let ghost v_before_obs = view@;
            // SAFETY: `reader` owns the front slot position for this bounded core.
            let (word_opt, Tracked(loan_opt), Ghost(empty_opt), Tracked(cert_opt), Tracked(stop_snap_opt)) = unsafe {
                slot.observe_bounded_mp(
                    Tracked(access), Tracked(reader), Tracked(read_cred),
                    Tracked(&cur_snap), Tracked(view),
                )
            };
            proof {
                ThreadView::contains_trans(view@, v_before_obs, old(view)@);
                if read_cred.visible(old(view)@) {
                    read_cred.carry(v_before_obs, old(view)@);
                }
                ThreadView::contains_trans(view@, v_before_obs, access.allocation_view());
            }
            let Some(word) = word_opt else {
                proof {
                    let (sw, er) = empty_opt.unwrap();
                    stopped_win = sw;
                    stop_cert = cert_opt;
                    cur_snap = stop_snap_opt.tracked_unwrap();
                    empty_obs = Some(er);
                }
                break;
            };
            let tracked loan = loan_opt.tracked_unwrap();
            let ghost v_before_clr = view@;
            // SAFETY: `loan` grants exclusive read and clear custody of this published front slot.
            let (item, Ghost(removal), Tracked(next_snap), Tracked(_owned)) = unsafe {
                slot.clear_bounded_mp(
                    word, Tracked(access), Tracked(reader), Tracked(loan),
                    Tracked(&cur_snap), Tracked(view),
                )
            };
            // Advance before dropping so an unwinding item destructor commits this consumed item.
            let old_head = commit.head;
            commit.head = old_head.wrapping_add(INCREMENT);
            total += 1;
            let _dropped = crate::cleanup::drop_value(item);
            proof {
                assert(INCREMENT == 2) by (compute);
                exact_wrapping_credit(old_head, old_head, INCREMENT, 2 * (reader@.ticket - 1), 2 * (reader@.ticket - 1));
                ThreadView::contains_trans(view@, v_before_clr, old(view)@);
                ThreadView::contains_trans(view@, v_before_clr, access.allocation_view());
                if *read_cred is Fresh {
                    assert(false);
                }
                let ghost previous = retired;
                let ghost previous_steps = steps;
                steps = steps.push(removal);
                retired.tracked_push(Retired::from_checkout(_owned, access.ledger_id()));
                assert forall|i: int| 0 <= i < retired.len() implies
                    #[trigger] retired[i].removed_at(access.ledger_id(), steps[i].before.head, steps[i].item()) by {
                    if i < previous.len() {
                        assert(previous[i] == retired[i]);
                        assert(previous_steps[i] == steps[i]);
                    }
                }
                cur_snap = next_snap;
                stopped_win = next_snap.1@;
            }
        }

        let final_head = commit.head;
        let ghost v_before_pub = view@;
        self.head_word().sc_publish_head_bounded::<T, S>(
            final_head, Tracked(access), Tracked(reader), Tracked(view),
        );
        forget_bounded_head_commit(commit);
        proof {
            ThreadView::contains_trans(view@, v_before_pub, old(view)@);
        }
        let ghost batch = ReadBatch {
            ledger: access.ledger_id(),
            entered,
            entry: entry_cert,
            steps,
            stopped: stopped_win,
            stop: stop_cert,
        };
        proof {
            if stop_cert.is_none() {
                assert(total == limit);
                if steps.len() == 0 {
                    window_producers_advance_refl(entered);
                } else {
                    window_producers_advance_refl(steps.last().after);
                }
            }
            assert(batch.observes(access.queue_id(), access.capacity(), limit as nat));
        }
        (total, Ghost(batch), Tracked(cur_snap), Ghost(empty_obs), Tracked(retired))
    }
}

} // verus!
