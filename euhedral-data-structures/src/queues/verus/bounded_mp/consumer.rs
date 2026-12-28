// verus: proven
//! Consumer entry, head sampling/publication, and slot observe/clear transitions for bounded
//! multi-producer queues.

use super::logs::{
    WindowSnap, counter_log_preserve, window_log_advance, window_log_relates, window_log_snapshot,
    window_log_valid, window_remove_facts, window_snap_valid,
};
use super::state::{
    BoundedMpAccess, BoundedMpKey, BoundedMpPred, BoundedMpState, CounterLogs, CounterMeta,
    CounterWords, LedgerState, MpLife, MpLifeParts, MpLifeReader, counter_logs_inv,
    counter_words_inv, expose_pred, full_window, ledger_inv, life_inv,
};
use crate::queues::chunk::SlotStorage;
use crate::queues::chunk::bounded_mp_slot::{BoundedMpSlotSpec, LinkWord};
use crate::queues::chunk::empty_slots::sealed::Sealed;
use crate::queues::consumer_reader::{PhysicalReader, ReaderProgress};
use crate::queues::queue_utils::RESIZING;
use crate::queues::sp_access::verus::multi_producer::{head_append_keeps, head_covered};
use crate::queues::sp_access::verus::{HeadRight, MpEpochHistory, MpTailHistory};
use crate::queues::verus::bounded_reuse_view::{
    SlotRetirement, carry_after_head_release, clear_before_head_commit, head_carries,
};
use crate::queues::verus::front_history::{FrontMessage, classify_acquire};
use crate::queues::verus::growing_physical::life::{Hold, Life, PosState, seen_at};
use crate::queues::verus::ownership::{
    LedgerEvent, Occurrence, OwnsOccurrence, QueueEvent, QueueRead, Removal, Window,
    fresh_contradicts_shared,
};
use crate::queues::verus::sp_credit::{represents, sees_latest};
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, load_relaxed,
    store_relaxed, store_release,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) type ConsumerRest<T, S> = (
    LedgerState<T>,
    (
        (CounterWords, (CounterLogs, CounterMeta)),
        (MpLifeReader<T, S>, GhostVarAuth<ReaderProgress>),
    ),
);

/// Physical Acquire observation of an empty front slot word.
pub ghost struct EmptyFrontRead<W> {
    pub position: int,
    pub slot_index: usize,
    pub cell: CellId,
    pub point: AtomicPointsTo<W>,
    pub empty_stamp: nat,
    pub front_published_stamp: Option<nat>,
    pub load: LoadData,
    pub word: W,
    pub start: ThreadView,
    pub after: ThreadView,
}

impl<W> EmptyFrontRead<W> {
    /// Whether this observation proves an Acquire load of `expected_cell` read `vacancy` at `empty_stamp`,
    /// and that any already-published front slot at this position had a timestamp strictly beyond `start`.
    pub open spec fn witnesses_empty(self, expected_cell: CellId, vacancy: W) -> bool {
        &&& self.cell == expected_cell
        &&& self.point.loc() == expected_cell
        &&& self.word == vacancy
        &&& self.load.order == Ordering::Acquire
        &&& self.load.timestamp == self.empty_stamp
        &&& load_acquire(self.point, self.start, self.after, self.word, self.load.timestamp, self.load.message_view)
        &&& self.point.hist().get_value(self.empty_stamp) == Some(vacancy)
        &&& self.point.get_timestamp(self.start) == Some(self.empty_stamp)
        &&& (self.front_published_stamp matches Some(pub_stamp) ==> {
            &&& self.empty_stamp < pub_stamp
            &&& self.point.hist().contains_timestamp(pub_stamp)
        })
    }
}

/// Receipt handed from a successful Acquire observation of a published front slot to its clear.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct LoanReceipt<T, S: SlotStorage<T>> {
    pub ghost position: int,
    pub ghost slot_index: usize,
    pub ghost word: S::MarkerWord,
    pub ghost tag: AtomicPointsTo<S::MarkerWord>,
    pub ghost msg: FrontMessage<S::MarkerWord>,
    pub ghost occ: Occurrence<T>,
    pub loan_snap: WindowSnap<T>,
    pub parts: S::PublishedParts,
}

impl<T, S: SlotStorage<T>> LoanReceipt<T, S> {
    pub(in crate::queues) open spec fn valid(
        self, access: &BoundedMpAccess<T, S>, reader: PhysicalReader,
    ) -> bool {
        let key = access.key();
        &&& self.position == reader@.ticket
        &&& 0 <= self.position
        &&& self.slot_index == key.life_key.index(self.position)
        &&& self.slot_index < key.slots.len()
        &&& reader@.loan_floor == Some((self.msg.stamp, reader@.seen))
        &&& self.word == self.msg.word
        &&& reader@.seen.contains(self.msg.message)
        &&& reader@.seen.contains(S::parts_thread_view(self.parts))
        &&& S::packed_records(key.slots, self.slot_index, self.parts, self.tag, self.msg)
        &&& self.occ.value == S::packed_item(self.parts)
        &&& window_snap_valid(self.loan_snap, key.win_log)
        &&& self.loan_snap.1@.head == self.position as nat
        &&& self.loan_snap.1@.slots.len() > 0
        &&& self.loan_snap.1@.slots[0].item == self.occ
    }

    pub(in crate::queues) proof fn take_parts(tracked self)
        -> (tracked out: (S::PublishedParts, WindowSnap<T>))
        ensures out.0 == self.parts, out.1 == self.loan_snap,
    {
        (self.parts, self.loan_snap)
    }
}

pub(in crate::queues) type HeadStoreRest<T, S> = (
    LedgerState<T>,
    (
        (
            (
                (AtomicPointsTo<i64>, Ghost<MpTailHistory>),
                (AtomicPointsTo<i64>, Ghost<MpEpochHistory>),
            ),
            (Ghost<Map<nat, int>>, Ghost<nat>),
        ),
        (CounterLogs, CounterMeta),
        (MpLifeParts<T, S>, (MpLifeReader<T, S>, GhostVarAuth<ReaderProgress>)),
    ),
);

#[allow(private_bounds, reason = "bounded multi-producer slot spec stays inside crate::queues")]
impl<T, S: SlotStorage<T>> BoundedMpAccess<T, S> {
    /// Opens a consumer batch on the queue ledger and proves the reader's view covers startup.
    pub(in crate::queues) proof fn finish_sc_enter(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        tracked reader: &PhysicalReader,
        tracked read_cred: Option<&QueueRead<'_>>,
        tracked prev_snap: Option<&WindowSnap<T>>,
        seen: ThreadView,
    ) -> (tracked out: (BoundedMpState<T, S>, Ghost<Window<T>>, QueueEvent, WindowSnap<T>))
        requires
            BoundedMpPred::inv(self.key(), state),
            reader.id() == self.consumer_id(),
            !reader@.parked,
            !reader@.loaned(),
            reader@.at_published_head(),
            read_cred matches Some(rc) ==> rc.id() == self.credential_id(),
            seen.contains(reader@.seen),
            prev_snap matches Some(snap) ==> {
                &&& window_snap_valid(*snap, self.key().win_log)
                &&& snap.1@.head == reader@.ticket as nat
            },
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            seen.contains(self.allocation_view()),
            seen.contains(self.base_view()),
            out.1@.valid(),
            out.1@.queue == self.queue_id(),
            out.1@.capacity == self.capacity(),
            0 <= reader@.ticket,
            out.1@.head == reader@.ticket as nat,
            read_cred matches Some(rc) ==> (*rc is Fresh ==> out.1@.slots.len() == 0),
            out.2.attests(self.ledger_id(), LedgerEvent::Read { observed: out.1@.identities_only() }),
            window_snap_valid(out.3, self.key().win_log),
            out.3.1@ == out.1@,
            prev_snap matches Some(snap) ==> snap.1@.producers_advance(out.1@),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(life_inv);
        reveal(ledger_inv);
        let tracked (((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (mut win_log, Ghost(items)))),
            (counters, life_state)) = state;
        let ghost life = Life::from_parts(life_state.0);
        life_state.1.1.agree(reader);
        assert(life.consumed == reader@.ticket);
        assert(0 <= life.consumed);

        ThreadView::contains_trans(seen, reader@.seen, life.floor);
        ThreadView::contains_trans(seen, life.floor, key.base_view);
        ThreadView::contains_trans(seen, key.base_view, key.allocation_view);

        if let Some(rc) = read_cred {
            if let QueueRead::Fresh(fresh) = *rc {
                fresh.id_is_instance();
                if let Some(tok) = &activated {
                    fresh_contradicts_shared(fresh, tok);
                    assert(false);
                }
                assert(life.consumed == 0 && life.end == 0);
            }
        }

        let ghost cur = full_window(key, life, items);
        if let Some(snap) = prev_snap {
            window_log_relates(&mut win_log, &self.win_log, snap, cur);
            assert(snap.1@.producers_advance(cur));
        }

        let tracked ev = self.ledger.observe(&ledger_window);
        let tracked cert_out = QueueEvent::from_token(ev);
        let tracked snap_out = window_log_snapshot(&mut win_log, &self.win_log, cur);

        let tracked new_state = (
            ((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (win_log, Ghost(items)))),
            (counters, life_state),
        );
        expose_pred(key, new_state);
        (new_state, Ghost(cur), cert_out, snap_out)
    }

    pub(in crate::queues) proof fn finish_sc_load_head(
        tracked &self,
        tracked state: &BoundedMpState<T, S>,
        tracked reader: &PhysicalReader,
        val: i64,
        load: LoadData,
        old_view: ThreadView,
        new_view: ThreadView,
    )
        requires
            BoundedMpPred::inv(self.key(), *state),
            reader.id() == self.consumer_id(),
            !reader@.parked,
            reader@.at_published_head(),
            old_view.contains(reader@.seen),
            load.order == Ordering::Relaxed,
            load_relaxed(state.1.0.0.1.1.0, old_view, new_view, val, load.timestamp, load.message_view),
        ensures
            represents(val, 2 * reader@.ticket),
            0 <= reader@.published,
            reader@.seen.contains(self.base_view()),
            reader@.seen.contains(self.allocation_view()),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, *state);
        reveal(life_inv);
        reveal(counter_words_inv);
        HeadRight::original_word(state.1.0.0.1.1);
        state.1.1.1.1.agree(reader);
        let ghost head = HeadRight::from_parts(state.1.0.0.1.1);
        let ghost life = Life::from_parts(state.1.1.0);
        ThreadView::contains_trans(reader@.seen, life.floor, key.base_view);
        ThreadView::contains_trans(reader@.seen, key.base_view, key.allocation_view);
        head.word().get_timestamp_monotonic(old_view, reader@.seen);
        assert(head.word().hist().contains_timestamp(load.timestamp));
        assert(head.tip() <= load.timestamp);
        assert(load.timestamp == head.tip());
        assert(represents(val, head.positions()[head.tip()]));
        assert(head.positions()[head.tip()] == 2 * reader@.ticket);
    }

    #[verifier::spinoff_prover]
    proof fn finish_publish_head_proof(
        tracked &self,
        key: BoundedMpKey<T, S>,
        head_val: i64,
        old_view: ThreadView,
        new_view: ThreadView,
        store: StoreData,
        tail_pair: (AtomicPointsTo<i64>, Ghost<MpTailHistory>),
        epoch_pair: (AtomicPointsTo<i64>, Ghost<crate::queues::sp_access::verus::MpEpochHistory>),
        old_head_parts: crate::queues::sp_access::verus::HeadParts,
        tracked new_head_pt: AtomicPointsTo<i64>,
        tracked head_log: &mut super::logs::CounterLog,
        tail_log: super::logs::CounterLog,
        epoch_log: super::logs::CounterLog,
        meta: CounterMeta,
        life: MpLife<T, S>,
        tracked consumer_auth: &mut GhostVarAuth<ReaderProgress>,
        tracked reader: &mut PhysicalReader,
        life_reader: MpLifeReader<T, S>,
        life_parts: MpLifeParts<T, S>,
    ) -> (tracked out: crate::queues::sp_access::verus::HeadParts)
        requires
            key == self.key(),
            key.key_valid(),
            self.head_log == key.head_log,
            life == Life::from_parts(life_parts),
            old(reader).id() == key.consumer_id,
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            !old(reader)@.claimed(),
            represents(head_val, 2 * old(reader)@.ticket),
            old_view.contains(old(reader)@.seen),
            life_inv(key, (life_parts, (life_reader, *old(consumer_auth)))),
            counter_words_inv(
                key,
                (tail_pair, (epoch_pair, old_head_parts)),
                meta,
                life,
                old(consumer_auth)@,
            ),
            counter_logs_inv(
                key,
                (tail_pair, (epoch_pair, old_head_parts)),
                (tail_log, (epoch_log, *old(head_log))),
                meta,
            ),
            store.order == Ordering::Release,
            store_release(
                old_head_parts.0, new_head_pt, old_view, new_view,
                head_val, store.timestamp, store.message_view,
            ),
        ensures
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            final(reader)@.at_published_head(),
            final(reader)@.ticket == old(reader)@.ticket,
            final(reader)@.published == old(reader)@.ticket,
            final(reader)@.seen == new_view,
            life_inv(key, (life_parts, (life_reader, *final(consumer_auth)))),
            counter_words_inv(
                key,
                (tail_pair, (epoch_pair, out)),
                meta,
                life,
                final(consumer_auth)@,
            ),
            counter_logs_inv(
                key,
                (tail_pair, (epoch_pair, out)),
                (tail_log, (epoch_log, *final(head_log))),
                meta,
            ),
    {
        reveal(life_inv);
        reveal(counter_words_inv);
        HeadRight::original_word(old_head_parts);
        consumer_auth.agree(reader);
        let ghost rp = reader@;
        let ghost old_head = HeadRight::from_parts(old_head_parts);
        let ghost (tail_pt, Ghost(tails)) = tail_pair;
        let ghost (epoch_pt, Ghost(epochs)) = epoch_pair;
        let ghost (Ghost(epoch_source), (Ghost(_grant_tail), Ghost(tail_cover))) = meta;

        old_head.word().get_timestamp_monotonic(old_view, rp.seen);
        let tracked mut head = HeadRight::unpack((new_head_pt, (Ghost(old_head_parts.1.0@), Ghost(old_head_parts.1.1@))));
        HeadRight::original_word((new_head_pt, (Ghost(old_head_parts.1.0@), Ghost(old_head_parts.1.1@))));
        head.record_head_release(old_head, head_val, 2 * life.consumed, old_view, new_view, store);

        ThreadView::contains_strict_contains(new_view, old_view);
        ThreadView::contains_trans(store.message_view, old_view, rp.seen);
        ThreadView::contains_trans(store.message_view, rp.seen, life.floor);
        ThreadView::contains_trans(store.message_view, life.floor, key.base_view);
        ThreadView::contains_trans(store.message_view, life.floor, tail_pt.hist().thread_view(tail_cover));
        ThreadView::contains_trans(new_view, old_view, rp.seen);
        ThreadView::contains_trans(new_view, rp.seen, life.floor);

        head_append_keeps(
            tails, tail_pt, old_head, head, head_val, store.timestamp, store.message_view, tail_cover,
        );

        assert forall|h: nat| #[trigger] head.positions().contains_key(h) implies {
            &&& 0 <= head.positions()[h]
            &&& head.word().hist().thread_view(h).contains(key.base_view)
        } by {
            if h == store.timestamp {
                assert(head.positions()[h] == 2 * life.consumed);
                assert(head.word().hist().thread_view(h) == store.message_view);
            } else {
                assert(old_head.positions().contains_key(h));
                assert(old_head.word().hist().contains_timestamp(h));
                assert(head.positions()[h] == old_head.positions()[h]);
                assert(head.word().hist().thread_view(h) == old_head.word().hist().thread_view(h));
            }
        };

        assert forall|e: nat| #[trigger] epochs.positions().contains_key(e) implies {
            &&& epoch_pt.hist().thread_view(e).contains(key.base_view)
            &&& epoch_source.contains_key(e)
            &&& match epoch_source[e] {
                None => epochs.positions()[e] == key.window_width(),
                Some(h) => {
                    &&& head.positions().contains_key(h)
                    &&& epochs.positions()[e] == head.positions()[h] + key.window_width()
                    &&& epoch_pt.hist().thread_view(e).contains(head.word().hist().thread_view(h))
                }
            }
        } by {
            if let Some(h) = epoch_source[e] {
                assert(old_head.positions().contains_key(h));
                assert(old_head.word().hist().contains_timestamp(h));
                assert(h != store.timestamp);
                assert(head.positions()[h] == old_head.positions()[h]);
                assert(head.word().hist().thread_view(h) == old_head.word().hist().thread_view(h));
            }
        };

        assert forall|i: usize| i < key.slots.len() && life.vacated.contains_key(i) && life.vacated[i].ticket >= 0 implies
            head_carries(head, SlotRetirement {
                loc: key.life_key.cells[i as int],
                ticket: (#[trigger] life.vacated[i]).ticket,
                clear: life.empties[i],
                seen: life.vacated[i].seen,
            })
        by {
            life.slot_words(i);
            let ghost ret = SlotRetirement {
                loc: key.life_key.cells[i as int],
                ticket: life.vacated[i].ticket,
                clear: life.empties[i],
                seen: life.vacated[i].seen,
            };
            ThreadView::contains_trans(store.message_view, life.floor, ret.seen);
            carry_after_head_release(old_head, head, head_val, 2 * life.consumed, store, ret);
        };

        counter_log_preserve(
            *head_log, self.head_log,
            old_head.word(), old_head.positions(), None,
            head.word(), head.positions(), None,
            store.timestamp, head_val, store.message_view, 2 * life.consumed, None,
        );

        let ghost new_rp = ReaderProgress { published: life.consumed, seen: new_view, ..rp };
        consumer_auth.update(reader, new_rp);
        head.pack()
    }

    pub(in crate::queues) proof fn extract_head_pt(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
    ) -> (tracked out: (AtomicPointsTo<i64>, HeadStoreRest<T, S>))
        requires BoundedMpPred::inv(self.key(), state),
        ensures
            out.0.loc() == self.key().head_loc,
            BoundedMpPred::inv(
                self.key(),
                (
                    out.1.0,
                    (
                        ((out.1.1.0.0.0, (out.1.1.0.0.1, (out.0, out.1.1.0.1))), out.1.1.1),
                        out.1.1.2,
                    ),
                ),
            ),
    {
        self.expose_fields();
        expose_pred(self.key(), state);
        reveal(counter_words_inv);
        HeadRight::original_word(state.1.0.0.1.1);
        let tracked (ledger_state, ((words, logs_meta), life_state)) = state;
        let tracked (tail_pair, (epoch_pair, (head_pt, head_meta))) = words;
        (head_pt, (ledger_state, (((tail_pair, epoch_pair), head_meta), logs_meta, life_state)))
    }

    pub(in crate::queues) proof fn finish_sc_publish_head(
        tracked &self,
        tracked rest: HeadStoreRest<T, S>,
        old_head_pt: AtomicPointsTo<i64>,
        tracked head_pt: AtomicPointsTo<i64>,
        head_val: i64,
        old_view: ThreadView,
        new_view: ThreadView,
        store: StoreData,
        tracked reader: &mut PhysicalReader,
    ) -> (tracked new_state: BoundedMpState<T, S>)
        requires
            BoundedMpPred::inv(
                self.key(),
                (
                    rest.0,
                    (
                        ((rest.1.0.0.0, (rest.1.0.0.1, (old_head_pt, rest.1.0.1))), rest.1.1),
                        rest.1.2,
                    ),
                ),
            ),
            old(reader).id() == self.consumer_id(),
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            !old(reader)@.claimed(),
            represents(head_val, 2 * old(reader)@.ticket),
            old_view.contains(old(reader)@.seen),
            store.order == Ordering::Release,
            store_release(old_head_pt, head_pt, old_view, new_view, head_val, store.timestamp, store.message_view),
        ensures
            BoundedMpPred::inv(self.key(), new_state),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            final(reader)@.at_published_head(),
            final(reader)@.ticket == old(reader)@.ticket,
            final(reader)@.published == old(reader)@.ticket,
            final(reader)@.seen == new_view,
    {
        self.expose_fields();
        let ghost key = self.key();
        let tracked (
            ledger_state,
            (((tail_pair, epoch_pair), head_meta), ((tail_log, (epoch_log, mut head_log)), meta),
             (life_parts, (life_reader, mut consumer_auth))),
        ) = rest;
        let ghost old_head_parts = (old_head_pt, head_meta);
        expose_pred(
            key,
            (
                ledger_state,
                (
                    ((tail_pair, (epoch_pair, old_head_parts)),
                     ((tail_log, (epoch_log, head_log)), meta)),
                    (life_parts, (life_reader, consumer_auth)),
                ),
            ),
        );
        let tracked new_head_parts = self.finish_publish_head_proof(
            key, head_val, old_view, new_view, store,
            tail_pair, epoch_pair, old_head_parts, head_pt,
            &mut head_log, tail_log, epoch_log, meta,
            Life::from_parts(life_parts), &mut consumer_auth, reader, life_reader, life_parts,
        );
        let tracked new_state = (
            ledger_state,
            (
                ((tail_pair, (epoch_pair, new_head_parts)),
                 ((tail_log, (epoch_log, head_log)), meta)),
                (life_parts, (life_reader, consumer_auth)),
            ),
        );
        expose_pred(key, new_state);
        new_state
    }

    pub(in crate::queues) proof fn open_observe_state(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        tracked reader: &PhysicalReader,
    ) -> (tracked out: (
        MpLife<T, S>,
        Ghost<MpLifeParts<T, S>>,
        ConsumerRest<T, S>,
    ))
        requires
            BoundedMpPred::inv(self.key(), state),
            reader.id() == self.consumer_id(),
            !reader@.parked,
            !reader@.loaned(),
            !reader@.claimed(),
        ensures
            BoundedMpPred::inv(self.key(), (out.2.0, (out.2.1.0, (out.1@, out.2.1.1)))),
            out.2.0 == state.0,
            out.2.1.0 == state.1.0,
            out.2.1.1 == state.1.1.1,
            out.1@ == state.1.1.0,
            out.0 == Life::from_parts(out.1@),
            out.0.valid(),
            out.0.key == self.key().life_key,
            out.0.instance == self.key().life_instance,
            out.0.consumed == reader@.ticket,
            0 <= reader@.ticket,
            self.key().life_key.index(reader@.ticket) < self.key().slots.len(),
            out.0.points.contains_key(self.key().life_key.index(reader@.ticket)),
            out.0.points[self.key().life_key.index(reader@.ticket)].loc()
                == self.key().slots[self.key().life_key.index(reader@.ticket) as int].link_location(),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(life_inv);
        let tracked (ledger_state, (counters, (life_parts, readers))) = state;
        let ghost raw_parts = life_parts;
        readers.1.agree(reader);
        let tracked life = Life::unpack(life_parts, self.life_instance.clone());
        let ghost idx = key.life_key.index(reader@.ticket);
        key.life_key.index_is_mod(reader@.ticket);
        life.slot_words(idx);
        (life, Ghost(raw_parts), (ledger_state, (counters, readers)))
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn finish_observe_full_proof(
        tracked &self,
        tracked rest: ConsumerRest<T, S>,
        tracked life: MpLife<T, S>,
        before_parts: MpLifeParts<T, S>,
        tracked reader: &mut PhysicalReader,
        tracked read_cred: Option<&QueueRead<'_>>,
        word: S::MarkerWord,
        load: LoadData,
        start: ThreadView,
        after: ThreadView,
    ) -> (tracked out: (BoundedMpState<T, S>, LoanReceipt<T, S>))
        requires
            life == Life::from_parts(before_parts),
            BoundedMpPred::inv(self.key(), (rest.0, (rest.1.0, (before_parts, rest.1.1)))),
            old(reader).id() == self.consumer_id(),
            !old(reader)@.parked,
            !old(reader)@.loaned(),
            !old(reader)@.claimed(),
            read_cred matches Some(rc) ==> rc.id() == self.credential_id(),
            start.contains(old(reader)@.seen),
            S::is_payload_word(word),
            load.order == Ordering::Acquire,
            load_acquire(
                life.points[self.key().life_key.index(old(reader)@.ticket)],
                start, after, word, load.timestamp, load.message_view,
            ),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            read_cred matches Some(rc) ==> !(*rc is Fresh),
            read_cred matches Some(rc) ==> rc.within_tail(old(reader)@.ticket + 1),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            !final(reader)@.claimed(),
            final(reader)@.loaned(),
            final(reader)@.ticket == old(reader)@.ticket,
            final(reader)@.published == old(reader)@.published,
            final(reader)@.seen == after,
            out.1.valid(self, *final(reader)),
            out.1.word == word,
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, (rest.0, (rest.1.0, (before_parts, rest.1.1))));
        reveal(life_inv);
        reveal(ledger_inv);
        let tracked (((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (mut win_log, Ghost(items)))),
            (counters, (mut life_reader, mut consumer_auth))) = rest;
        let tracked mut life = life;
        let ghost before = life;
        consumer_auth.agree(reader);
        let ghost rp = reader@;
        let ghost pos = before.consumed;
        let ghost slot_idx = key.life_key.index(pos);
        key.life_key.index_is_mod(pos);
        let ghost tag_pt = before.points[slot_idx];

        ThreadView::contains_trans(start, rp.seen, before.floor);
        let tracked parts = life.lend(&mut life_reader, load, start, after, word);
        let ghost msg = before.message(pos).unwrap();
        assert(before.consumed < before.end);
        if let Some(rc) = read_cred {
            if let QueueRead::Writer(writer) = rc {
                writer.observe(&current);
            }
            if let QueueRead::Fresh(fresh) = *rc {
                fresh.id_is_instance();
                if let Some(tok) = &activated {
                    fresh_contradicts_shared(fresh, tok);
                    assert(false);
                }
                assert(before.consumed == 0 && before.end == 0);
                assert(false);
            }
        }
        assert(before.state(pos) is Published);
        assert(items.contains_key(pos));
        let ghost occ = items[pos];
        assert(occ.value == S::packed_item(parts));

        let ghost before_win = full_window(key, before, items);
        assert(full_window(key, life, items).slots =~= before_win.slots) by {
            let fw = full_window(key, life, items);
            assert(fw.slots.len() == before_win.slots.len());
            assert forall|i: int| 0 <= i < fw.slots.len() implies fw.slots[i] == before_win.slots[i] by {
                let p_i = pos + i;
                if p_i == pos {
                    assert(life.state(p_i) is Loaned);
                    assert(before.state(p_i) is Published);
                } else {
                    assert(life.marks[p_i] == before.marks[p_i]);
                }
            };
        };
        assert(full_window(key, life, items) == before_win);
        let tracked loan_snap = window_log_snapshot(&mut win_log, &self.win_log, before_win);

        let ghost new_rp = ReaderProgress {
            loan_floor: Some((msg.stamp, after)),
            seen: after,
            ..rp
        };
        consumer_auth.update(reader, new_rp);
        ThreadView::contains_trans(after, start, before.floor);
        ThreadView::contains_trans(after, before.floor, key.base_view);
        ThreadView::contains_trans(after, start, rp.seen);

        let tracked new_state: BoundedMpState<T, S> = (
            ((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (win_log, Ghost(items)))),
            (counters, (life.pack(), (life_reader, consumer_auth))),
        );
        assert(after.contains(S::parts_thread_view(parts))) by {
            assert(before.records.contains_key(pos));
            assert(before.records[pos] == parts);
            if msg.message.contains(S::parts_thread_view(parts)) {
                ThreadView::contains_trans(after, msg.message, S::parts_thread_view(parts));
            } else {
                ThreadView::contains_trans(after, before.floor, S::parts_thread_view(parts));
            }
        };
        assert(life_inv(key, new_state.1.1)) by {
            assert forall|p: int| #[trigger] life.records.contains_key(p) implies {
                &&& life.message(p) matches Some(m)
                &&& (m.message.contains(S::parts_thread_view(life.records[p]))
                    || (p == life.consumed && life.floor.contains(S::parts_thread_view(life.records[p]))))
            } by {
                assert(p != pos);
                assert(before.records.contains_key(p));
                assert(life.records[p] == before.records[p]);
                assert(life.message(p) == before.message(p));
            };
        };
        assert(ledger_inv(key, new_state.0, life)) by {
            reveal(ledger_inv);
            if let Some(frontier) = current.value() {
                assert forall|p: int| life.consumed <= p < life.end - (frontier.pending as int) implies {
                    &&& !(#[trigger] life.state(p) is Claimed)
                    &&& seen_at(life.points[key.life_key.index(p)], frontier.seen, life.stamp(p))
                } by {
                    assert(before.marks.contains_key(p));
                    assert(!(before.state(p) is Claimed));
                    if p == before.consumed {
                        assert(life.marks.contains_key(p));
                        assert(life.message(p) == before.message(p));
                    } else {
                        assert(life.marks[p] == before.marks[p]);
                    }
                    assert(life.stamp(p) == before.stamp(p));
                    let slot = key.life_key.index(p);
                    key.life_key.index_is_mod(p);
                    let prior = before.points[slot];
                    assert(prior.loc() == life.points[slot].loc());
                    prior.get_timestamp_loc(life.points[slot], frontier.seen);
                }
            }
            assert forall|p: int|
                #![trigger items.contains_key(p)]
                #![trigger items[p]]
                life.consumed <= p < life.end implies {
                &&& items.contains_key(p)
                &&& (life.state(p) is Published ==> items[p].value == S::packed_item(life.records[p]))
                &&& (life.state(p) is Loaned ==> items[p].value == S::packed_item(life.reader@.lent.unwrap()))
            } by {
                assert(items.contains_key(p));
                if p == pos {
                    assert(life.state(p) is Loaned);
                    assert(life.reader@.lent == Some(parts));
                } else {
                    assert(life.marks[p] == before.marks[p]);
                    if life.state(p) is Published {
                        assert(life.records[p] == before.records[p]);
                    }
                    if life.state(p) is Loaned {
                        assert(before.marks.contains_key(p));
                        assert(before.state(p) is Loaned);
                        assert(p == pos);
                    }
                }
            };
        };
        assert(counter_words_inv(key, new_state.1.0.0, new_state.1.0.1.1, life, new_rp)) by {
            reveal(counter_words_inv);
            let ghost tail_pt = new_state.1.0.0.0.0;
            let ghost tails = new_state.1.0.0.0.1@;
            let ghost head = HeadRight::from_parts(new_state.1.0.0.1.1);
            let ghost grant_tail = new_state.1.0.1.1.1.0@;
            let ghost tail_cover = new_state.1.0.1.1.1.1@;
            head.word().get_timestamp_monotonic(after, rp.seen);
            tails.positions_cover(tail_pt);
            ThreadView::contains_trans(after, before.floor, tail_pt.hist().thread_view(tail_cover));
            assert forall|p: int|
                #![trigger grant_tail.contains_key(p)]
                #![trigger grant_tail[p]]
                0 <= p < life.end implies {
                &&& grant_tail.contains_key(p)
                &&& tails.positions().contains_key(grant_tail[p])
                &&& tails.positions()[grant_tail[p]] == 2 * (p + 1)
                &&& tail_pt.hist().value(grant_tail[p]) & RESIZING == 0
                &&& life.marks[p]@.granted.contains(tail_pt.hist().thread_view(grant_tail[p]))
            } by {
                assert(grant_tail.contains_key(p));
                assert(life.marks[p]@.granted == before.marks[p]@.granted);
            };
        };
        expose_pred(key, new_state);
        let tracked receipt = LoanReceipt {
            position: pos,
            slot_index: slot_idx,
            word,
            tag: tag_pt,
            msg,
            occ,
            loan_snap,
            parts,
        };
        (new_state, receipt)
    }

    pub(in crate::queues) proof fn finish_observe_empty_proof(
        tracked &self,
        tracked rest: ConsumerRest<T, S>,
        tracked life: MpLife<T, S>,
        before_parts: MpLifeParts<T, S>,
        tracked reader: &PhysicalReader,
        tracked read_cred: Option<&QueueRead<'_>>,
        tracked prev_snap: Option<&WindowSnap<T>>,
        word: S::MarkerWord,
        load: LoadData,
        start: ThreadView,
        after: ThreadView,
    ) -> (tracked out: (
        BoundedMpState<T, S>,
        Ghost<Window<T>>,
        QueueEvent,
        WindowSnap<T>,
        Ghost<EmptyFrontRead<S::MarkerWord>>,
    ))
        requires
            life == Life::from_parts(before_parts),
            BoundedMpPred::inv(self.key(), (rest.0, (rest.1.0, (before_parts, rest.1.1)))),
            reader.id() == self.consumer_id(),
            !reader@.parked,
            !reader@.loaned(),
            !reader@.claimed(),
            read_cred matches Some(rc) ==> rc.id() == self.credential_id(),
            start.contains(reader@.seen),
            !S::is_payload_word(word),
            load.order == Ordering::Acquire,
            life.points.contains_key(self.key().life_key.index(reader@.ticket)),
            load_acquire(
                life.points[self.key().life_key.index(reader@.ticket)],
                start, after, word, load.timestamp, load.message_view,
            ),
            prev_snap matches Some(ps) ==> {
                &&& window_snap_valid(*ps, self.key().win_log)
                &&& ps.1@.head == reader@.ticket as nat
            },
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            word == S::link_vacancy(),
            out.1@.valid(),
            out.1@.queue == self.queue_id(),
            out.1@.capacity == self.capacity(),
            0 <= reader@.ticket,
            out.1@.head == reader@.ticket as nat,
            prev_snap matches Some(ps) ==> ps.1@.producers_advance(out.1@),
            read_cred matches Some(rc) ==> (*rc is Fresh ==> out.1@.slots.len() == 0 && out.1@.blocks_read()),
            out.2.attests(self.ledger_id(), LedgerEvent::ObservedEmpty { empty_observed: out.1@.identities_only() }),
            window_snap_valid(out.3, self.key().win_log),
            out.3.1@ == out.1@,
            out.4@.position == reader@.ticket,
            out.4@.slot_index == self.key().life_key.index(reader@.ticket),
            out.4@.start == start,
            out.4@.after == after,
            out.4@.witnesses_empty(
                self.key().slots[self.key().life_key.index(reader@.ticket) as int].link_location(),
                S::link_vacancy(),
            ),
            out.4@.front_published_stamp.is_none() == out.1@.blocks_read(),
            read_cred matches Some(rc) ==> (rc.visible(start) ==> rc.exhausted(reader@.ticket)),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, (rest.0, (rest.1.0, (before_parts, rest.1.1))));
        reveal(life_inv);
        reveal(ledger_inv);
        let tracked (((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (mut win_log, Ghost(items)))),
            (counters, (life_reader, consumer_auth))) = rest;
        consumer_auth.agree(reader);
        let ghost pos = life.consumed;
        let ghost slot_idx = key.life_key.index(pos);
        key.life_key.index_is_mod(pos);
        life.slot_words(slot_idx);
        let ghost slot_pt = life.points[slot_idx];
        let ghost empty_stamp = life.empties[slot_idx];
        ThreadView::contains_trans(start, reader@.seen, life.floor);
        slot_pt.get_timestamp_monotonic(start, life.floor);
        classify_acquire(
            slot_pt, start, after, empty_stamp,
            key.life_key.empty, life.messages[slot_idx], word, load,
        );
        if load.timestamp != empty_stamp {
            assert(life.messages[slot_idx] is Some);
            if pos == life.end {
                assert(!life.occupied(slot_idx)) by {
                    if life.occupied(slot_idx) {
                        let q = choose|q: int| life.live(q) && #[trigger] key.life_key.index(q) == slot_idx;
                        assert(false);
                    }
                };
                assert(life.vacant.contains_key(slot_idx));
                assert(false);
            }
            assert(life.live(pos));
            assert(life.marks.contains_key(pos));
            assert(life.state(pos).has_message());
            assert(!(life.state(pos) is Linked));
            assert(S::is_payload_word(word));
            assert(false);
        }
        assert(word == S::link_vacancy());
        assert(load.timestamp == empty_stamp);
        assert(slot_pt.get_timestamp(start) == Some(empty_stamp));

        if let Some(rc) = read_cred {
            if let QueueRead::Fresh(fresh) = *rc {
                fresh.id_is_instance();
                if let Some(tok) = &activated {
                    fresh_contradicts_shared(fresh, tok);
                    assert(false);
                }
                assert(life.consumed == 0 && life.end == 0);
            }
        }

        let ghost cur = full_window(key, life, items);
        if let Some(ps) = prev_snap {
            window_log_relates(&mut win_log, &self.win_log, ps, cur);
            assert(ps.1@.producers_advance(cur));
        }

        let ghost front_pub = if !cur.blocks_read() {
            assert(pos < life.end);
            assert(life.marks.contains_key(pos));
            assert(life.hold() == life.reader@.hold);
            assert(!(life.state(pos) is Loaned));
            assert(life.state(pos) is Published);
            assert(life.state(pos).has_message());
            let msg = life.message(pos).unwrap();
            assert(life.messages[slot_idx] == Some(msg));
            assert(empty_stamp < msg.stamp);
            assert(slot_pt.hist().get(msg.stamp) == Some((msg.word, msg.message)));
            assert(slot_pt.hist().contains_timestamp(msg.stamp));
            Some(msg.stamp)
        } else {
            None
        };
        if let Some(rc) = read_cred {
            if let QueueRead::Writer(writer) = rc {
                writer.observe(&current);
                if let Some(frontier) = writer.progress() {
                    if !frontier.pending && rc.visible(start) && pos < life.end {
                        assert(!(life.state(pos) is Claimed));
                        assert(!cur.blocks_read());
                        assert(empty_stamp < life.stamp(pos));
                        slot_pt.get_timestamp_monotonic(start, frontier.seen);
                        assert(false);
                    }
                }
            }
        }
        let ghost empty_read = EmptyFrontRead {
            position: pos,
            slot_index: slot_idx,
            cell: key.slots[slot_idx as int].link_location(),
            point: slot_pt,
            empty_stamp,
            front_published_stamp: front_pub,
            load,
            word,
            start,
            after,
        };

        let tracked ev = self.ledger.observe_empty(&ledger_window);
        let tracked cert = QueueEvent::from_token(ev);
        let tracked stop_snap = window_log_snapshot(&mut win_log, &self.win_log, cur);

        let tracked new_state: BoundedMpState<T, S> = (
            ((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (win_log, Ghost(items)))),
            (counters, (life.pack(), (life_reader, consumer_auth))),
        );
        expose_pred(key, new_state);
        (new_state, Ghost(cur), cert, stop_snap, Ghost(empty_read))
    }

    pub(in crate::queues) proof fn open_clear_word(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        tracked reader: &PhysicalReader,
    ) -> (tracked out: (
        AtomicPointsTo<S::MarkerWord>,
        MpLife<T, S>,
        Ghost<(MpLife<T, S>, MpLifeParts<T, S>)>,
        ConsumerRest<T, S>,
    ))
        requires
            BoundedMpPred::inv(self.key(), state),
            reader.id() == self.consumer_id(),
            !reader@.parked,
            reader@.loaned(),
            !reader@.claimed(),
        ensures
            BoundedMpPred::inv(self.key(), (out.3.0, (out.3.1.0, (out.2@.1, out.3.1.1)))),
            out.3.0 == state.0,
            out.3.1.0 == state.1.0,
            out.3.1.1 == state.1.1.1,
            out.2@.1 == state.1.1.0,
            out.2@.0 == Life::from_parts(out.2@.1),
            out.2@.0.valid(),
            out.2@.0.loaned_word.is_none(),
            out.2@.0.key == self.key().life_key,
            out.2@.0.instance == self.key().life_instance,
            out.2@.0.consumed == reader@.ticket,
            0 <= reader@.ticket,
            self.key().life_key.index(reader@.ticket) < self.key().slots.len(),
            out.2@.0.points.contains_key(self.key().life_key.index(reader@.ticket)),
            out.1.without_word(out.2@.0, self.key().life_key.index(reader@.ticket)),
            out.0 == out.2@.0.points[self.key().life_key.index(reader@.ticket)],
            out.0.loc() == self.key().slots[self.key().life_key.index(reader@.ticket) as int].link_location(),
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(life_inv);
        let tracked (ledger_state, (counters, (life_parts, readers))) = state;
        let ghost raw_parts = life_parts;
        readers.1.agree(reader);
        let tracked mut life = Life::unpack(life_parts, self.life_instance.clone());
        let ghost before = life;
        let ghost idx = key.life_key.index(reader@.ticket);
        key.life_key.index_is_mod(reader@.ticket);
        let tracked point = life.extract_word(idx);
        (point, life, Ghost((before, raw_parts)), (ledger_state, (counters, readers)))
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn finish_clear_proof(
        tracked &self,
        tracked rest: ConsumerRest<T, S>,
        tracked life: MpLife<T, S>,
        before: MpLife<T, S>,
        before_parts: MpLifeParts<T, S>,
        tracked reader: &mut PhysicalReader,
        tracked prev_snap: Option<&WindowSnap<T>>,
        tracked loan_snap: &WindowSnap<T>,
        occ: Occurrence<T>,
        tracked vac_cell: ViewAt<S::LinkCell>,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        clear_store: StoreData,
        start: ThreadView,
        cleared: ThreadView,
    ) -> (tracked out: (BoundedMpState<T, S>, Ghost<Removal<T>>, WindowSnap<T>, OwnsOccurrence<T>))
        requires
            before == Life::from_parts(before_parts),
            BoundedMpPred::inv(self.key(), (rest.0, (rest.1.0, (before_parts, rest.1.1)))),
            life.without_word(before, self.key().life_key.index(old(reader)@.ticket)),
            old(reader).id() == self.consumer_id(),
            !old(reader)@.parked,
            old(reader)@.loaned(),
            !old(reader)@.claimed(),
            start.contains(old(reader)@.seen),
            prev_snap matches Some(ps) ==> {
                &&& window_snap_valid(*ps, self.key().win_log)
                &&& ps.1@.head == old(reader)@.ticket as nat
            },
            window_snap_valid(*loan_snap, self.key().win_log),
            loan_snap.1@.head == old(reader)@.ticket as nat,
            loan_snap.1@.slots.len() > 0,
            loan_snap.1@.slots[0].item == occ,
            S::link_cell_vacant(self.key().slots, self.key().life_key.index(old(reader)@.ticket), vac_cell.value()),
            cleared.contains(vac_cell.thread_view()),
            clear_store.order == Ordering::Relaxed,
            before.points.contains_key(self.key().life_key.index(old(reader)@.ticket)),
            store_relaxed(
                before.points[self.key().life_key.index(old(reader)@.ticket)],
                point, start, cleared, S::link_vacancy(),
                clear_store.timestamp, clear_store.message_view,
            ),
        ensures
            BoundedMpPred::inv(self.key(), out.0),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            !final(reader)@.claimed(),
            !final(reader)@.loaned(),
            final(reader)@.ticket == old(reader)@.ticket + 1,
            final(reader)@.published == old(reader)@.published,
            final(reader)@.seen == cleared,
            out.1@.transfers(self.ledger_id(), self.queue_id(), self.capacity()),
            prev_snap matches Some(ps) ==> ps.1@.producers_advance(out.1@.before),
            out.1@.item() == occ,
            out.3.occurrence() == occ,
            out.3.removed_at(self.ledger_id(), out.1@.before.head),
            window_snap_valid(out.2, self.key().win_log),
            out.2.1@ == out.1@.after,
            out.2.1@.head == final(reader)@.ticket as nat,
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, (rest.0, (rest.1.0, (before_parts, rest.1.1))));
        reveal(life_inv);
        reveal(ledger_inv);
        let tracked (((mut ledger_window, mut right_specs), (((activated, current), (Ghost(history), mut recorded)), (mut win_log, Ghost(items)))),
            ((words, (logs, meta)), (mut life_reader, mut consumer_auth))) = rest;
        let tracked mut life = life;
        consumer_auth.agree(reader);
        let ghost rp = reader@;
        let ghost c = before.consumed;
        let ghost slot_idx = key.life_key.index(c);
        key.life_key.index_is_mod(c);

        ThreadView::contains_trans(start, rp.seen, before.floor);
        let tracked held_vac = life.take(before, &mut life_reader, vac_cell, point, clear_store, start, cleared, cleared);
        life.retire(&mut life_reader, held_vac);

        let ghost before_win = full_window(key, before, items);
        if let Some(ps) = prev_snap {
            window_log_relates(&mut win_log, &self.win_log, ps, before_win);
            assert(ps.1@.producers_advance(before_win));
        }
        window_log_relates(&mut win_log, &self.win_log, loan_snap, before_win);
        assert(loan_snap.1@.producers_advance(before_win));

        assert(before_win.slots.len() > 0);
        assert(before.state(c) is Loaned);
        assert(!before_win.blocks_read());
        assert(before_win.slots[(loan_snap.1@.head + 0 - before_win.head) as int] == before_win.slots[0]);
        assert(before_win.slots[0].item == occ);
        assert(items[c] == occ);

        window_remove_facts(before_win);
        let ghost after_win = Window {
            head: before_win.head + 1,
            slots: before_win.slots.drop_first(),
            ..before_win
        };
        let tracked (Tracked(perm), Tracked(rem_ev), Tracked(exit)) = self.ledger.remove(
            after_win.identities_only(), occ.id, &mut ledger_window, &mut right_specs,
        );
        let tracked rem_cert = QueueEvent::from_token(rem_ev);


        assert(full_window(key, life, items).slots =~= after_win.slots) by {
            let fw = full_window(key, life, items);
            assert(fw.slots.len() == after_win.slots.len());
            assert forall|i: int| 0 <= i < fw.slots.len() implies fw.slots[i] == after_win.slots[i] by {
                let p_i = c + 1 + i;
                assert(life.marks[p_i] == before.marks[p_i]);
                assert(after_win.slots[i] == before_win.slots[i + 1]);
            };
        };
        assert(full_window(key, life, items) == after_win);

        window_log_advance(win_log, self.win_log, before_win, after_win);
        let tracked next_snap = window_log_snapshot(&mut win_log, &self.win_log, after_win);

        history.dequeue(before_win, after_win);
        let ghost history = history.remove();
        assert(recorded.dom().contains(c as nat));
        let tracked (ticket, (archive, live)) = recorded.tracked_remove(c as nat);
        let tracked removed = (ticket.clone(), live.tracked_unwrap());
        recorded.tracked_insert(c as nat, (ticket, (archive, None)));
        let ghost removal = Removal { removed, history, before: before_win, after: after_win, removal: rem_cert };
        assert(removal.transfers(self.ledger_id(), self.queue_id(), self.capacity()));
        let tracked owned_occ = OwnsOccurrence::from_permission(perm, occ.value, removed, exit);

        let ghost new_rp = ReaderProgress {
            ticket: c + 1,
            loan_floor: None,
            seen: cleared,
            ..rp
        };
        consumer_auth.update(reader, new_rp);
        ThreadView::contains_strict_contains(cleared, start);
        ThreadView::contains_trans(cleared, start, before.floor);
        ThreadView::contains_trans(cleared, before.floor, key.base_view);
        ThreadView::contains_trans(cleared, start, rp.seen);

        let ghost (Ghost(epoch_source), (Ghost(grant_tail), Ghost(_old_cover))) = meta;
        assert(grant_tail.contains_key(c)) by {
            reveal(counter_words_inv);
            assert(0 <= c < before.end);
        };
        let ghost new_tail_cover = grant_tail[c];
        let tracked new_meta: CounterMeta = (Ghost(epoch_source), (Ghost(grant_tail), Ghost(new_tail_cover)));

        let tracked new_state: BoundedMpState<T, S> = (
            ((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (win_log, Ghost(items)))),
            ((words, (logs, new_meta)), (life.pack(), (life_reader, consumer_auth))),
        );
        assert(life_inv(key, new_state.1.1)) by {
            assert forall|p: int| #[trigger] life.records.contains_key(p) implies {
                &&& life.message(p) matches Some(m)
                &&& (m.message.contains(S::parts_thread_view(life.records[p]))
                    || (p == life.consumed && life.floor.contains(S::parts_thread_view(life.records[p]))))
            } by {
                assert(before.records.contains_key(p));
                assert(p != c);
                assert(life.records[p] == before.records[p]);
                assert(life.message(p) == before.message(p));
            };
        };
        assert(ledger_inv(key, new_state.0, life)) by {
            reveal(ledger_inv);
            if let Some(frontier) = current.value() {
                assert forall|p: int| life.consumed <= p < life.end - (frontier.pending as int) implies {
                    &&& !(#[trigger] life.state(p) is Claimed)
                    &&& seen_at(life.points[key.life_key.index(p)], frontier.seen, life.stamp(p))
                } by {
                    assert(before.marks.contains_key(p));
                    assert(!(before.state(p) is Claimed));
                    if p == before.consumed {
                        assert(life.marks.contains_key(p));
                        assert(life.message(p) == before.message(p));
                    } else {
                        assert(life.marks[p] == before.marks[p]);
                    }
                    assert(life.stamp(p) == before.stamp(p));
                    let slot = key.life_key.index(p);
                    key.life_key.index_is_mod(p);
                    let prior = before.points[slot];
                    assert(prior.loc() == life.points[slot].loc());
                    prior.get_timestamp_loc(life.points[slot], frontier.seen);
                }
            }
            assert(activated.is_some()) by {
                if activated.is_none() {
                    assert(before.consumed == 0 && before.end == 0);
                    assert(false);
                }
            };
            assert forall|p: int|
                #![trigger items.contains_key(p)]
                #![trigger items[p]]
                life.consumed <= p < life.end implies {
                &&& items.contains_key(p)
                &&& (life.state(p) is Published ==> items[p].value == S::packed_item(life.records[p]))
                &&& (life.state(p) is Loaned ==> items[p].value == S::packed_item(life.reader@.lent.unwrap()))
            } by {
                assert(before.consumed <= p < before.end);
                assert(items.contains_key(p));
                assert(life.marks[p] == before.marks[p]);
                if life.state(p) is Published {
                    assert(life.records[p] == before.records[p]);
                }
                if life.state(p) is Loaned {
                    assert(before.marks.contains_key(p));
                    assert(before.state(p) is Loaned);
                    assert(p == c);
                    assert(false);
                }
            };
        };
        assert(counter_words_inv(key, new_state.1.0.0, new_meta, life, new_rp)) by {
            reveal(counter_words_inv);
            let ghost tail_pt = words.0.0;
            let ghost tails = words.0.1@;
            let ghost head = HeadRight::from_parts(words.1.1);
            head.word().get_timestamp_monotonic(cleared, rp.seen);
            tails.positions_cover(tail_pt);
            assert(grant_tail.contains_key(c));
            assert(tails.positions().contains_key(new_tail_cover));
            assert(tails.positions()[new_tail_cover] == 2 * (c + 1));
            assert(tail_pt.hist().value(new_tail_cover) & RESIZING == 0);
            assert(before.marks.contains_key(c));
            assert(before.floor.contains(before.marks[c]@.granted));
            assert(before.marks[c]@.granted.contains(tail_pt.hist().thread_view(new_tail_cover)));
            ThreadView::contains_trans(cleared, before.floor, before.marks[c]@.granted);
            ThreadView::contains_trans(cleared, before.marks[c]@.granted, tail_pt.hist().thread_view(new_tail_cover));
            assert forall|p: int|
                #![trigger grant_tail.contains_key(p)]
                #![trigger grant_tail[p]]
                0 <= p < life.end implies {
                &&& grant_tail.contains_key(p)
                &&& tails.positions().contains_key(grant_tail[p])
                &&& tails.positions()[grant_tail[p]] == 2 * (p + 1)
                &&& tail_pt.hist().value(grant_tail[p]) & RESIZING == 0
                &&& life.marks[p]@.granted.contains(tail_pt.hist().thread_view(grant_tail[p]))
            } by {
                assert(grant_tail.contains_key(p));
                assert(life.marks[p]@.granted == before.marks[p]@.granted);
            };
            assert forall|i: usize| i < key.slots.len() && life.vacated.contains_key(i) && life.vacated[i].ticket >= 0 implies
                head_carries(head, SlotRetirement {
                    loc: key.life_key.cells[i as int],
                    ticket: (#[trigger] life.vacated[i]).ticket,
                    clear: life.empties[i],
                    seen: life.vacated[i].seen,
                })
            by {
                if i == slot_idx {
                    let ghost ret = SlotRetirement {
                        loc: key.life_key.cells[slot_idx as int],
                        ticket: c,
                        clear: clear_store.timestamp,
                        seen: cleared,
                    };
                    assert(head.positions()[head.tip()] == 2 * rp.published);
                    assert(2 * rp.published <= 2 * c);
                    clear_before_head_commit(head, ret);
                } else {
                    assert(before.vacated.contains_key(i));
                    assert(life.vacated[i] == before.vacated[i]);
                    assert(life.empties[i] == before.empties[i]);
                }
            };
        };
        assert(counter_logs_inv(key, new_state.1.0.0, logs, new_meta));
        expose_pred(key, new_state);
        (new_state, Ghost(removal), next_snap, owned_occ)
    }

    /// Returns a loaned front slot back to `Published` with repacked payload parts without
    /// consuming it, restoring `life.hold() == Hold::Free` and `!reader@.loaned()`.
    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn give_back_loaned(
        tracked &self,
        tracked state: BoundedMpState<T, S>,
        tracked reader: &mut PhysicalReader,
        tracked loan_snap: &WindowSnap<T>,
        occ: Occurrence<T>,
        tracked new_parts: S::PublishedParts,
        after: ThreadView,
    ) -> (tracked new_state: BoundedMpState<T, S>)
        requires
            BoundedMpPred::inv(self.key(), state),
            old(reader).id() == self.consumer_id(),
            !old(reader)@.parked,
            old(reader)@.loaned(),
            !old(reader)@.claimed(),
            after.contains(old(reader)@.seen),
            after.contains(S::parts_thread_view(new_parts)),
            window_snap_valid(*loan_snap, self.key().win_log),
            loan_snap.1@.head == old(reader)@.ticket as nat,
            loan_snap.1@.slots.len() > 0,
            loan_snap.1@.slots[0].item == occ,
            S::repacked_matches(
                self.key().slots,
                self.key().life_key.index(old(reader)@.ticket),
                new_parts,
                occ.value,
            ),
        ensures
            BoundedMpPred::inv(self.key(), new_state),
            final(reader).id() == old(reader).id(),
            !final(reader)@.parked,
            !final(reader)@.claimed(),
            !final(reader)@.loaned(),
            !final(reader)@.taken,
            final(reader)@.ticket == old(reader)@.ticket,
            final(reader)@.published == old(reader)@.published,
            final(reader)@.seen == after,
    {
        self.expose_fields();
        let ghost key = self.key();
        expose_pred(key, state);
        reveal(life_inv);
        reveal(ledger_inv);
        let tracked (((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (mut win_log, Ghost(items)))),
            (counters, (life_parts, (mut life_reader, mut consumer_auth)))) = state;
        consumer_auth.agree(reader);
        let tracked mut life = Life::unpack(life_parts, self.life_instance.clone());
        let ghost before = life;
        let ghost rp = reader@;
        let ghost c = before.consumed;
        let ghost slot_idx = key.life_key.index(c);
        key.life_key.index_is_mod(c);

        let ghost before_win = full_window(key, before, items);
        window_log_relates(&mut win_log, &self.win_log, loan_snap, before_win);
        assert(loan_snap.1@.producers_advance(before_win));
        assert(before_win.slots.len() > 0);
        assert(before_win.slots[(loan_snap.1@.head + 0 - before_win.head) as int] == before_win.slots[0]);
        assert(items[c] == occ);
        assert(before.marks.contains_key(c) && before.state(c) is Loaned);
        assert(before.records_valid());
        let ghost old_parts = before.reader@.lent.unwrap();
        assert(items[c].value == S::packed_item(old_parts));
        before.slot_words(slot_idx);
        let ghost msg = before.message(c).unwrap();
        assert(before.all_points()[slot_idx] == before.points[slot_idx]);
        assert((key.life_key.records)(slot_idx, old_parts, before.points[slot_idx], msg));
        assert(S::packed_records(key.slots, slot_idx, old_parts, before.points[slot_idx], msg));

        let tracked bound = S::rebind_packed_meta(
            key.slots, slot_idx, old_parts, new_parts, before.points[slot_idx], msg,
        );
        ThreadView::contains_trans(after, rp.seen, before.floor);
        ThreadView::contains_trans(after, before.floor, key.base_view);
        life.give_back_repacked(&mut life_reader, bound, after);

        let ghost new_rp = ReaderProgress {
            loan_floor: None,
            seen: after,
            ..rp
        };
        consumer_auth.update(reader, new_rp);

        assert(full_window(key, life, items).slots =~= before_win.slots) by {
            let fw = full_window(key, life, items);
            assert(fw.slots.len() == before_win.slots.len());
            assert forall|i: int| 0 <= i < fw.slots.len() implies fw.slots[i] == before_win.slots[i] by {
                let p_i = c + i;
                if p_i == c {
                    assert(life.state(p_i) is Published);
                    assert(before.state(p_i) is Loaned);
                } else {
                    assert(life.marks[p_i] == before.marks[p_i]);
                }
            };
        };
        assert(full_window(key, life, items) == before_win);

        let tracked new_state: BoundedMpState<T, S> = (
            ((ledger_window, right_specs), (((activated, current), (Ghost(history), recorded)), (win_log, Ghost(items)))),
            (counters, (life.pack(), (life_reader, consumer_auth))),
        );
        assert(life_inv(key, new_state.1.1)) by {
            assert forall|p: int| #[trigger] life.records.contains_key(p) implies {
                &&& life.message(p) matches Some(m)
                &&& (m.message.contains(S::parts_thread_view(life.records[p]))
                    || (p == life.consumed && life.floor.contains(S::parts_thread_view(life.records[p]))))
            } by {
                if p == c {
                    assert(life.records[p] == bound);
                    assert(life.message(p) == Some(msg));
                } else {
                    assert(before.records.contains_key(p));
                    assert(life.records[p] == before.records[p]);
                    assert(life.message(p) == before.message(p));
                }
            };
        };
        assert(ledger_inv(key, new_state.0, life)) by {
            reveal(ledger_inv);
            if let Some(frontier) = current.value() {
                assert forall|p: int| life.consumed <= p < life.end - (frontier.pending as int) implies {
                    &&& !(#[trigger] life.state(p) is Claimed)
                    &&& seen_at(life.points[key.life_key.index(p)], frontier.seen, life.stamp(p))
                } by {
                    assert(before.marks.contains_key(p));
                    assert(!(before.state(p) is Claimed));
                    if p == before.consumed {
                        assert(life.marks.contains_key(p));
                        assert(life.message(p) == before.message(p));
                    } else {
                        assert(life.marks[p] == before.marks[p]);
                    }
                    assert(life.stamp(p) == before.stamp(p));
                    let slot = key.life_key.index(p);
                    key.life_key.index_is_mod(p);
                    let prior = before.points[slot];
                    assert(prior.loc() == life.points[slot].loc());
                    prior.get_timestamp_loc(life.points[slot], frontier.seen);
                }
            }
            assert forall|p: int|
                #![trigger items.contains_key(p)]
                #![trigger items[p]]
                life.consumed <= p < life.end implies {
                &&& items.contains_key(p)
                &&& (life.state(p) is Published ==> items[p].value == S::packed_item(life.records[p]))
                &&& (life.state(p) is Loaned ==> items[p].value == S::packed_item(life.reader@.lent.unwrap()))
            } by {
                assert(items.contains_key(p));
                if p == c {
                    assert(life.state(p) is Published);
                    assert(life.records[p] == bound);
                } else {
                    assert(life.marks[p] == before.marks[p]);
                    if life.state(p) is Published {
                        assert(life.records[p] == before.records[p]);
                    }
                    if life.state(p) is Loaned {
                        assert(before.marks.contains_key(p));
                        assert(before.state(p) is Loaned);
                        assert(p == c);
                        assert(false);
                    }
                }
            };
        };
        assert(counter_words_inv(key, new_state.1.0.0, new_state.1.0.1.1, life, new_rp)) by {
            reveal(counter_words_inv);
            let ghost tail_pt = new_state.1.0.0.0.0;
            let ghost tails = new_state.1.0.0.0.1@;
            let ghost head = HeadRight::from_parts(new_state.1.0.0.1.1);
            let ghost grant_tail = new_state.1.0.1.1.1.0@;
            let ghost tail_cover = new_state.1.0.1.1.1.1@;
            head.word().get_timestamp_monotonic(after, rp.seen);
            tails.positions_cover(tail_pt);
            ThreadView::contains_trans(after, before.floor, tail_pt.hist().thread_view(tail_cover));
            assert forall|p: int|
                #![trigger grant_tail.contains_key(p)]
                #![trigger grant_tail[p]]
                0 <= p < life.end implies {
                &&& grant_tail.contains_key(p)
                &&& tails.positions().contains_key(grant_tail[p])
                &&& tails.positions()[grant_tail[p]] == 2 * (p + 1)
                &&& tail_pt.hist().value(grant_tail[p]) & RESIZING == 0
                &&& life.marks[p]@.granted.contains(tail_pt.hist().thread_view(grant_tail[p]))
            } by {
                assert(grant_tail.contains_key(p));
                assert(life.marks[p]@.granted == before.marks[p]@.granted);
            };
        };
        expose_pred(key, new_state);
        new_state
    }
}

} // verus!
