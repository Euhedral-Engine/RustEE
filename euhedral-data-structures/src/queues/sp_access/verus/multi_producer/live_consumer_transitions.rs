// verus: proven
//! Zero-tail-load consumer transitions on `LiveShared<T, S>`:
//! front word loan/restore (for compact peek), lend with `PubReceipt`, give-back,
//! transfer take/retire/republish, and direct LINK crossing with full predecessor
//! retirement (supporting both post-`mp_finish_shared` and pre-`mp_finish_shared`
//! `StagedNext` crossings).

use super::head_cover::{view_covers_tail_from_message, view_covers_tail_monotonic};
use super::live::{
    ConsumerCursor, ConsumerHeadState, ConsumerHeadTok, FrozenLinkHandoff, GenEntry, GenEntryParts,
    GenFixed, LiveKey, LiveLease, LiveSlots, LiveState, LiveVacancy, StagedNext, active_gen_valid,
    all_gen_fixed_map, consumer_valid, cycle_valid, epoch_reuse_valid, gen_end, gen_entry_valid,
    gen_entry_valid_fields, gen_fixed_map, gen_frozen, gen_intervals_valid, head_carries_vacated,
    live_inv, logs_valid, mp_entry_right_monotonic, mp_entry_right_valid, observer_valid,
    phase_valid, pub_valid, tail_views_valid, words_valid,
};
use super::live_transitions::commit_lend_slot;
use super::observations::{self, PubReceipt};
use crate::queues::chunk::front_selection::Marker;
use crate::queues::chunk::successor::verus::LinkPublication;
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::consumer_reader::ClaimedHistory;
use crate::queues::queue_utils::RESIZING;
use crate::queues::sp_access::verus::{EntryRight, HeadRight};
use crate::queues::verus::growing_physical::life::{
    Hold, Life, PosState, RetiredLife, Vacated, seen_at,
};
use crate::queues::verus::growing_physical::loan::{self, Released};
use crate::queues::verus::growing_physical::shares::{guarded_key, lends, remaining};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, group_view_history, load_acquire,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use std::sync::atomic::Ordering;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use {
    group_view_history,
    group_thread_view_axioms,
};

/// Retirement package returned by `commit_cross_link_and_retire` so `sc_advance_chunk_mp` can
/// follow the successor pointer, clear LINK and `chunk.next`, reunite the predecessor's full
/// `ChunkLease`, and return the chunk to the recycler.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpCrossLinkRetirement<T, S: SlotStorage<T>> {
    pub ghost old_gen: nat,
    pub ghost old_meta: GenFixed<T, S>,
    pub ghost link_pos: int,
    pub ghost link_slot: usize,
    pub tracked old_entry: EntryRight,
    pub tracked old_vac: Map<usize, LiveVacancy<T, S>>,
    pub tracked old_pts: Map<usize, AtomicPointsTo<Marker<S>>>,
    pub ghost old_empties: Map<usize, nat>,
    pub ghost old_floor: ThreadView,
    pub tracked link_share: Released<Frac<LiveLease<T, S>>>,
    pub tracked cell: ViewAt<S::LinkCell>,
    pub tracked link_word: AtomicPointsTo<Marker<S>>,
    pub tracked successor: AtomicPointsTo<*mut Chunk<T, S>>,
    pub ghost succ_stamp: nat,
    pub ghost publication: LinkPublication<Chunk<T, S>, Marker<S>>,
    pub ghost load: LoadData,
}

impl<T, S: SlotStorage<T>> MpCrossLinkRetirement<T, S> {
    pub(in crate::queues) open spec fn valid_for(
        self,
        key: LiveKey<T, S>,
        old_meta: GenFixed<T, S>,
        next_meta: GenFixed<T, S>,
        view: ThreadView,
    ) -> bool {
        let slots = old_meta.owner.1@.chunk_value().slot_values();
        &&& self.old_meta == old_meta
        &&& old_meta.key.first < self.link_pos
        &&& self.link_pos == next_meta.key.first
        &&& self.link_slot == old_meta.key.index(self.link_pos)
        &&& self.link_slot < key.slots
        &&& slots.len() == key.slots
        &&& S::accepts(old_meta.key, slots)
        &&& old_meta.key.slots() == key.slots
        &&& old_meta.owner.0 == Some(old_meta.owner.1@)
        &&& old_meta.owner.1@.binds(old_meta.pointer)
        &&& old_meta.owner.1@.chunk_value().terminal_empty()
        &&& old_meta.owner.1@.chunk_value().recycle_view().is_none()
        &&& mp_entry_right_valid(self.old_entry, old_meta, key.words.head(), view)
        &&& view.contains(self.old_floor)
        &&& view.contains(self.cell.thread_view())
        &&& view.contains(self.load.message_view)
        &&& S::link_cell_vacant(slots, self.link_slot, self.cell.value())
        &&& lends(old_meta.owner, old_meta.share_id, self.link_slot, self.link_share, view)
        &&& forall |i: usize| #[trigger] self.old_vac.contains_key(i) <==> (i < key.slots && i != self.link_slot)
        &&& forall |i: usize| #[trigger] self.old_vac.contains_key(i) ==> {
            &&& (old_meta.key.vacant)(i, self.old_vac[i].0, self.old_floor)
            &&& lends(old_meta.owner, old_meta.share_id, i, self.old_vac[i].1, self.old_floor)
        }
        &&& forall |i: usize| #[trigger] self.old_pts.contains_key(i) <==> (i < key.slots && i != self.link_slot)
        &&& forall |i: usize| #[trigger] self.old_empties.contains_key(i) <==> i < key.slots
        &&& forall |i: usize| i < key.slots && i != self.link_slot ==> {
            &&& (#[trigger] self.old_pts[i]).loc() == slots[i as int].link_location()
            &&& seen_at(self.old_pts[i], self.old_floor, self.old_empties[i])
            &&& self.old_floor.contains(self.old_pts[i].hist().thread_view(self.old_empties[i]))
            &&& self.old_pts[i].covers_writes(self.old_empties[i], self.old_floor)
            &&& crate::queues::verus::front_history::front_history(
                self.old_pts[i], self.old_empties[i], S::link_vacancy(), None,
            )
        }
        &&& self.link_word.loc() == slots[self.link_slot as int].link_location()
        &&& self.load.order == Ordering::Acquire
        &&& self.link_word.hist().is_max_timestamp(self.load.timestamp)
        &&& self.link_word.covers_writes(self.load.timestamp, view)
        &&& self.link_word.get_timestamp(view) matches Some(lf) && self.load.timestamp <= lf
        &&& self.link_word.hist().get(self.load.timestamp) matches Some((w, mv))
            && S::is_link(w) && mv == self.load.message_view
        &&& self.publication.recorded_by(self.link_word)
        &&& self.load.timestamp == self.publication.receipt().timestamp
        &&& self.successor.loc() == old_meta.owner.1@.chunk_value().successor_location()
        &&& self.successor.hist().is_max_timestamp(self.succ_stamp)
        &&& self.successor.hist().get_value(self.succ_stamp) == Some(next_meta.pointer)
        &&& self.successor.get_timestamp(view) matches Some(sf) && self.succ_stamp <= sf
    }
}

/// Authenticates the sole consumer cursor against `LiveState` without any `tail` read, covering
/// both generations already in `state.generations` and an early crossing currently in `state.staged_next`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn open_mp_consumer_gen<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &LiveState<T, S>,
    tracked cursor: &ConsumerCursor<T, S>,
)
    requires
        live_inv(key, *state),
        cursor.head_tok.id() == key.consumer_id,
        observations::gen_issued(cursor.gen_receipt, key.gen_log),
        cursor.gen_receipt.1@.0 == cursor.head_tok@.gen_stamp,
    ensures
        state.consumer_auth@ == cursor.head_tok@,
        if state.generations.contains_key(cursor.head_tok@.gen_stamp) {
            let g = cursor.head_tok@.gen_stamp;
            let eg = GenEntry::from_parts(state.generations[g]);
            let f = eg.fixed@;
            &&& gen_entry_valid(key, *state, g)
            &&& eg.life.is_some()
            &&& eg.retired.is_none()
            &&& ({
                let life = Life::from_parts(eg.life.unwrap());
                &&& f == cursor.gen_receipt.1@.1
                &&& eg.instance == f.instance && life.instance == f.instance
                &&& life.key == guarded_key(f.key, f.owner, f.share_id)
                &&& life.valid_with_link(eg.link_point@)
                &&& life.loaned_word.is_some() == cursor.head_tok@.word_loaned
                &&& match life.loaned_word {
                    None => cursor.head_tok@.word_loan_hist.is_none(),
                    Some((_, lw_pt)) => cursor.head_tok@.word_loan_hist == Some((S::spsc_claim_history())(lw_pt)),
                }
                &&& life.consumed == cursor.head_tok@.gen_consumed
                &&& life.vacated == cursor.head_tok@.gen_vacated
                &&& S::accepts(f.key, f.owner.1@.chunk_value().slot_values())
                &&& f.key.slots() == key.slots
                &&& (forall |i: int| 0 <= i < key.slots ==>
                    #[trigger] f.key.cells[i] == S::physical_cell(f.owner.1@.chunk_value().slot_values()[i]))
                &&& f.key.empty == S::link_vacancy()
                &&& S::is_link(f.key.link)
            })
        } else {
            &&& state.staged_next matches Some(sn_parts) && {
                let sn = StagedNext::from_parts(sn_parts);
                let f = sn.fixed@;
                let life = Life::from_parts(sn.life);
                &&& sn.generation == cursor.head_tok@.gen_stamp
                &&& f == cursor.gen_receipt.1@.1
                &&& sn.instance == f.instance && life.instance == f.instance
                &&& life.key == guarded_key(f.key, f.owner, f.share_id)
                &&& life.valid() && life.loaned_word.is_none()
                &&& !cursor.head_tok@.word_loaned
                &&& cursor.head_tok@.word_loan_hist.is_none()
                &&& life.consumed == cursor.head_tok@.gen_consumed
                &&& life.consumed == life.end
                &&& life.frozen.is_none()
                &&& S::accepts(f.key, f.owner.1@.chunk_value().slot_values())
                &&& f.key.slots() == key.slots
                &&& (forall |i: int| 0 <= i < key.slots ==>
                    #[trigger] f.key.cells[i] == S::physical_cell(f.owner.1@.chunk_value().slot_values()[i]))
                &&& f.key.empty == S::link_vacancy()
                &&& S::is_link(f.key.link)
            }
        },
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    state.consumer_auth.agree(&cursor.head_tok);
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, &cursor.gen_receipt,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    let ghost g = cursor.head_tok@.gen_stamp;
    if state.generations.contains_key(g) {
        assert(gen_entry_valid(key, *state, g));
    } else {
        assert(state.staged_next.is_some());
        let ghost sn = StagedNext::from_parts(state.staged_next.unwrap());
        assert(sn.generation == g);
        assert(phase_valid(key, *state));
        assert(state.phase_auth@.link_published.is_some());
        assert(state.phase_auth@.staged_gen == Some(g));
    }
}

/// Commits lending the front slot (`Published -> Loaned`) AND registers an authenticated
/// `PubReceipt<T>` proving the lent item matches `pub_table` at exact FIFO position `consumed`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_lend_slot_with_pub<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
    after_acq: ThreadView,
) -> (tracked out: (Ghost<nat>, PubReceipt<T>))
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.generations.contains_key(g),
        g == prior_state.consumer_auth@.gen_stamp,
        ({
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            let new_e = GenEntry::from_parts(old(state).generations[g]);
            let lp = old_e.link_point@;
            &&& old_e.life.is_some()
            &&& new_e.life.is_some()
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& after_life == Life::from_parts(new_e.life.unwrap())
            &&& *old(state) == (LiveState { generations: old(state).generations, ..prior_state })
            &&& old(state).generations =~= prior_state.generations.insert(g, (
                (old_e.fixed, old_e.instance),
                (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.valid_with_link(lp)
            &&& before_life.loaned_word.is_none()
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.instance == before_life.instance
            &&& after_life.consumed == before_life.consumed
            &&& after_life.floor == after_acq
            &&& after_acq.contains(before_life.message(before_life.consumed).unwrap().message)
            &&& after_acq.contains(before_life.floor)
            &&& before_life.records.contains_key(before_life.consumed)
            &&& after_life.reader@.lent == Some(before_life.records[before_life.consumed])
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.vacated == before_life.vacated
            &&& after_life.points == before_life.points
            &&& after_life.messages == before_life.messages
            &&& after_life.records == before_life.records.remove(before_life.consumed)
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.consumed < before_life.end
            &&& Some(before_life.consumed) != before_life.frozen
            &&& before_life.marks.contains_key(before_life.consumed)
            &&& before_life.state(before_life.consumed) is Published
            &&& after_life.state(before_life.consumed) is Loaned
            &&& after_life.marks[before_life.consumed].id() == before_life.marks[before_life.consumed].id()
            &&& after_life.marks[before_life.consumed]@.granted == before_life.marks[before_life.consumed]@.granted
            &&& after_acq.contains(before_life.marks[before_life.consumed]@.granted)
            &&& forall |p: int| before_life.marks.contains_key(p) && p != before_life.consumed ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
        }),
    ensures
        live_inv(key, *final(state)),
        final(state).generations == old(state).generations,
        final(state).pub_table == old(state).pub_table,
        final(state).consumer_auth == old(state).consumer_auth,
        observations::pub_issued(out.1, key.pub_log),
        after_acq.contains(out.1.1@.4),
        out.1.1@.0 == before_life.consumed,
        out.1.1@.1 == g,
        out.1.1@.2 == before_life.marks[before_life.consumed].id(),
        out.1.1@.3 == S::item(before_life.records[before_life.consumed].0),
        2 * (before_life.consumed + 1) <= final(state).tails@.positions()[out.0@],
{
    let ghost cov = commit_lend_slot(key, prior_state, state, g, before_life, after_life, after_acq);
    reveal(live_inv);
    let ghost pos = before_life.consumed;
    assert(0 <= pos
        && state.pub_table@.contains_key(pos)
        && state.pub_table@[pos].0 == g
        && state.pub_table@[pos].1 == before_life.marks[pos].id()
        && state.pub_table@[pos].2 == S::item(before_life.records[pos].0)
    ) by {
        reveal(pub_valid);
        assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
        assert(prior_state.pub_table@.contains_key(pos));
        let (gp, mid, it, _) = prior_state.pub_table@[pos];
        assert(0 <= pos);
        assert(prior_state.generations.contains_key(gp));
        if gp != g {
            reveal(gen_intervals_valid);
            assert(gen_intervals_valid(prior_state.generations));
            assert(gen_entry_valid(key, prior_state, g)) by { reveal(gen_entry_valid_fields); };
            assert(gen_entry_valid(key, prior_state, gp)) by { reveal(gen_entry_valid_fields); };
            let f_g = GenEntry::from_parts(prior_state.generations[g]).fixed@;
            let f_gp = GenEntry::from_parts(prior_state.generations[gp]).fixed@;
            assert(before_life.valid_with_link(GenEntry::from_parts(prior_state.generations[g]).link_point@)) by {
                reveal(gen_entry_valid_fields);
            };
            assert(before_life.key.first == f_g.key.first) by { reveal(gen_entry_valid_fields); };
            assert(f_g.key.first <= pos < before_life.end);
            if gp < g {
                assert(gen_frozen(GenEntry::from_parts(prior_state.generations[gp])) matches Some(fr_gp) && fr_gp <= f_g.key.first);
                let fr_gp = gen_frozen(GenEntry::from_parts(prior_state.generations[gp])).unwrap();
                assert(pos < fr_gp);
                assert(false);
            } else {
                assert(gen_frozen(GenEntry::from_parts(prior_state.generations[g])) matches Some(fr_g) && fr_g <= f_gp.key.first);
                let fr_g = gen_frozen(GenEntry::from_parts(prior_state.generations[g])).unwrap();
                assert(before_life.frozen == Some(fr_g));
                assert(pos < fr_g);
                assert(f_gp.key.first <= pos);
                assert(false);
            }
        }
        assert(gp == g);
    };
    let ghost (gp, mid, it, pv) = state.pub_table@[pos];
    assert(after_acq.contains(pv)) by {
        reveal(pub_valid);
        assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
        assert(prior_state.pub_table@[pos].0 == g);
        assert(gen_entry_valid(key, prior_state, g));
        reveal(gen_entry_valid_fields);
        ThreadView::contains_trans(after_acq, before_life.message(pos).unwrap().message, pv);
    };
    let tracked receipt = observations::register_pub(
        &mut state.pub_log, &state.pub_log_inst, state.pub_table@, pos, gp, mid, it, pv,
    );
    (Ghost(cov), receipt)
}

/// Moving the front word between the reader and the generation keeps its history.
pub(in crate::queues) open spec fn changes_word_custody<T, S: SlotStorage<T>>(
    prior_state: LiveState<T, S>, state: LiveState<T, S>, g: nat,
    before_life: LiveSlots<T, S>, after_life: LiveSlots<T, S>, now_loaned: bool, new_hist: Option<ClaimedHistory>,
) -> bool {
    let old_e = GenEntry::from_parts(prior_state.generations[g]);
    let new_e = GenEntry::from_parts(state.generations[g]);
    let lp = old_e.link_point@;
    &&& old_e.life.is_some()
    &&& new_e.life.is_some()
    &&& before_life == Life::from_parts(old_e.life.unwrap())
    &&& after_life == Life::from_parts(new_e.life.unwrap())
    &&& state == (LiveState { generations: state.generations, ..prior_state })
    &&& state.generations =~= prior_state.generations.insert(g, (
        (old_e.fixed, old_e.instance),
        (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
            (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
    ))
    &&& after_life.valid_with_link(lp)
    &&& after_life.loaned_word.is_some() == now_loaned
    &&& match after_life.loaned_word {
        None => new_hist.is_none(),
        Some((_, lw_pt)) => new_hist == Some((S::spsc_claim_history())(lw_pt)),
    }
    &&& after_life.with_link_word(lp).all_points() == before_life.with_link_word(lp).all_points()
    &&& after_life.key == before_life.key
    &&& after_life.instance == before_life.instance
    &&& after_life.consumed == before_life.consumed
    &&& after_life.end == before_life.end
    &&& after_life.frozen == before_life.frozen
    &&& after_life.floor == before_life.floor
    &&& after_life.vacated == before_life.vacated
    &&& after_life.empties == before_life.empties
    &&& after_life.messages == before_life.messages
    &&& after_life.records == before_life.records
    &&& after_life.marks == before_life.marks
    &&& after_life.reader@ == before_life.reader@
}

#[verifier::spinoff_prover]
proof fn loan_preserves_publications<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, prior_state: LiveState<T, S>, state: LiveState<T, S>, g: nat,
    before_life: LiveSlots<T, S>, after_life: LiveSlots<T, S>, now_loaned: bool, new_hist: Option<ClaimedHistory>,
)
    requires
        live_inv(key, prior_state),
        prior_state.generations.contains_key(g), g == prior_state.consumer_auth@.gen_stamp,
        changes_word_custody(prior_state, state, g, before_life, after_life, now_loaned, new_hist),
    ensures
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
    };
}

#[verifier::spinoff_prover]
proof fn loan_preserves_generations<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, prior_state: LiveState<T, S>, state: LiveState<T, S>, g: nat,
    before_life: LiveSlots<T, S>, after_life: LiveSlots<T, S>, now_loaned: bool, new_hist: Option<ClaimedHistory>,
)
    requires
        live_inv(key, prior_state),
        prior_state.generations.contains_key(g), g == prior_state.consumer_auth@.gen_stamp,
        changes_word_custody(prior_state, state, g, before_life, after_life, now_loaned, new_hist),
    ensures
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
        gen_intervals_valid(state.generations),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        if gx != g {
            let e_gx = GenEntry::from_parts(state.generations[gx]);
            if e_gx.link_handoff.is_some() {
                let lh = FrozenLinkHandoff::from_parts(e_gx.link_handoff.unwrap());
                if state.generations.contains_key(lh.next_gen) {
                    assert(GenEntry::from_parts(state.generations[lh.next_gen]).fixed
                        == GenEntry::from_parts(prior_state.generations[lh.next_gen]).fixed);
                    assert(GenEntry::from_parts(state.generations[lh.next_gen]).consumer_start
                        == GenEntry::from_parts(prior_state.generations[lh.next_gen]).consumer_start);
                }
            }
        }
    };
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert(gen_intervals_valid(prior_state.generations));
    };
}

/// Commits withdrawing or restoring the consumer's front slot atomic word (`loaned_word`: `None <-> Some`)
/// while the front slot is in `Hold::Loaned`, updating `consumer_auth@.word_loaned`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_word_loan_toggle<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked consumer_tok: &mut ConsumerHeadTok,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
    now_loaned: bool,
    new_hist: Option<ClaimedHistory>,
)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.generations.contains_key(g),
        old(consumer_tok).id() == key.consumer_id,
        old(consumer_tok)@ == prior_state.consumer_auth@,
        g == prior_state.consumer_auth@.gen_stamp,
        changes_word_custody(prior_state, *old(state), g, before_life, after_life, now_loaned, new_hist),
    ensures
        live_inv(key, *final(state)),
        final(consumer_tok).id() == key.consumer_id,
        final(consumer_tok)@ == (ConsumerHeadState {
            word_loaned: now_loaned, word_loan_hist: new_hist, ..old(consumer_tok)@
        }),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    loan_preserves_generations(key, prior_state, *state, g, before_life, after_life, now_loaned, new_hist);
    loan_preserves_publications(key, prior_state, *state, g, before_life, after_life, now_loaned, new_hist);
    state.consumer_auth.agree(consumer_tok);
    let ghost prior_c = prior_state.consumer_auth@;
    state.consumer_auth.update(consumer_tok, ConsumerHeadState {
        word_loaned: now_loaned, word_loan_hist: new_hist, ..prior_c
    });
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior_state.generations, prior_state.staged_next));
    assert(words_valid(key, *state));
    assert(phase_valid(key, *state));
    assert(consumer_valid(key, *state));
    assert(active_gen_valid(key, *state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_state.tail, prior_state.tails@, prior_state.ledger@, prior_state.generations));
    };
    assert(epoch_reuse_valid(key, *state));
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
}

#[verifier::spinoff_prover]
proof fn preserve_single_gen_entries_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
)
    requires
        live_inv(key, prior_state),
        prior_state.generations.contains_key(g),
        g == prior_state.consumer_auth@.gen_stamp,
        ({
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            let lp = old_e.link_point@;
            let pos = before_life.consumed;
            &&& old_e.life.is_some()
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& state == (LiveState { generations: state.generations, ..prior_state })
            &&& state.generations =~= prior_state.generations.insert(g, (
                (old_e.fixed, old_e.instance),
                (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.valid_with_link(lp)
            &&& before_life.loaned_word.is_none()
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.instance == before_life.instance
            &&& after_life.consumed == pos
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.vacated == before_life.vacated
            &&& after_life.reader@.lent.is_none()
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.marks.contains_key(pos)
            &&& after_life.marks[pos]@.granted == before_life.marks[pos]@.granted
            &&& forall |p: int| before_life.marks.contains_key(p) && p != pos ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
        }),
    ensures
        before_life.valid_with_link(GenEntry::from_parts(prior_state.generations[g]).link_point@),
        before_life.key == guarded_key(
            GenEntry::from_parts(prior_state.generations[g]).fixed@.key,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.owner,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.share_id,
        ),
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    let ghost pos = before_life.consumed;
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(
        before_life.valid_with_link(GenEntry::from_parts(prior_state.generations[g]).link_point@)
        && before_life.key == guarded_key(
            GenEntry::from_parts(prior_state.generations[g]).fixed@.key,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.owner,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.share_id,
        )
    ) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g));
    };
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        if gx == g {
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            let new_e = GenEntry::from_parts(state.generations[g]);
            let f = new_e.fixed@;
            assert(new_e.fixed == old_e.fixed);
            assert(Life::from_parts(new_e.life.unwrap()) == after_life);
            assert(Life::from_parts(old_e.life.unwrap()) == before_life);
            assert forall |p: int| #[trigger] after_life.marks.contains_key(p) && Some(p) != after_life.frozen implies {
                &&& after_life.marks[p]@.granted.contains(f.key.initial)
                &&& exists |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                    && 2 * (p + 1) <= state.tails@.positions()[t]
                    && super::head_cover::view_covers_tail(
                        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                        after_life.marks[p]@.granted, t,
                    )
            } by {
                assert(before_life.marks.contains_key(p));
                assert(Some(p) != before_life.frozen);
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                } else {
                    assert(after_life.marks[pos]@.granted == before_life.marks[pos]@.granted);
                }
                assert(after_life.marks[p]@.granted == before_life.marks[p]@.granted);
                assert(before_life.marks[p]@.granted.contains(f.key.initial));
                let t = choose |t: nat| #[trigger] prior_state.tails@.positions().contains_key(t)
                    && 2 * (p + 1) <= prior_state.tails@.positions()[t]
                    && super::head_cover::view_covers_tail(
                        prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
                        key.words.window() as int, before_life.marks[p]@.granted, t,
                    );
                assert(state.tails@.positions().contains_key(t));
            };
        } else {
            let e_gx = GenEntry::from_parts(state.generations[gx]);
            if e_gx.link_handoff.is_some() {
                let lh = FrozenLinkHandoff::from_parts(e_gx.link_handoff.unwrap());
                if state.generations.contains_key(lh.next_gen) {
                    assert(GenEntry::from_parts(state.generations[lh.next_gen]).fixed
                        == GenEntry::from_parts(prior_state.generations[lh.next_gen]).fixed);
                    assert(GenEntry::from_parts(state.generations[lh.next_gen]).consumer_start
                        == GenEntry::from_parts(prior_state.generations[lh.next_gen]).consumer_start);
                }
            }
        }
    };
}

#[verifier::spinoff_prover]
proof fn finish_single_gen_live_inv<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.generations.contains_key(g),
        ({
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            &&& old_e.life.is_some()
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& state == (LiveState { generations: state.generations, ..prior_state })
            &&& state.generations =~= prior_state.generations.insert(g, (
                (old_e.fixed, old_e.instance),
                (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.key == before_life.key
            &&& after_life.consumed == before_life.consumed
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.vacated == before_life.vacated
            &&& after_life.loaned_word == before_life.loaned_word
        }),
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
    ensures
        live_inv(key, state),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior_state.generations, prior_state.staged_next));
    assert(words_valid(key, state));
    assert(phase_valid(key, state));
    assert(consumer_valid(key, state));
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert(gen_intervals_valid(prior_state.generations));
    };
    assert(active_gen_valid(key, state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_state.tail, prior_state.tails@, prior_state.ledger@, prior_state.generations));
    };
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state));
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
}

#[verifier::spinoff_prover]
proof fn commit_give_back_slot_pub_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_gens: Map<nat, GenEntryParts<T, S>>,
    next_gens: Map<nat, GenEntryParts<T, S>>,
    pub_table: Map<int, (nat, Loc, T, ThreadView)>,
    pub_slots_map: Map<int, (nat, Loc)>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
)
    requires
        pub_valid(key, prior_gens, pub_table, pub_slots_map),
        prior_gens.contains_key(g),
        ({
            let old_e = GenEntry::from_parts(prior_gens[g]);
            let lp = old_e.link_point@;
            let pos = before_life.consumed;
            let slot = before_life.key.index(pos);
            let full = after_life.with_link_word(lp);
            &&& old_e.life.is_some()
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& before_life.key == guarded_key(old_e.fixed@.key, old_e.fixed@.owner, old_e.fixed@.share_id)
            &&& next_gens =~= prior_gens.insert(g, (
                (old_e.fixed, old_e.instance),
                (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& before_life.loaned_word.is_none()
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.consumed == pos
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.floor == before_life.floor
            &&& after_life.points == before_life.points
            &&& after_life.messages == before_life.messages
            &&& before_life.reader@.lent matches Some(rec)
                && after_life.records == before_life.records.insert(pos, rec)
            &&& after_life.reader@.lent.is_none()
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.marks.contains_key(pos)
            &&& Some(pos) != before_life.frozen
            &&& before_life.state(pos) is Loaned
            &&& after_life.state(pos) is Published
            &&& after_life.marks[pos].id() == before_life.marks[pos].id()
            &&& after_life.marks[pos]@.granted == before_life.marks[pos]@.granted
            &&& forall |p: int| before_life.marks.contains_key(p) && p != pos ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
            &&& full.messages[slot] matches Some(msg)
                && full.all_points()[slot].get_timestamp(after_life.floor) matches Some(f)
                && msg.stamp <= f
                && after_life.floor.contains(msg.message)
        }),
    ensures
        pub_valid(key, next_gens, pub_table, pub_slots_map),
{
    reveal(pub_valid);
    after_life.from_parts_spec_pack();
    let ghost pos = before_life.consumed;
    let ghost eg_g = GenEntry::from_parts(prior_gens[g]);
    let ghost lp = eg_g.link_point@;
    assert(next_gens.dom() =~= prior_gens.dom());
    assert forall |p: int| #[trigger] pub_table.contains_key(p) implies {
        let (gp, mid, it, pv) = pub_table[p];
        &&& 0 <= p
        &&& pub_slots_map.contains_key(p)
        &&& pub_slots_map[p] == (gp, mid)
        &&& next_gens.contains_key(gp)
        &&& ({
            let eg = GenEntry::from_parts(next_gens[gp]);
            let p_slot = eg.fixed@.key.index(p);
            match (eg.life, eg.retired) {
                (Some(lp2), None) => {
                    let lx = Life::from_parts(lp2);
                    &&& eg.fixed@.key.first <= p < lx.end
                    &&& (lx.frozen matches Some(fr) ==> p < fr)
                    &&& lx.marks.contains_key(p)
                    &&& lx.marks[p].id() == mid
                    &&& pv.contains(lx.marks[p]@.granted)
                    &&& !(lx.state(p) is Claimed)
                    &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                    &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                    &&& (lx.state(p) is Loaned ==> (lx.messages[p_slot] matches Some(msg) && msg.message.contains(pv)))
                    &&& (lx.state(p) is Published ==> {
                        let full = lx.with_link_word(eg.link_point@);
                        &&& full.messages[p_slot] matches Some(msg)
                        &&& msg.message.contains(pv)
                        &&& (pv.contains(msg.message)
                            || (p == lx.consumed && lx.floor.contains(msg.message)))
                        &&& (
                            (full.all_points()[p_slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                            || (p == lx.consumed
                                && (full.all_points()[p_slot].get_timestamp(lx.floor) matches Some(f)
                                    && msg.stamp <= f))
                        )
                    })
                },
                (None, Some(rp)) => {
                    let ret = RetiredLife::from_parts(rp);
                    &&& eg.fixed@.key.first <= p < ret.frozen
                    &&& ret.marks.contains_key(p)
                    &&& ret.marks[p].id() == mid
                    &&& pv.contains(ret.marks[p]@.granted)
                },
                _ => false,
            }
        })
    } by {
        let (gp, _, _, _) = pub_table[p];
        if gp == g {
            assert(after_life.with_link_word(lp).all_points() =~= before_life.with_link_word(lp).all_points());
            assert(after_life.with_link_word(lp).messages =~= before_life.with_link_word(lp).messages);
            assert(before_life.marks.contains_key(p));
            if p != pos {
                assert(after_life.marks[p] == before_life.marks[p]);
                assert(after_life.state(p) == before_life.state(p));
            } else {
                assert(eg_g.fixed@.key.index(pos) == before_life.key.index(pos));
            }
        }
    };
    assert forall |gx: nat| #[trigger] next_gens.contains_key(gx) implies {
        let eg = GenEntry::from_parts(next_gens[gx]);
        eg.life matches Some(lp2) ==> {
            let lx = Life::from_parts(lp2);
            forall |p: int| #[trigger] lx.marks.contains_key(p)
                && !(lx.state(p) is Claimed)
                && Some(p) != lx.frozen
                ==> pub_table.contains_key(p)
        }
    } by {
        assert(prior_gens.contains_key(gx));
        if gx == g {
            assert forall |p: int| #[trigger] after_life.marks.contains_key(p)
                && !(after_life.state(p) is Claimed)
                && Some(p) != after_life.frozen
                implies pub_table.contains_key(p) by {
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                }
                assert(pub_table.contains_key(p));
            };
        }
    };
}

/// Commits giving back a lent front slot (`Loaned -> Published`) with zero runtime instructions,
/// leaving `cursor.reader@.hold == Hold::Free` so `Consumer<Multi>` can park cleanly after
/// `peek_with` or a `drain_while` stop.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_give_back_slot<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.generations.contains_key(g),
        g == prior_state.consumer_auth@.gen_stamp,
        ({
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            let new_e = GenEntry::from_parts(old(state).generations[g]);
            let lp = old_e.link_point@;
            let pos = before_life.consumed;
            let slot = before_life.key.index(pos);
            let full = after_life.with_link_word(lp);
            &&& old_e.life.is_some()
            &&& new_e.life.is_some()
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& after_life == Life::from_parts(new_e.life.unwrap())
            &&& *old(state) == (LiveState { generations: old(state).generations, ..prior_state })
            &&& old(state).generations =~= prior_state.generations.insert(g, (
                (old_e.fixed, old_e.instance),
                (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.valid_with_link(lp)
            &&& before_life.loaned_word.is_none()
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.instance == before_life.instance
            &&& after_life.consumed == pos
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.floor == before_life.floor
            &&& after_life.vacated == before_life.vacated
            &&& after_life.points == before_life.points
            &&& after_life.messages == before_life.messages
            &&& before_life.reader@.lent matches Some(rec)
                && after_life.records == before_life.records.insert(pos, rec)
            &&& after_life.reader@.lent.is_none()
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.marks.contains_key(pos)
            &&& Some(pos) != before_life.frozen
            &&& before_life.state(pos) is Loaned
            &&& after_life.state(pos) is Published
            &&& after_life.marks[pos].id() == before_life.marks[pos].id()
            &&& after_life.marks[pos]@.granted == before_life.marks[pos]@.granted
            &&& forall |p: int| before_life.marks.contains_key(p) && p != pos ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
            &&& full.messages[slot] matches Some(msg)
                && full.all_points()[slot].get_timestamp(after_life.floor) matches Some(f)
                && msg.stamp <= f
        }),
    ensures
        live_inv(key, *final(state)),
        *final(state) == *old(state),
{
    preserve_single_gen_entries_valid(key, prior_state, *state, g, before_life, after_life);
    assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value())) by {
        reveal(live_inv);
    };
    let old_e = GenEntry::from_parts(prior_state.generations[g]);
    let lp = old_e.link_point@;
    let pos = before_life.consumed;
    assert(before_life.valid_with_link(lp)) by {
        reveal(live_inv);
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g));
    };
    let full = before_life.with_link_word(lp);
    assert(full.floor.contains(full.message(pos).unwrap().message));
    commit_give_back_slot_pub_valid(
        key, prior_state.generations, state.generations,
        state.pub_table@, state.pub_slots_map.value(),
        g, before_life, after_life,
    );
    finish_single_gen_live_inv(key, prior_state, *state, g, before_life, after_life);
}

/// Commits taking the front item (`Loaned -> Taken`) during `sc_transfer`, leaving `consumed` and
/// `vacated` unchanged until `Sink::push` either accepts (`commit_retire_taken_slot`) or rejects
/// (`commit_republish_slot`).
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_take_slot<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.generations.contains_key(g),
        g == prior_state.consumer_auth@.gen_stamp,
        ({
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            let new_e = GenEntry::from_parts(old(state).generations[g]);
            let lp = old_e.link_point@;
            let pos = before_life.consumed;
            let slot = before_life.key.index(pos);
            &&& old_e.life.is_some()
            &&& new_e.life.is_some()
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& after_life == Life::from_parts(new_e.life.unwrap())
            &&& *old(state) == (LiveState { generations: old(state).generations, ..prior_state })
            &&& old(state).generations =~= prior_state.generations.insert(g, (
                (old_e.fixed, old_e.instance),
                (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.valid_with_link(lp)
            &&& before_life.loaned_word.is_none()
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.instance == before_life.instance
            &&& after_life.consumed == pos
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.vacated == before_life.vacated
            &&& after_life.records == before_life.records
            &&& after_life.reader@.lent.is_none()
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.marks.contains_key(pos)
            &&& Some(pos) != before_life.frozen
            &&& before_life.state(pos) is Loaned
            &&& after_life.state(pos) is Taken
            &&& after_life.marks[pos].id() == before_life.marks[pos].id()
            &&& after_life.marks[pos]@.granted == before_life.marks[pos]@.granted
            &&& forall |p: int| before_life.marks.contains_key(p) && p != pos ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
            &&& forall |i: usize| i < before_life.key.slots() && i != slot ==>
                #[trigger] after_life.with_link_word(lp).all_points()[i]
                    == before_life.with_link_word(lp).all_points()[i]
                && after_life.with_link_word(lp).messages[i]
                    == before_life.with_link_word(lp).messages[i]
        }),
    ensures
        live_inv(key, *final(state)),
        *final(state) == *old(state),
{
    preserve_single_gen_entries_valid(key, prior_state, *state, g, before_life, after_life);
    assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value())) by {
        reveal(live_inv);
    };
    let ghost pos = before_life.consumed;
    let ghost slot = before_life.key.index(pos);
    let ghost lp = GenEntry::from_parts(prior_state.generations[g]).link_point@;
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
            let (gp, mid, it, pv) = state.pub_table@[p];
            &&& 0 <= p
            &&& state.pub_slots_map.value().contains_key(p)
            &&& state.pub_slots_map.value()[p] == (gp, mid)
            &&& state.generations.contains_key(gp)
            &&& ({
                let eg = GenEntry::from_parts(state.generations[gp]);
                let p_slot = eg.fixed@.key.index(p);
                match (eg.life, eg.retired) {
                    (Some(lp2), None) => {
                        let lx = Life::from_parts(lp2);
                        &&& eg.fixed@.key.first <= p < lx.end
                        &&& (lx.frozen matches Some(fr) ==> p < fr)
                        &&& lx.marks.contains_key(p)
                        &&& lx.marks[p].id() == mid
                        &&& pv.contains(lx.marks[p]@.granted)
                        &&& !(lx.state(p) is Claimed)
                        &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                        &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                        &&& (lx.state(p) is Loaned ==> (lx.messages[p_slot] matches Some(msg) && msg.message.contains(pv)))
                        &&& (lx.state(p) is Published ==> {
                            let full = lx.with_link_word(eg.link_point@);
                            &&& full.messages[p_slot] matches Some(msg)
                            &&& msg.message.contains(pv)
                            &&& (pv.contains(msg.message)
                                || (p == lx.consumed && lx.floor.contains(msg.message)))
                            &&& (
                                (full.all_points()[p_slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                                || (p == lx.consumed
                                    && (full.all_points()[p_slot].get_timestamp(lx.floor) matches Some(f)
                                        && msg.stamp <= f))
                            )
                        })
                    },
                    (None, Some(rp)) => {
                        let ret = RetiredLife::from_parts(rp);
                        &&& eg.fixed@.key.first <= p < ret.frozen
                        &&& ret.marks.contains_key(p)
                        &&& ret.marks[p].id() == mid
                        &&& pv.contains(ret.marks[p]@.granted)
                    },
                    _ => false,
                }
            })
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            if gp == g {
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                    if after_life.state(p) is Published {
                        let full_before = before_life.with_link_word(lp);
                        assert(full_before.valid());
                        assert(full_before.live(p) && full_before.live(pos));
                        let p_slot = before_life.key.index(p);
                        before_life.key.index_is_mod(p);
                        if p_slot == slot {
                            full_before.key.same_slot_same_position(p, pos);
                            assert(false);
                        }
                        assert(p_slot != slot);
                    }
                } else {
                    assert(after_life.state(pos) is Taken);
                }
            }
        };
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies {
            let eg = GenEntry::from_parts(state.generations[gx]);
            eg.life matches Some(lp2) ==> {
                let lx = Life::from_parts(lp2);
                forall |p: int| #[trigger] lx.marks.contains_key(p)
                    && !(lx.state(p) is Claimed)
                    && Some(p) != lx.frozen
                    ==> state.pub_table@.contains_key(p)
            }
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            assert(prior_state.generations.contains_key(gx));
            if gx == g {
                assert forall |p: int| #[trigger] after_life.marks.contains_key(p)
                    && !(after_life.state(p) is Claimed)
                    && Some(p) != after_life.frozen
                    implies state.pub_table@.contains_key(p) by {
                    assert(before_life.marks.contains_key(p));
                    if p != pos {
                        assert(after_life.marks[p] == before_life.marks[p]);
                    }
                    assert(prior_state.pub_table@.contains_key(p));
                };
            }
        };
    };
    finish_single_gen_live_inv(key, prior_state, *state, g, before_life, after_life);
}

/// The reader finished one accepted transfer. Only the corresponding generation changed.
pub(in crate::queues) open spec fn retires_taken_slot<T, S: SlotStorage<T>>(
    prior_state: LiveState<T, S>, state: LiveState<T, S>, g: nat,
    before_life: LiveSlots<T, S>, after_life: LiveSlots<T, S>,
) -> bool {
    let old_e = GenEntry::from_parts(prior_state.generations[g]);
    let new_e = GenEntry::from_parts(state.generations[g]);
    let lp = old_e.link_point@;
    let pos = before_life.consumed;
    let slot = before_life.key.index(pos);
    &&& old_e.life.is_some()
    &&& new_e.life.is_some()
    &&& before_life == Life::from_parts(old_e.life.unwrap())
    &&& after_life == Life::from_parts(new_e.life.unwrap())
    &&& state == (LiveState { generations: state.generations, ..prior_state })
    &&& state.generations =~= prior_state.generations.insert(g, (
        (old_e.fixed, old_e.instance),
        (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
            (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
    ))
    &&& after_life.valid_with_link(lp)
    &&& before_life.loaned_word.is_none()
    &&& after_life.loaned_word.is_none()
    &&& after_life.key == before_life.key
    &&& after_life.instance == before_life.instance
    &&& after_life.consumed == pos + 1
    &&& after_life.end == before_life.end
    &&& after_life.frozen == before_life.frozen
    &&& after_life.floor == before_life.floor
    &&& after_life.points == before_life.points
    &&& after_life.messages == before_life.messages
    &&& after_life.records == before_life.records
    &&& after_life.vacated == before_life.vacated.insert(slot, Vacated { ticket: pos, seen: after_life.floor })
    &&& after_life.marks.dom() == before_life.marks.dom()
    &&& before_life.marks.contains_key(pos)
    &&& Some(pos) != before_life.frozen
    &&& before_life.state(pos) is Taken
    &&& after_life.state(pos) is Retired
    &&& after_life.reader@.lent.is_none()
    &&& after_life.marks[pos].id() == before_life.marks[pos].id()
    &&& after_life.marks[pos]@.granted == before_life.marks[pos]@.granted
    &&& forall |p: int| before_life.marks.contains_key(p) && p != pos ==>
        #[trigger] after_life.marks[p] == before_life.marks[p]
}

/// Retiring a consumed slot preserves every recorded publication.
#[verifier::spinoff_prover]
proof fn retire_taken_slot_publications<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, prior_state: LiveState<T, S>, state: LiveState<T, S>, g: nat,
    before_life: LiveSlots<T, S>, after_life: LiveSlots<T, S>,
)
    requires
        live_inv(key, prior_state),
        prior_state.generations.contains_key(g),
        retires_taken_slot(prior_state, state, g, before_life, after_life),
    ensures pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    let ghost pos = before_life.consumed;
    let ghost lp = GenEntry::from_parts(prior_state.generations[g]).link_point@;
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
            let (gp, mid, it, pv) = state.pub_table@[p];
            &&& 0 <= p
            &&& state.pub_slots_map.value().contains_key(p)
            &&& state.pub_slots_map.value()[p] == (gp, mid)
            &&& state.generations.contains_key(gp)
            &&& ({
                let eg = GenEntry::from_parts(state.generations[gp]);
                let p_slot = eg.fixed@.key.index(p);
                match (eg.life, eg.retired) {
                    (Some(lp2), None) => {
                        let lx = Life::from_parts(lp2);
                        &&& eg.fixed@.key.first <= p < lx.end
                        &&& (lx.frozen matches Some(fr) ==> p < fr)
                        &&& lx.marks.contains_key(p)
                        &&& lx.marks[p].id() == mid
                        &&& pv.contains(lx.marks[p]@.granted)
                        &&& !(lx.state(p) is Claimed)
                        &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                        &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                        &&& (lx.state(p) is Loaned ==> (lx.messages[p_slot] matches Some(msg) && msg.message.contains(pv)))
                        &&& (lx.state(p) is Published ==> {
                            let full = lx.with_link_word(eg.link_point@);
                            &&& full.messages[p_slot] matches Some(msg)
                            &&& msg.message.contains(pv)
                            &&& (pv.contains(msg.message)
                                || (p == lx.consumed && lx.floor.contains(msg.message)))
                            &&& (
                                (full.all_points()[p_slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                                || (p == lx.consumed
                                    && (full.all_points()[p_slot].get_timestamp(lx.floor) matches Some(f)
                                        && msg.stamp <= f))
                            )
                        })
                    },
                    (None, Some(rp)) => {
                        let ret = RetiredLife::from_parts(rp);
                        &&& eg.fixed@.key.first <= p < ret.frozen
                        &&& ret.marks.contains_key(p)
                        &&& ret.marks[p].id() == mid
                        &&& pv.contains(ret.marks[p]@.granted)
                    },
                    _ => false,
                }
            })
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            if gp == g {
                assert(after_life.with_link_word(lp).all_points() =~= before_life.with_link_word(lp).all_points());
                assert(after_life.with_link_word(lp).messages =~= before_life.with_link_word(lp).messages);
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                    assert(after_life.state(p) == before_life.state(p));
                } else {
                    assert(after_life.state(pos) is Retired);
                }
            }
        };
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies {
            let eg = GenEntry::from_parts(state.generations[gx]);
            eg.life matches Some(lp2) ==> {
                let lx = Life::from_parts(lp2);
                forall |p: int| #[trigger] lx.marks.contains_key(p)
                    && !(lx.state(p) is Claimed)
                    && Some(p) != lx.frozen
                    ==> state.pub_table@.contains_key(p)
            }
        } by {
            assert(pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value()));
            assert(prior_state.generations.contains_key(gx));
            if gx == g {
                assert forall |p: int| #[trigger] after_life.marks.contains_key(p)
                    && !(after_life.state(p) is Claimed)
                    && Some(p) != after_life.frozen
                    implies state.pub_table@.contains_key(p) by {
                    assert(before_life.marks.contains_key(p));
                    if p != pos {
                        assert(after_life.marks[p] == before_life.marks[p]);
                    }
                    assert(prior_state.pub_table@.contains_key(p));
                };
            }
        };
    };
}

/// The publication's grant stays valid. Other generations keep their links and intervals.
#[verifier::spinoff_prover]
proof fn retire_taken_slot_generations<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, prior_state: LiveState<T, S>, state: LiveState<T, S>, g: nat,
    before_life: LiveSlots<T, S>, after_life: LiveSlots<T, S>,
)
    requires
        live_inv(key, prior_state),
        prior_state.generations.contains_key(g),
        g == prior_state.consumer_auth@.gen_stamp,
        retires_taken_slot(prior_state, state, g, before_life, after_life),
    ensures
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
        gen_intervals_valid(state.generations),
{
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    let ghost pos = before_life.consumed;
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior_state.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior_state, gx));
        if gx == g {
            let f = GenEntry::from_parts(state.generations[g]).fixed@;
            assert forall |p: int| #[trigger] after_life.marks.contains_key(p) && Some(p) != after_life.frozen implies {
                &&& after_life.marks[p]@.granted.contains(f.key.initial)
                &&& exists |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                    && 2 * (p + 1) <= state.tails@.positions()[t]
                    && super::head_cover::view_covers_tail(
                        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                        after_life.marks[p]@.granted, t,
                    )
            } by {
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                }
            };
        } else {
            let e_gx = GenEntry::from_parts(state.generations[gx]);
            if e_gx.link_handoff.is_some() {
                let lh = FrozenLinkHandoff::from_parts(e_gx.link_handoff.unwrap());
                assert(g <= gx < lh.next_gen);
                if state.generations.contains_key(lh.next_gen) {
                    assert(state.generations[lh.next_gen] == prior_state.generations[lh.next_gen]);
                    assert(GenEntry::from_parts(state.generations[lh.next_gen]).fixed
                        == GenEntry::from_parts(prior_state.generations[lh.next_gen]).fixed);
                    assert(GenEntry::from_parts(state.generations[lh.next_gen]).consumer_start
                        == GenEntry::from_parts(prior_state.generations[lh.next_gen]).consumer_start);
                }
            }
        }
    };
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert(gen_intervals_valid(prior_state.generations));
    };
}

/// Commits retiring an already-taken slot (`Taken -> Retired`) after `Sink::push` accepts,
/// advancing `consumer_auth@.{gen_consumed, gen_vacated, gen_cover_*}` with zero runtime instructions.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_retire_taken_slot<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked consumer_tok: &mut ConsumerHeadTok,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
    cover_view: ThreadView,
)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.generations.contains_key(g),
        old(consumer_tok).id() == key.consumer_id,
        old(consumer_tok)@ == prior_state.consumer_auth@,
        g == prior_state.consumer_auth@.gen_stamp,
        prior_state.consumer_auth@.head_pos <= 2 * before_life.consumed,
        retires_taken_slot(prior_state, *old(state), g, before_life, after_life),
        cover_view.contains(before_life.marks[before_life.consumed]@.granted),
    ensures
        live_inv(key, *final(state)),
        final(consumer_tok).id() == key.consumer_id,
        final(consumer_tok)@.head_tip == old(consumer_tok)@.head_tip,
        final(consumer_tok)@.head_pos == old(consumer_tok)@.head_pos,
        final(consumer_tok)@.head_view == old(consumer_tok)@.head_view,
        final(consumer_tok)@.gen_stamp == old(consumer_tok)@.gen_stamp,
        final(consumer_tok)@.gen_consumed == before_life.consumed + 1,
        final(state).pub_table == prior_state.pub_table,
        final(state).consumer_auth@.gen_consumed == prior_state.consumer_auth@.gen_consumed + 1,
        prior_state.pub_table@[before_life.consumed].0 == g,
        prior_state.pub_table@[before_life.consumed].1 == before_life.marks[before_life.consumed].id(),
        super::fifo::removals(final(state).pub_table@, final(state).consumer_auth@.gen_consumed)
            == super::fifo::removals(prior_state.pub_table@, prior_state.consumer_auth@.gen_consumed).push(
                super::fifo::entry(prior_state.pub_table@, before_life.consumed),
            ),
        final(consumer_tok)@.gen_vacated == after_life.vacated,
        final(consumer_tok)@.gen_cover_view == cover_view,
        !final(consumer_tok)@.word_loaned,
        final(consumer_tok)@.word_loan_hist.is_none(),
{
    retire_taken_slot_publications(key, prior_state, *state, g, before_life, after_life);
    retire_taken_slot_generations(key, prior_state, *state, g, before_life, after_life);
    reveal(live_inv);
    after_life.from_parts_spec_pack();
    state.consumer_auth.agree(consumer_tok);
    let ghost prior_c = prior_state.consumer_auth@;
    let ghost pos = before_life.consumed;
    super::live::retiring_publication(key, prior_state, g, before_life);
    super::fifo::remove(prior_state.pub_table@, pos);
    let ghost slot = before_life.key.index(pos);
    let ghost lp = GenEntry::from_parts(prior_state.generations[g]).link_point@;
    assert((exists |t: nat| #[trigger] prior_state.tails@.positions().contains_key(t)
        && 2 * (pos + 1) <= prior_state.tails@.positions()[t]
        && super::head_cover::view_covers_tail(
            prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
            key.words.window() as int, before_life.marks[pos]@.granted, t,
        ))
        && before_life.key == guarded_key(
            GenEntry::from_parts(prior_state.generations[g]).fixed@.key,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.owner,
            GenEntry::from_parts(prior_state.generations[g]).fixed@.share_id,
        )
    ) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior_state, g));
    };
    let ghost cover_stamp = choose |t: nat| #[trigger] prior_state.tails@.positions().contains_key(t)
        && 2 * (pos + 1) <= prior_state.tails@.positions()[t]
        && super::head_cover::view_covers_tail(
            prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
            key.words.window() as int, before_life.marks[pos]@.granted, t,
        );
    view_covers_tail_monotonic(
        prior_state.tails@, prior_state.tail, prior_state.epochs@, prior_state.epoch,
        key.words.window() as int, before_life.marks[pos]@.granted, cover_view, cover_stamp,
    );
    state.consumer_auth.update(consumer_tok, ConsumerHeadState {
        gen_consumed: pos + 1,
        gen_vacated: after_life.vacated,
        gen_cover_stamp: cover_stamp,
        gen_cover_view: cover_view,
        ..prior_c
    });
    assert(state.generations.dom() =~= prior_state.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior_state.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior_state.generations, prior_state.staged_next));
    assert(words_valid(key, *state));
    assert(phase_valid(key, *state));
    assert(consumer_valid(key, *state)) by {
        let active_g = state.ledger@.generation_at(state.tails@.tip());
        if g < active_g {
            reveal(gen_intervals_valid);
            assert(gen_intervals_valid(prior_state.generations));
            assert(gen_frozen(GenEntry::from_parts(prior_state.generations[g])) matches Some(fr)
                && fr <= GenEntry::from_parts(prior_state.generations[active_g]).fixed@.key.first);
            assert(before_life.valid_with_link(lp)) by {
                reveal(gen_entry_valid_fields);
                assert(gen_entry_valid(key, prior_state, g));
            };
            assert(pos < before_life.frozen.unwrap());
            assert(pos + 1 <= before_life.frozen.unwrap());
        }
    };
    assert(active_gen_valid(key, *state)) by {
        let active_g = state.ledger@.generation_at(state.tails@.tip());
        if state.tail.hist().value(state.tails@.tip()) & RESIZING == 0 && active_g == g {
            let head = HeadRight::from_parts(state.head);
            assert(head_carries_vacated(after_life, head)) by {
                assert forall |h: nat, i: usize|
                    #![trigger head.positions()[h], after_life.vacated[i]]
                    head.positions().contains_key(h) && i < after_life.key.slots()
                    && after_life.key.first <= after_life.vacated[i].ticket
                    && 2 * after_life.vacated[i].ticket < head.positions()[h]
                    implies head.word().hist().thread_view(h).contains(after_life.vacated[i].seen) by {
                    if i == slot {
                        assert(head.word().hist().contains_timestamp(h));
                        assert(h <= head.tip());
                        if h < head.tip() {
                            assert(head.positions()[h] <= head.positions()[head.tip()]);
                        }
                        assert(head.positions()[head.tip()] <= 2 * pos);
                        assert(after_life.vacated[slot].ticket == pos);
                        assert(false);
                    }
                };
            };
        }
    };
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior_state.tail, prior_state.tails@, prior_state.ledger@, prior_state.generations));
    };
    assert(epoch_reuse_valid(key, *state));
    assert(logs_valid(key, *state));
    assert(cycle_valid(key, *state));
    assert(observer_valid(key, *state));
}

/// Commits republishing a rejected item into the taken front slot (`Taken -> Published`) during
/// `sc_transfer`, using the authenticated `PubReceipt<T>` to prove item identity matches `pub_table`.
#[verifier::spinoff_prover]
proof fn commit_republish_slot_pub_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_gens: Map<nat, GenEntryParts<T, S>>,
    next_gens: Map<nat, GenEntryParts<T, S>>,
    pub_table: Map<int, (nat, Loc, T, ThreadView)>,
    pub_slots_map: Map<int, (nat, Loc)>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
    receipt_item: T,
)
    requires
        pub_valid(key, prior_gens, pub_table, pub_slots_map),
        prior_gens.contains_key(g),
        pub_table.contains_key(before_life.consumed),
        pub_table[before_life.consumed].2 == receipt_item,
        ({
            let old_e = GenEntry::from_parts(prior_gens[g]);
            let lp = old_e.link_point@;
            let pos = before_life.consumed;
            let slot = before_life.key.index(pos);
            let full = after_life.with_link_word(lp);
            &&& old_e.life.is_some()
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& before_life.valid_with_link(lp)
            &&& before_life.key == guarded_key(old_e.fixed@.key, old_e.fixed@.owner, old_e.fixed@.share_id)
            &&& next_gens =~= prior_gens.insert(g, (
                (old_e.fixed, old_e.instance),
                (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.valid_with_link(lp)
            &&& after_life.key == before_life.key
            &&& after_life.consumed == pos
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.records.contains_key(pos)
            &&& S::item(after_life.records[pos].0) == receipt_item
            &&& forall |p: int| p != pos ==> (
                #[trigger] after_life.records.contains_key(p) == before_life.records.contains_key(p)
                && (before_life.records.contains_key(p) ==> after_life.records[p] == before_life.records[p])
            )
            &&& after_life.reader@.lent.is_none()
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.marks.contains_key(pos)
            &&& Some(pos) != before_life.frozen
            &&& before_life.state(pos) is Taken
            &&& after_life.state(pos) is Published
            &&& after_life.marks[pos].id() == before_life.marks[pos].id()
            &&& after_life.marks[pos]@.granted == before_life.marks[pos]@.granted
            &&& forall |p: int| before_life.marks.contains_key(p) && p != pos ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
            &&& full.messages[slot] matches Some(msg)
                && (full.all_points()[slot].get_timestamp(after_life.floor) matches Some(f)
                    && msg.stamp <= f)
                && msg.message.contains(pub_table[pos].3)
                && after_life.floor.contains(msg.message)
            &&& forall |i: usize| i < before_life.key.slots() && i != slot ==>
                #[trigger] full.all_points()[i] == before_life.with_link_word(lp).all_points()[i]
                && full.messages[i] == before_life.with_link_word(lp).messages[i]
        }),
    ensures
        pub_valid(key, next_gens, pub_table, pub_slots_map),
{
    reveal(pub_valid);
    after_life.from_parts_spec_pack();
    let ghost pos = before_life.consumed;
    let ghost slot = before_life.key.index(pos);
    let ghost eg_g = GenEntry::from_parts(prior_gens[g]);
    let ghost lp = eg_g.link_point@;
    assert(next_gens.dom() =~= prior_gens.dom());
    assert forall |p: int| #[trigger] pub_table.contains_key(p) implies {
        let (gp, mid, it, pv) = pub_table[p];
        &&& 0 <= p
        &&& pub_slots_map.contains_key(p)
        &&& pub_slots_map[p] == (gp, mid)
        &&& next_gens.contains_key(gp)
        &&& ({
            let eg = GenEntry::from_parts(next_gens[gp]);
            let p_slot = eg.fixed@.key.index(p);
            match (eg.life, eg.retired) {
                (Some(lp2), None) => {
                    let lx = Life::from_parts(lp2);
                    &&& eg.fixed@.key.first <= p < lx.end
                    &&& (lx.frozen matches Some(fr) ==> p < fr)
                    &&& lx.marks.contains_key(p)
                    &&& lx.marks[p].id() == mid
                    &&& pv.contains(lx.marks[p]@.granted)
                    &&& !(lx.state(p) is Claimed)
                    &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                    &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                    &&& (lx.state(p) is Loaned ==> (lx.messages[p_slot] matches Some(msg) && msg.message.contains(pv)))
                    &&& (lx.state(p) is Published ==> {
                        let full = lx.with_link_word(eg.link_point@);
                        &&& full.messages[p_slot] matches Some(msg)
                        &&& msg.message.contains(pv)
                        &&& (pv.contains(msg.message)
                            || (p == lx.consumed && lx.floor.contains(msg.message)))
                        &&& (
                            (full.all_points()[p_slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                            || (p == lx.consumed
                                && (full.all_points()[p_slot].get_timestamp(lx.floor) matches Some(f)
                                    && msg.stamp <= f))
                        )
                    })
                },
                (None, Some(rp)) => {
                    let ret = RetiredLife::from_parts(rp);
                    &&& eg.fixed@.key.first <= p < ret.frozen
                    &&& ret.marks.contains_key(p)
                    &&& ret.marks[p].id() == mid
                    &&& pv.contains(ret.marks[p]@.granted)
                },
                _ => false,
            }
        })
    } by {
        let (gp, _, _, _) = pub_table[p];
        if gp == g {
            assert(before_life.marks.contains_key(p));
            if p != pos {
                assert(after_life.marks[p] == before_life.marks[p]);
                if after_life.state(p) is Published {
                    let full_before = before_life.with_link_word(lp);
                    assert(full_before.valid());
                    assert(full_before.live(p) && full_before.live(pos));
                    let p_slot = before_life.key.index(p);
                    before_life.key.index_is_mod(p);
                    if p_slot == slot {
                        full_before.key.same_slot_same_position(p, pos);
                        assert(false);
                    }
                    assert(p_slot != slot);
                }
            } else {
                assert(eg_g.fixed@.key.index(pos) == before_life.key.index(pos));
                assert(pub_table[pos].2 == receipt_item);
            }
        }
    };
    assert forall |gx: nat| #[trigger] next_gens.contains_key(gx) implies {
        let eg = GenEntry::from_parts(next_gens[gx]);
        eg.life matches Some(lp2) ==> {
            let lx = Life::from_parts(lp2);
            forall |p: int| #[trigger] lx.marks.contains_key(p)
                && !(lx.state(p) is Claimed)
                && Some(p) != lx.frozen
                ==> pub_table.contains_key(p)
        }
    } by {
        assert(prior_gens.contains_key(gx));
        if gx == g {
            assert forall |p: int| #[trigger] after_life.marks.contains_key(p)
                && !(after_life.state(p) is Claimed)
                && Some(p) != after_life.frozen
                implies pub_table.contains_key(p) by {
                assert(before_life.marks.contains_key(p));
                if p != pos {
                    assert(after_life.marks[p] == before_life.marks[p]);
                }
            };
        }
    };
}

#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_republish_slot<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior_state: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked receipt: &PubReceipt<T>,
    g: nat,
    before_life: LiveSlots<T, S>,
    after_life: LiveSlots<T, S>,
)
    requires
        live_inv(key, prior_state),
        key.observer.is_none() || key.cursor_only,
        prior_state.generations.contains_key(g),
        g == prior_state.consumer_auth@.gen_stamp,
        observations::pub_issued(*receipt, key.pub_log),
        receipt.1@.0 == before_life.consumed,
        receipt.1@.1 == g,
        ({
            let old_e = GenEntry::from_parts(prior_state.generations[g]);
            let new_e = GenEntry::from_parts(old(state).generations[g]);
            let lp = old_e.link_point@;
            let pos = before_life.consumed;
            let slot = before_life.key.index(pos);
            let full = after_life.with_link_word(lp);
            &&& old_e.life.is_some()
            &&& new_e.life.is_some()
            &&& before_life == Life::from_parts(old_e.life.unwrap())
            &&& after_life == Life::from_parts(new_e.life.unwrap())
            &&& *old(state) == (LiveState { generations: old(state).generations, ..prior_state })
            &&& old(state).generations =~= prior_state.generations.insert(g, (
                (old_e.fixed, old_e.instance),
                (((Some(after_life.spec_pack()), None), (old_e.link_point, old_e.link_word)),
                    (old_e.successor, (old_e.consumer_start, old_e.link_handoff))),
            ))
            &&& after_life.valid_with_link(lp)
            &&& before_life.loaned_word.is_none()
            &&& after_life.loaned_word.is_none()
            &&& after_life.key == before_life.key
            &&& after_life.instance == before_life.instance
            &&& after_life.consumed == pos
            &&& after_life.end == before_life.end
            &&& after_life.frozen == before_life.frozen
            &&& after_life.vacated == before_life.vacated
            &&& after_life.records.contains_key(pos)
            &&& S::item(after_life.records[pos].0) == receipt.1@.3
            &&& forall |p: int| p != pos ==> (
                #[trigger] after_life.records.contains_key(p) == before_life.records.contains_key(p)
                && (before_life.records.contains_key(p) ==> after_life.records[p] == before_life.records[p])
            )
            &&& after_life.reader@.lent.is_none()
            &&& after_life.marks.dom() == before_life.marks.dom()
            &&& before_life.marks.contains_key(pos)
            &&& Some(pos) != before_life.frozen
            &&& before_life.state(pos) is Taken
            &&& after_life.state(pos) is Published
            &&& after_life.marks[pos].id() == before_life.marks[pos].id()
            &&& after_life.marks[pos]@.granted == before_life.marks[pos]@.granted
            &&& forall |p: int| before_life.marks.contains_key(p) && p != pos ==>
                #[trigger] after_life.marks[p] == before_life.marks[p]
            &&& full.messages[slot] matches Some(msg)
                && (full.all_points()[slot].get_timestamp(after_life.floor) matches Some(f)
                    && msg.stamp <= f)
                && msg.message.contains(receipt.1@.4)
                && after_life.floor.contains(msg.message)
            &&& forall |i: usize| i < before_life.key.slots() && i != slot ==>
                #[trigger] full.all_points()[i] == before_life.with_link_word(lp).all_points()[i]
                && full.messages[i] == before_life.with_link_word(lp).messages[i]
        }),
    ensures
        live_inv(key, *final(state)),
        super::fifo::removals(final(state).pub_table@, final(state).consumer_auth@.gen_consumed)
            == super::fifo::removals(prior_state.pub_table@, prior_state.consumer_auth@.gen_consumed),
        *final(state) == *old(state),
{
    assert(
        logs_valid(key, prior_state)
        && pub_valid(key, prior_state.generations, prior_state.pub_table@, prior_state.pub_slots_map.value())
    ) by {
        reveal(live_inv);
    };
    observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, receipt, state.pub_table@);
    preserve_single_gen_entries_valid(key, prior_state, *state, g, before_life, after_life);
    commit_republish_slot_pub_valid(
        key, prior_state.generations, state.generations,
        state.pub_table@, state.pub_slots_map.value(),
        g, before_life, after_life, receipt.1@.3,
    );
    finish_single_gen_live_inv(key, prior_state, *state, g, before_life, after_life);
}

#[verifier::spinoff_prover]
proof fn cross_link_retire_intervals_and_pub<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    g_next: nat,
    fr: int,
    old_life: LiveSlots<T, S>,
    retired: RetiredLife,
)
    requires
        live_inv(key, prior),
        prior.generations.contains_key(g),
        g < g_next,
        state.generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| prior.generations.contains_key(gx) && gx != g && gx != g_next ==>
            #[trigger] state.generations[gx] == prior.generations[gx],
        ({
            let e_old_b = GenEntry::from_parts(prior.generations[g]);
            let e_old_a = GenEntry::from_parts(state.generations[g]);
            &&& e_old_b.life matches Some(olp) && Life::from_parts(olp) == old_life
            &&& e_old_b.retired.is_none()
            &&& e_old_a.fixed == e_old_b.fixed
            &&& e_old_a.life.is_none()
            &&& e_old_a.retired matches Some(rp) && RetiredLife::from_parts(rp) == retired
            &&& e_old_a.link_handoff.is_none()
            &&& old_life.frozen == Some(fr)
            &&& old_life.end == fr + 1
            &&& retired.frozen == fr
            &&& retired.marks == old_life.marks
        }),
        prior.generations.contains_key(g_next) ==> ({
            let e_next_b = GenEntry::from_parts(prior.generations[g_next]);
            let e_next_a = GenEntry::from_parts(state.generations[g_next]);
            &&& e_next_b.life.is_some() && e_next_a.life.is_some()
            &&& Life::from_parts(e_next_a.life.unwrap()) == Life::from_parts(e_next_b.life.unwrap())
            &&& e_next_a.fixed == e_next_b.fixed
            &&& e_next_a.retired == e_next_b.retired
            &&& e_next_a.link_point == e_next_b.link_point
            &&& e_next_a.link_word == e_next_b.link_word
            &&& e_next_a.successor == e_next_b.successor
            &&& e_next_a.link_handoff == e_next_b.link_handoff
            &&& e_next_a.consumer_start.is_none()
        }),
        state.pub_table == prior.pub_table,
        state.pub_slots_map == prior.pub_slots_map,
    ensures
        gen_intervals_valid(state.generations),
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
{
    reveal(live_inv);
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let f1 = e1.fixed@;
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& gen_frozen(e1) matches Some(fr1)
            &&& f1.key.first < fr1 <= f2.key.first
            &&& gen_end(e1) == fr1 + 1
            &&& (e1.link_handoff matches Some(lh1) ==> FrozenLinkHandoff::from_parts(lh1).next_gen <= g2)
        } by {
            assert(prior.generations.contains_key(g1) && prior.generations.contains_key(g2));
            assert(gen_intervals_valid(prior.generations));
        };
    };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
            let (gp, mid, it, pv) = state.pub_table@[p];
            &&& 0 <= p
            &&& state.pub_slots_map.value().contains_key(p)
            &&& state.pub_slots_map.value()[p] == (gp, mid)
            &&& state.generations.contains_key(gp)
            &&& ({
                let eg = GenEntry::from_parts(state.generations[gp]);
                let p_slot = eg.fixed@.key.index(p);
                match (eg.life, eg.retired) {
                    (Some(lp), None) => {
                        let lx = Life::from_parts(lp);
                        &&& eg.fixed@.key.first <= p < lx.end
                        &&& (lx.frozen matches Some(fr1) ==> p < fr1)
                        &&& lx.marks.contains_key(p)
                        &&& lx.marks[p].id() == mid
                        &&& pv.contains(lx.marks[p]@.granted)
                        &&& !(lx.state(p) is Claimed)
                        &&& (lx.records.contains_key(p) ==> S::item(lx.records[p].0) == it)
                        &&& (p == lx.consumed ==> (lx.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                        &&& (lx.state(p) is Loaned ==> (lx.messages[p_slot] matches Some(msg) && msg.message.contains(pv)))
                        &&& (lx.state(p) is Published ==> {
                            let full = lx.with_link_word(eg.link_point@);
                            &&& full.messages[p_slot] matches Some(msg)
                            &&& msg.message.contains(pv)
                            &&& (pv.contains(msg.message)
                                || (p == lx.consumed && lx.floor.contains(msg.message)))
                            &&& (
                                (full.all_points()[p_slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                                || (p == lx.consumed
                                    && (full.all_points()[p_slot].get_timestamp(lx.floor) matches Some(f)
                                        && msg.stamp <= f))
                            )
                        })
                    },
                    (None, Some(rp)) => {
                        let ret = RetiredLife::from_parts(rp);
                        &&& eg.fixed@.key.first <= p < ret.frozen
                        &&& ret.marks.contains_key(p)
                        &&& ret.marks[p].id() == mid
                        &&& pv.contains(ret.marks[p]@.granted)
                    },
                    _ => false,
                }
            })
        } by {
            assert(pub_valid(key, prior.generations, prior.pub_table@, prior.pub_slots_map.value()));
            let (gp, _, _, _) = state.pub_table@[p];
            if gp == g {
                assert(retired.marks == old_life.marks);
                assert(retired.frozen == fr);
            }
        };
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies {
            let eg = GenEntry::from_parts(state.generations[gx]);
            eg.life matches Some(lp) ==> {
                let lx = Life::from_parts(lp);
                forall |p: int| #[trigger] lx.marks.contains_key(p)
                    && !(lx.state(p) is Claimed)
                    && Some(p) != lx.frozen
                    ==> state.pub_table@.contains_key(p)
            }
        } by {
            assert(pub_valid(key, prior.generations, prior.pub_table@, prior.pub_slots_map.value()));
            assert(prior.generations.contains_key(gx));
        };
    };
}

#[verifier::spinoff_prover]
proof fn cross_link_retire_gen_entries<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    g_next: nat,
    fr: int,
    f_next: GenFixed<T, S>,
    old_life: LiveSlots<T, S>,
    retired: RetiredLife,
)
    requires
        live_inv(key, prior),
        prior.generations.contains_key(g),
        g == prior.consumer_auth@.gen_stamp,
        g < g_next,
        state.tail == prior.tail,
        state.tails == prior.tails,
        state.epoch == prior.epoch,
        state.epochs == prior.epochs,
        state.ledger == prior.ledger,
        state.consumer_auth@.gen_stamp == g_next,
        state.consumer_auth@.gen_consumed == fr,
        !state.consumer_auth@.word_loaned,
        state.consumer_auth@.word_loan_hist.is_none(),
        state.generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| prior.generations.contains_key(gx) && gx != g && gx != g_next ==>
            #[trigger] state.generations[gx] == prior.generations[gx],
        ({
            let e_old_b = GenEntry::from_parts(prior.generations[g]);
            let e_old_a = GenEntry::from_parts(state.generations[g]);
            &&& e_old_b.life matches Some(olp) && Life::from_parts(olp) == old_life
            &&& e_old_b.retired.is_none()
            &&& e_old_b.successor.is_none()
            &&& e_old_b.link_handoff matches Some(lhp) && FrozenLinkHandoff::from_parts(lhp).next_gen == g_next
            &&& e_old_a.fixed == e_old_b.fixed
            &&& e_old_a.instance == e_old_b.instance
            &&& e_old_a.life.is_none()
            &&& e_old_a.retired matches Some(rp) && RetiredLife::from_parts(rp) == retired
            &&& e_old_a.link_point == e_old_b.link_point && e_old_a.link_point@.is_some()
            &&& e_old_a.link_word.is_none()
            &&& e_old_a.successor.is_none()
            &&& e_old_a.consumer_start.is_none()
            &&& e_old_a.link_handoff.is_none()
            &&& old_life.frozen == Some(fr)
            &&& old_life.end == fr + 1
            &&& retired.valid(e_old_b.fixed@.key.registry, e_old_b.fixed@.key.first)
            &&& e_old_b.fixed@.key.first < retired.frozen
            &&& retired.frozen == fr
            &&& retired.marks == old_life.marks
        }),
        if prior.generations.contains_key(g_next) {
            let e_next_b = GenEntry::from_parts(prior.generations[g_next]);
            let e_next_a = GenEntry::from_parts(state.generations[g_next]);
            &&& state.staged_next == prior.staged_next
            &&& e_next_b.life.is_some() && e_next_a.life.is_some()
            &&& Life::from_parts(e_next_a.life.unwrap()) == Life::from_parts(e_next_b.life.unwrap())
            &&& Life::from_parts(e_next_a.life.unwrap()).consumed == fr
            &&& Life::from_parts(e_next_a.life.unwrap()).loaned_word.is_none()
            &&& e_next_a.fixed == e_next_b.fixed && e_next_b.fixed@ == f_next
            &&& e_next_a.instance == e_next_b.instance
            &&& e_next_a.retired == e_next_b.retired
            &&& e_next_a.link_point == e_next_b.link_point
            &&& e_next_a.link_word == e_next_b.link_word
            &&& e_next_a.successor == e_next_b.successor
            &&& e_next_a.link_handoff == e_next_b.link_handoff
            &&& e_next_a.consumer_start.is_none()
        } else {
            &&& prior.staged_next matches Some(snb_p)
            &&& state.staged_next matches Some(sna_p)
            &&& StagedNext::from_parts(sna_p) == (StagedNext { consumer_start: None, ..StagedNext::from_parts(snb_p) })
            &&& StagedNext::from_parts(snb_p).generation == g_next
            &&& StagedNext::from_parts(snb_p).fixed@ == f_next
        },
    ensures
        forall |gx: nat| #[trigger] state.generations.contains_key(gx) ==> gen_entry_valid(key, state, gx),
{
    reveal(live_inv);
    assert(gen_entry_valid(key, state, g)) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior, g));
        assert(g < state.consumer_auth@.gen_stamp);
    };
    if state.generations.contains_key(g_next) {
        assert(gen_entry_valid(key, state, g_next)) by {
            reveal(gen_entry_valid_fields);
            assert(gen_entry_valid(key, prior, g_next));
        };
    }
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        if gx != g_next && gx != g {
            reveal(gen_entry_valid_fields);
            assert(prior.generations.contains_key(gx));
            assert(state.generations[gx] == prior.generations[gx]);
            assert(gen_entry_valid(key, prior, gx));
            if g < gx && gx < g_next {
                reveal(gen_intervals_valid);
                assert(gen_intervals_valid(prior.generations));
                assert(g_next <= gx);
                assert(false);
            }
            let e_gx = GenEntry::from_parts(state.generations[gx]);
            if e_gx.link_handoff.is_some() {
                let lh_gx = FrozenLinkHandoff::from_parts(e_gx.link_handoff.unwrap());
                if state.generations.contains_key(lh_gx.next_gen) {
                    assert(GenEntry::from_parts(state.generations[lh_gx.next_gen]).fixed
                        == GenEntry::from_parts(prior.generations[lh_gx.next_gen]).fixed);
                    assert(lh_gx.next_gen != g_next) by {
                        reveal(gen_intervals_valid);
                        assert(gen_intervals_valid(prior.generations));
                        if gx < g {
                            assert(lh_gx.next_gen <= g < g_next);
                        } else {
                            assert(g_next < gx < lh_gx.next_gen);
                        }
                    };
                    assert(GenEntry::from_parts(state.generations[lh_gx.next_gen]).consumer_start
                        == GenEntry::from_parts(prior.generations[lh_gx.next_gen]).consumer_start);
                }
            }
        }
    };
}

#[verifier::spinoff_prover]
proof fn cross_link_retire_finish_inv<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
    g_next: nat,
    fr: int,
    f_next: GenFixed<T, S>,
    old_life: LiveSlots<T, S>,
    retired: RetiredLife,
)
    requires
        live_inv(key, prior),
        key.observer.is_none() || key.cursor_only,
        prior.generations.contains_key(g),
        g == prior.consumer_auth@.gen_stamp,
        g < g_next,
        state.tail == prior.tail,
        state.tails == prior.tails,
        state.epoch == prior.epoch,
        state.epochs == prior.epochs,
        state.head == prior.head,
        state.chunk_word == prior.chunk_word,
        state.ledger == prior.ledger,
        state.pub_table == prior.pub_table,
        state.pub_slots_inst == prior.pub_slots_inst,
        state.pub_slots_map == prior.pub_slots_map,
        state.published == prior.published,
        state.tail_reads_inst == prior.tail_reads_inst,
        state.tail_reads == prior.tail_reads,
        state.epoch_reads_inst == prior.epoch_reads_inst,
        state.epoch_reads == prior.epoch_reads,
        state.head_reads_inst == prior.head_reads_inst,
        state.head_reads == prior.head_reads,
        state.chunk_reads_inst == prior.chunk_reads_inst,
        state.chunk_reads == prior.chunk_reads,
        state.gen_log_inst == prior.gen_log_inst,
        observations::gen_recorded(state.gen_log, state.gen_log_inst, all_gen_fixed_map(state.generations, state.staged_next)),
        state.pub_log_inst == prior.pub_log_inst,
        state.pub_log == prior.pub_log,
        state.start_bounds_inst == prior.start_bounds_inst,
        state.start_bounds == prior.start_bounds,
        state.head_bounds_inst == prior.head_bounds_inst,
        state.head_bounds == prior.head_bounds,
        state.cycle_inst == prior.cycle_inst,
        state.cycle_tail == prior.cycle_tail,
        state.cycle_floor == prior.cycle_floor,
        state.cycle_next_id == prior.cycle_next_id,
        state.cycle_active_seq == prior.cycle_active_seq,
        state.cycle_retired_seq == prior.cycle_retired_seq,
        state.take == prior.take,
        state.phase_auth == prior.phase_auth,
        state.phase_var == prior.phase_var,
        state.cycle_floor_auth == prior.cycle_floor_auth,
        state.auth == prior.auth,
        state.consumer_auth.id() == key.consumer_id,
        state.consumer_auth@.head_tip == prior.consumer_auth@.head_tip,
        state.consumer_auth@.head_pos == prior.consumer_auth@.head_pos,
        state.consumer_auth@.head_view == prior.consumer_auth@.head_view,
        state.consumer_auth@.gen_stamp == g_next,
        state.consumer_auth@.gen_consumed == fr,
        prior.consumer_auth@.gen_consumed == fr,
        !state.consumer_auth@.word_loaned,
        state.consumer_auth@.word_loan_hist.is_none(),
        2 * fr <= state.tails@.positions()[state.consumer_auth@.gen_cover_stamp],
        super::head_cover::view_covers_tail(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            state.consumer_auth@.gen_cover_view, state.consumer_auth@.gen_cover_stamp,
        ),
        state.generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| prior.generations.contains_key(gx) && gx != g && gx != g_next ==>
            #[trigger] state.generations[gx] == prior.generations[gx],
        ({
            let e_old_b = GenEntry::from_parts(prior.generations[g]);
            let e_old_a = GenEntry::from_parts(state.generations[g]);
            &&& e_old_b.life matches Some(olp) && Life::from_parts(olp) == old_life
            &&& e_old_b.retired.is_none()
            &&& e_old_b.successor.is_none()
            &&& e_old_b.link_handoff matches Some(lhp) && FrozenLinkHandoff::from_parts(lhp).next_gen == g_next
            &&& e_old_a.fixed == e_old_b.fixed
            &&& e_old_a.instance == e_old_b.instance
            &&& e_old_a.life.is_none()
            &&& e_old_a.retired matches Some(rp) && RetiredLife::from_parts(rp) == retired
            &&& e_old_a.link_point == e_old_b.link_point && e_old_a.link_point@.is_some()
            &&& e_old_a.link_word.is_none()
            &&& e_old_a.successor.is_none()
            &&& e_old_a.consumer_start.is_none()
            &&& e_old_a.link_handoff.is_none()
            &&& old_life.frozen == Some(fr)
            &&& old_life.end == fr + 1
            &&& retired.valid(e_old_b.fixed@.key.registry, e_old_b.fixed@.key.first)
            &&& e_old_b.fixed@.key.first < retired.frozen
            &&& retired.frozen == fr
            &&& retired.marks == old_life.marks
        }),
        if prior.generations.contains_key(g_next) {
            let e_next_b = GenEntry::from_parts(prior.generations[g_next]);
            let e_next_a = GenEntry::from_parts(state.generations[g_next]);
            &&& state.staged_next == prior.staged_next
            &&& e_next_b.life.is_some() && e_next_a.life.is_some()
            &&& Life::from_parts(e_next_a.life.unwrap()) == Life::from_parts(e_next_b.life.unwrap())
            &&& Life::from_parts(e_next_a.life.unwrap()).consumed == fr
            &&& Life::from_parts(e_next_a.life.unwrap()).vacated == state.consumer_auth@.gen_vacated
            &&& Life::from_parts(e_next_a.life.unwrap()).loaned_word.is_none()
            &&& e_next_a.fixed == e_next_b.fixed && e_next_b.fixed@ == f_next
            &&& e_next_a.instance == e_next_b.instance
            &&& e_next_a.retired == e_next_b.retired
            &&& e_next_a.link_point == e_next_b.link_point
            &&& e_next_a.link_word == e_next_b.link_word
            &&& e_next_a.successor == e_next_b.successor
            &&& e_next_a.link_handoff == e_next_b.link_handoff
            &&& e_next_a.consumer_start.is_none()
            &&& (g_next < prior.ledger@.generation_at(prior.tails@.tip()) ==>
                e_next_b.link_handoff.is_some() && e_next_b.link_word.is_some())
        } else {
            &&& g == prior.ledger@.generation_at(prior.tails@.tip())
            &&& prior.staged_next matches Some(snb_p)
            &&& state.staged_next matches Some(sna_p)
            &&& StagedNext::from_parts(sna_p) == (StagedNext { consumer_start: None, ..StagedNext::from_parts(snb_p) })
            &&& StagedNext::from_parts(snb_p).generation == g_next
            &&& StagedNext::from_parts(snb_p).fixed@ == f_next
            &&& Life::from_parts(StagedNext::from_parts(snb_p).life).consumed == fr
            &&& Life::from_parts(StagedNext::from_parts(snb_p).life).vacated == state.consumer_auth@.gen_vacated
        },
    ensures
        live_inv(key, state),
{
    reveal(live_inv);
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior.generations, prior.staged_next));
    assert(words_valid(key, state));
    assert(phase_valid(key, state)) by {
        let active_g = state.ledger@.generation_at(state.tails@.tip());
        if state.generations.contains_key(g_next) {
            assert(g_next <= active_g) by {
                reveal(gen_entry_valid_fields);
                assert(gen_entry_valid(key, prior, g_next));
            };
            if state.phase_auth@.link_published.is_some() {
                let sg = state.phase_auth@.staged_gen.unwrap();
                assert(g_next <= active_g < sg);
            }
        } else {
            assert(g == active_g);
            assert(state.phase_auth@.link_published.is_some());
            assert(state.phase_auth@.staged_gen == Some(g_next));
        }
    };
    assert(consumer_valid(key, state)) by {
        reveal(gen_intervals_valid);
        let active_g = state.ledger@.generation_at(state.tails@.tip());
        if state.generations.contains_key(g_next) {
            assert(g_next <= active_g) by {
                reveal(gen_entry_valid_fields);
                assert(gen_entry_valid(key, prior, g_next));
            };
            if g_next < active_g {
                assert(gen_intervals_valid(prior.generations));
                assert(f_next.key.first <= GenEntry::from_parts(prior.generations[active_g]).fixed@.key.first);
                assert(GenEntry::from_parts(state.generations[g_next]).link_handoff.is_some());
                assert(GenEntry::from_parts(state.generations[g_next]).link_word.is_some());
            }
        }
        assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) && g_next < gx implies
            GenEntry::from_parts(state.generations[gx]).consumer_start.is_some() by {
            assert(g < gx && gx != g_next && gx != g);
            assert(state.generations[gx] == prior.generations[gx]);
        };
    };
    cross_link_retire_gen_entries(key, prior, state, g, g_next, fr, f_next, old_life, retired);
    cross_link_retire_intervals_and_pub(key, prior, state, g, g_next, fr, old_life, retired);
    assert(active_gen_valid(key, state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior.tail, prior.tails@, prior.ledger@, prior.generations));
        assert forall |s: nat| #[trigger] state.tails@.positions().contains_key(s)
            && state.tail.hist().value(s) & RESIZING == 0 implies {
            let gs = state.ledger@.generation_at(s);
            let eg = GenEntry::from_parts(state.generations[gs]);
            &&& state.ledger@.has_tail(s)
            &&& state.generations.contains_key(gs)
            &&& (gs == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
            &&& (gs == key.first_gen || eg.successor.is_none()
                || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                    && eg.fixed@.successor_empty <= f))
        } by {
            let gs = state.ledger@.generation_at(s);
            assert(GenEntry::from_parts(state.generations[gs]).fixed == GenEntry::from_parts(prior.generations[gs]).fixed);
            assert(GenEntry::from_parts(state.generations[gs]).successor == GenEntry::from_parts(prior.generations[gs]).successor);
        };
    };
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state));
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
}

#[verifier::spinoff_prover]
proof fn cross_link_enter_next_gen<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    tracked state: &mut LiveState<T, S>,
    g: nat,
    g_next: nat,
    fr: int,
    old_meta: GenFixed<T, S>,
    lh_successor: AtomicPointsTo<*mut Chunk<T, S>>,
    lh_succ_stamp: nat,
    pub_msg: ThreadView,
    tracked after_view: ViewSeen,
) -> (tracked out: (
    Ghost<GenFixed<T, S>>,
    Ghost<Map<usize, Vacated>>,
    Frac<LiveLease<T, S>>,
    vstd::resource::ghost_var::GhostVar<
        crate::queues::verus::growing_physical::life::Reader<super::live::LiveRecord<T, S>, LiveVacancy<T, S>>,
    >,
    EntryRight,
))
    requires
        live_inv(key, prior),
        !key.words.bounded(),
        prior.generations.contains_key(g),
        g == prior.consumer_auth@.gen_stamp,
        fr == prior.consumer_auth@.gen_consumed,
        g < g_next,
        after_view@.contains(pub_msg),
        old_meta == GenEntry::from_parts(prior.generations[g]).fixed@,
        GenEntry::from_parts(prior.generations[g]).link_handoff matches Some(lh_parts) && {
            let lh = FrozenLinkHandoff::from_parts(lh_parts);
            &&& lh.next_gen == g_next
            &&& lh.publication@.receipt().message_view == pub_msg
            &&& lh.successor == lh_successor
            &&& lh.succ_stamp == lh_succ_stamp
        },
        GenEntry::from_parts(prior.generations[g]).life matches Some(lp)
            && Life::from_parts(lp).frozen == Some(fr),
        old(state).generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| gx != g && #[trigger] prior.generations.contains_key(gx) ==>
            old(state).generations[gx] == prior.generations[gx],
        old(state).staged_next == prior.staged_next,
    ensures
        final(state).generations.dom() =~= old(state).generations.dom(),
        gen_fixed_map(final(state).generations) =~= gen_fixed_map(old(state).generations),
        all_gen_fixed_map(final(state).generations, final(state).staged_next)
            =~= all_gen_fixed_map(old(state).generations, old(state).staged_next),
        final(state).generations[g] == old(state).generations[g],
        forall |gx: nat| gx != g && gx != g_next && #[trigger] prior.generations.contains_key(gx) ==>
            final(state).generations[gx] == prior.generations[gx],
        *final(state) == (LiveState {
            generations: final(state).generations,
            staged_next: final(state).staged_next,
            ..*old(state)
        }),
        old_meta.key.first < fr,
        out.0@.key.first == fr,
        out.0@.key.slots() == key.slots,
        out.0@.owner.0 == Some(out.0@.owner.1@),
        out.0@.owner.1@.binds(out.0@.pointer),
        out.0@.owner.1@.chunk_value().slot_values().len() == key.slots,
        lh_successor.hist().get_value(lh_succ_stamp) == Some(out.0@.pointer),
        after_view@.contains(out.0@.key.initial),
        after_view@.contains(out.0@.owner.1@.initialized_at()),
        out.2.valid(out.0@.share_id, remaining(key.slots)),
        out.2.resource() == out.0@.owner,
        out.3.id() == out.0@.key.reader,
        out.3@ == (crate::queues::verus::growing_physical::life::Reader {
            consumed: fr, floor: out.0@.key.initial, hold: Hold::Free, taken: None, lent: None,
        }),
        mp_entry_right_valid(out.4, out.0@, key.words.head(), after_view@),
        forall |i: usize| i < key.slots && #[trigger] out.1@.contains_key(i) ==>
            after_view@.contains(out.1@[i].seen),
        all_gen_fixed_map(final(state).generations, final(state).staged_next).contains_key(g_next),
        all_gen_fixed_map(final(state).generations, final(state).staged_next)[g_next] == out.0@,
        if prior.generations.contains_key(g_next) {
            let eg_b = GenEntry::from_parts(prior.generations[g_next]);
            let eg_a = GenEntry::from_parts(final(state).generations[g_next]);
            &&& final(state).staged_next == prior.staged_next
            &&& eg_a.fixed == eg_b.fixed
            &&& eg_a.instance == eg_b.instance
            &&& eg_a.retired == eg_b.retired
            &&& eg_a.link_point == eg_b.link_point
            &&& eg_a.link_word == eg_b.link_word
            &&& eg_a.successor == eg_b.successor
            &&& eg_a.link_handoff == eg_b.link_handoff
            &&& eg_a.consumer_start.is_none()
            &&& eg_a.life == eg_b.life
            &&& eg_a.life matches Some(lp2) && {
                let lf = Life::from_parts(lp2);
                &&& lf.consumed == fr
                &&& lf.vacated == out.1@
                &&& lf.loaned_word.is_none()
            }
            &&& (g_next < prior.ledger@.generation_at(prior.tails@.tip()) ==>
                eg_a.link_handoff.is_some() && eg_a.link_word.is_some())
        } else {
            &&& prior.staged_next matches Some(snp_b)
            &&& final(state).staged_next matches Some(snp_a) && {
                let sn_b = StagedNext::from_parts(snp_b);
                let sn_a = StagedNext::from_parts(snp_a);
                let lf = Life::from_parts(sn_a.life);
                &&& sn_a.generation == g_next
                &&& sn_a.fixed == sn_b.fixed
                &&& sn_a.instance == sn_b.instance
                &&& sn_a.life == sn_b.life
                &&& sn_a.successor == sn_b.successor
                &&& sn_a.link_msg_view == sn_b.link_msg_view
                &&& sn_a.consumer_start.is_none()
                &&& lf.consumed == fr
                &&& lf.vacated == out.1@
                &&& lf.loaned_word.is_none()
                &&& g == prior.ledger@.generation_at(prior.tails@.tip())
                &&& g < g_next
            }
        },
{
    reveal(live_inv);
    if state.generations.contains_key(g_next) {
        let ghost eg_next_b = GenEntry::from_parts(prior.generations[g_next]);
        assert({
            let cs_va = eg_next_b.consumer_start.unwrap();
            let l_next = Life::from_parts(eg_next_b.life.unwrap());
            let fn_s = eg_next_b.fixed@;
            &&& eg_next_b.consumer_start.is_some()
            &&& eg_next_b.life.is_some()
            &&& old_meta.key.first < fr
            &&& fn_s.key.first == fr
            &&& lh_successor.hist().get_value(lh_succ_stamp) == Some(fn_s.pointer)
            &&& pub_msg.contains(fn_s.key.initial)
            &&& pub_msg.contains(fn_s.owner.1@.initialized_at())
            &&& pub_msg.contains(cs_va.thread_view())
            &&& cs_va.value().0.valid(fn_s.share_id, remaining(key.slots))
            &&& cs_va.value().0.resource() == fn_s.owner
            &&& cs_va.value().1.id() == fn_s.key.reader
            &&& cs_va.value().1@ == (crate::queues::verus::growing_physical::life::Reader {
                consumed: fr, floor: fn_s.key.initial, hold: Hold::Free, taken: None, lent: None,
            })
            &&& mp_entry_right_valid(cs_va.value().2, fn_s, key.words.head(), cs_va.thread_view())
            &&& fn_s.owner.0 == Some(fn_s.owner.1@)
            &&& fn_s.owner.1@.binds(fn_s.pointer)
            &&& fn_s.owner.1@.chunk_value().slot_values().len() == key.slots
            &&& fn_s.key.slots() == key.slots
            &&& eg_next_b.instance == fn_s.instance
            &&& l_next.instance == fn_s.instance
            &&& l_next.key == guarded_key(fn_s.key, fn_s.owner, fn_s.share_id)
            &&& l_next.valid_with_link(eg_next_b.link_point@)
            &&& l_next.loaned_word.is_none()
            &&& (g_next < prior.ledger@.generation_at(prior.tails@.tip()) ==>
                eg_next_b.link_handoff.is_some() && eg_next_b.link_word.is_some())
        }) by {
            reveal(gen_entry_valid_fields);
            reveal(gen_intervals_valid);
            assert(gen_entry_valid(key, prior, g));
            assert(gen_entry_valid(key, prior, g_next));
            assert(gen_intervals_valid(prior.generations));
        };
        let ghost f_next = eg_next_b.fixed@;
        ThreadView::contains_trans(after_view@, pub_msg, f_next.key.initial);
        ThreadView::contains_trans(after_view@, pub_msg, f_next.owner.1@.initialized_at());
        let tracked next_parts = state.generations.tracked_remove(g_next);
        let tracked mut next_entry = GenEntry::unpack(next_parts);
        let tracked cs_va = next_entry.consumer_start.tracked_take();
        ThreadView::contains_trans(after_view@, pub_msg, cs_va.thread_view());
        let tracked (sn_sh, sn_rd, sn_er) = cs_va.into_inner(after_view);
        mp_entry_right_monotonic(sn_er, f_next, key.words.head(), cs_va.thread_view(), after_view@);
        let ghost life_next = Life::from_parts(next_entry.life.unwrap());
        let ghost full_next = life_next.with_link_word(next_entry.link_point@);
        assert(full_next.valid());
        assert(full_next.rights_valid());
        Life::borrow_reader_parts(next_entry.life.tracked_borrow()).agree(&sn_rd);
        assert(life_next.consumed == fr && life_next.floor == f_next.key.initial);
        let ghost vacated_next = life_next.vacated;
        assert forall |i: usize| i < key.slots && #[trigger] vacated_next.contains_key(i) implies
            after_view@.contains(vacated_next[i].seen) by {
            full_next.slot_words(i);
            ThreadView::contains_trans(after_view@, f_next.key.initial, vacated_next[i].seen);
        };
        next_entry.consumer_start = None;
        state.generations.tracked_insert(g_next, next_entry.pack());
        assert(state.generations.dom() =~= old(state).generations.dom());
        assert(gen_fixed_map(state.generations) =~= gen_fixed_map(old(state).generations));
        assert(all_gen_fixed_map(state.generations, state.staged_next)
            =~= all_gen_fixed_map(old(state).generations, old(state).staged_next));
        (Ghost(f_next), Ghost(vacated_next), sn_sh, sn_rd, sn_er)
    } else {
        assert(prior.staged_next.is_some()) by {
            reveal(gen_entry_valid_fields);
            assert(gen_entry_valid(key, prior, g));
        };
        let ghost sn_b = StagedNext::from_parts(prior.staged_next.unwrap());
        assert(sn_b.generation == g_next && sn_b.link_msg_view == pub_msg
            && lh_successor.hist().get_value(lh_succ_stamp) == Some(sn_b.fixed@.pointer)) by {
            reveal(gen_entry_valid_fields);
            assert(gen_entry_valid(key, prior, g));
        };
        let ghost active_g = prior.ledger@.generation_at(prior.tails@.tip());
        assert(active_g < g_next) by {
            assert(phase_valid(key, prior));
            assert(prior.phase_auth@.staged_gen == Some(g_next));
        };
        assert(g == active_g) by {
            reveal(gen_entry_valid_fields);
            assert(gen_entry_valid(key, prior, g));
            if g < active_g {
                reveal(gen_intervals_valid);
                assert(gen_intervals_valid(prior.generations));
                assert(g_next <= active_g);
                assert(false);
            }
        };
        assert(old_meta.key.first < fr) by {
            assert(phase_valid(key, prior));
            assert(prior.phase_auth@.frozen_at == Some(2 * fr));
            assert(2 * old_meta.key.first < 2 * fr);
        };
        let ghost f_next = sn_b.fixed@;
        ThreadView::contains_trans(after_view@, pub_msg, f_next.key.initial);
        ThreadView::contains_trans(after_view@, pub_msg, f_next.owner.1@.initialized_at());
        let tracked mut sn = StagedNext::unpack(state.staged_next.tracked_take());
        let tracked cs_va = sn.consumer_start.tracked_take();
        ThreadView::contains_trans(after_view@, pub_msg, cs_va.thread_view());
        let tracked (sn_sh, sn_rd, sn_er) = cs_va.into_inner(after_view);
        mp_entry_right_monotonic(sn_er, f_next, key.words.head(), cs_va.thread_view(), after_view@);
        let ghost life_sn = Life::from_parts(sn.life);
        assert(life_sn.valid());
        assert(life_sn.consumed == fr && life_sn.floor == f_next.key.initial);
        let ghost vacated_next = life_sn.vacated;
        assert forall |i: usize| i < key.slots && #[trigger] vacated_next.contains_key(i) implies
            after_view@.contains(vacated_next[i].seen) by {
            life_sn.slot_words(i);
            ThreadView::contains_trans(after_view@, f_next.key.initial, vacated_next[i].seen);
        };
        sn.consumer_start = None;
        state.staged_next = Some(sn.pack());
        assert(all_gen_fixed_map(state.generations, state.staged_next)
            =~= all_gen_fixed_map(old(state).generations, old(state).staged_next));
        (Ghost(f_next), Ghost(vacated_next), sn_sh, sn_rd, sn_er)
    }
}

/// Zero-tail-load LINK crossing and predecessor retirement: advances `cursor` from `g` to `g_next`
/// (whether `g_next` is already in `state.generations` or still in `state.staged_next`), retires
/// `g`'s frozen `Life`, updates `consumer_auth@` with `gen_cover_stamp = lh.freeze_stamp - 1`, and
/// returns `MpCrossLinkRetirement<T, S>` for `sc_advance_chunk_mp` to recycle the predecessor chunk.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn commit_cross_link_and_retire<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked cursor: &mut ConsumerCursor<T, S>,
    old_share: Frac<LiveLease<T, S>>,
    g: nat,
    before_acq: ThreadView,
    tracked after_view: ViewSeen,
    val: S::MarkerWord,
    load: LoadData,
) -> (tracked ret: MpCrossLinkRetirement<T, S>)
    requires
        live_inv(key, *old(state)),
        key.observer.is_none() || key.cursor_only,
        !key.words.bounded(),
        key.consumer_cursor_borrowed(*old(cursor), old_share, before_acq),
        g == old(cursor).head_tok@.gen_stamp,
        old(state).generations.contains_key(g),
        after_view@.contains(before_acq),
        ({
            let eg = GenEntry::from_parts(old(state).generations[g]);
            &&& eg.life matches Some(lp)
                && Life::from_parts(lp).frozen == Some(old(cursor).head_tok@.gen_consumed)
                && Life::from_parts(lp).loaned_word.is_none()
            &&& eg.link_handoff.is_some()
            &&& eg.link_word matches Some(lw) && {
                &&& load.order == Ordering::Acquire
                &&& load_acquire(lw, before_acq, after_view@, val, load.timestamp, load.message_view)
                &&& val != S::link_vacancy()
            }
        }),
    ensures
        live_inv(key, *final(state)),
        super::fifo::removals(final(state).pub_table@, final(state).consumer_auth@.gen_consumed)
            == super::fifo::removals(old(state).pub_table@, old(state).consumer_auth@.gen_consumed),
        S::is_link(val),
        final(cursor).head_tok.id() == key.consumer_id,
        final(cursor).head_tok@.head_tip == old(cursor).head_tok@.head_tip,
        final(cursor).head_tok@.head_pos == old(cursor).head_tok@.head_pos,
        final(cursor).head_tok@.head_view == old(cursor).head_tok@.head_view,
        final(cursor).head_tok@.gen_consumed == old(cursor).head_tok@.gen_consumed,
        !final(cursor).head_tok@.word_loaned,
        final(cursor).head_tok@.word_loan_hist.is_none(),
        g < final(cursor).head_tok@.gen_stamp,
        final(cursor).head_chunk == old(cursor).head_chunk,
        final(cursor).give == old(cursor).give,
        final(cursor).expected == old(cursor).expected,
        final(cursor).entry matches Some(er)
            && mp_entry_right_valid(er, final(cursor).gen_receipt.1@.1, key.words.head(), after_view@),
        observations::gen_issued(final(cursor).gen_receipt, key.gen_log),
        final(cursor).gen_receipt.1@.0 == final(cursor).head_tok@.gen_stamp,
        final(cursor).gen_receipt.1@.1.owner.0 == Some(final(cursor).gen_receipt.1@.1.owner.1@),
        final(cursor).gen_receipt.1@.1.owner.1@.binds(final(cursor).gen_receipt.1@.1.pointer),
        final(cursor).gen_receipt.1@.1.owner.1@.chunk_value().slot_values().len() == key.slots,
        final(cursor).gen_receipt.1@.1.key.slots() == key.slots,
        final(cursor).gen_receipt.1@.1.key.first == old(cursor).head_tok@.gen_consumed,
        final(cursor).share matches Some(sh)
            && sh.valid(final(cursor).gen_receipt.1@.1.share_id, remaining(key.slots))
            && sh.resource() == final(cursor).gen_receipt.1@.1.owner,
        final(cursor).reader.id() == final(cursor).gen_receipt.1@.1.key.reader,
        final(cursor).reader@.consumed == final(cursor).head_tok@.gen_consumed,
        final(cursor).reader@.hold == Hold::Free,
        after_view@.contains(final(cursor).reader@.floor),
        after_view@.contains(final(cursor).head_tok@.gen_cover_view),
        after_view@.contains(final(cursor).gen_receipt.1@.1.owner.1@.initialized_at()),
        forall |i: usize| i < key.slots
            && #[trigger] final(cursor).head_tok@.gen_vacated.contains_key(i)
            ==> after_view@.contains(final(cursor).head_tok@.gen_vacated[i].seen),
        ret.valid_for(key, old(cursor).gen_receipt.1@.1, final(cursor).gen_receipt.1@.1, after_view@),
{
    reveal(live_inv);
    let ghost prior = *state;
    state.consumer_auth.agree(&cursor.head_tok);
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, &cursor.gen_receipt,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    let ghost prior_c = state.consumer_auth@;
    let ghost fr = prior_c.gen_consumed;
    let ghost eg_before = GenEntry::from_parts(prior.generations[g]);
    let ghost old_meta = eg_before.fixed@;
    let ghost lh_spec = FrozenLinkHandoff::from_parts(eg_before.link_handoff.unwrap());
    let ghost g_next = lh_spec.next_gen;
    let ghost pub_msg = lh_spec.publication@.receipt().message_view;
    let ghost lw_spec = eg_before.link_word.unwrap();
    let ghost link_slot = old_meta.key.index(fr);
    let ghost freeze_stamp = lh_spec.freeze_stamp;
    let ghost cover_ts = (freeze_stamp - 1) as nat;
    state.tails@.positions_cover(state.tail);

    assert({
        let l_old = Life::from_parts(eg_before.life.unwrap());
        let lp_pt = eg_before.link_point@.unwrap();
        let full_old = l_old.with_link_word(eg_before.link_point@);
        &&& old_meta == cursor.gen_receipt.1@.1
        &&& eg_before.instance == old_meta.instance
        &&& eg_before.link_point@.is_some()
        &&& eg_before.successor.is_none()
        &&& eg_before.consumer_start.is_none()
        &&& l_old.instance == old_meta.instance
        &&& l_old.key == guarded_key(old_meta.key, old_meta.owner, old_meta.share_id)
        &&& l_old.valid_with_link(eg_before.link_point@)
        &&& l_old.frozen == Some(fr)
        &&& l_old.end == fr + 1
        &&& g < g_next
        &&& link_slot < key.slots
        &&& old_meta.key.slots() == key.slots
        &&& old_meta.owner.0 == Some(old_meta.owner.1@)
        &&& old_meta.owner.1@.binds(old_meta.pointer)
        &&& old_meta.owner.1@.chunk_value().slot_values().len() == key.slots
        &&& S::accepts(old_meta.key, old_meta.owner.1@.chunk_value().slot_values())
        &&& old_meta.owner.1@.chunk_value().terminal_empty()
        &&& old_meta.owner.1@.chunk_value().recycle_view().is_none()
        &&& (forall |i: int| 0 <= i < key.slots ==>
            #[trigger] old_meta.key.cells[i] == S::physical_cell(old_meta.owner.1@.chunk_value().slot_values()[i]))
        &&& old_meta.key.empty == S::link_vacancy()
        &&& S::is_link(old_meta.key.link)
        &&& lw_spec.loc() == old_meta.key.cells[link_slot as int]
        &&& lh_spec.publication@.recorded_by(lw_spec)
        &&& S::is_link(lh_spec.publication@.marker())
        &&& lw_spec.hist().is_max_timestamp(lh_spec.publication@.receipt().timestamp)
        &&& lw_spec.writer_view(lh_spec.publication@.receipt().timestamp) == pub_msg
        &&& (lw_spec.get_timestamp(pub_msg) matches Some(lf) && lh_spec.publication@.receipt().timestamp <= lf)
        &&& euhedral_weak_memory::atomic_weak::store_insert_history(
            lp_pt, lw_spec, lh_spec.publication@.marker(), lh_spec.publication@.receipt().timestamp, pub_msg,
        )
        &&& loan::valid(lh_spec.link_share)
        &&& loan::value(lh_spec.link_share).valid(old_meta.share_id, remaining((link_slot + 1) as nat))
        &&& loan::value(lh_spec.link_share).resource() == old_meta.owner
        &&& pub_msg.contains(lh_spec.link_share.0.thread_view())
        &&& S::link_cell_vacant(old_meta.owner.1@.chunk_value().slot_values(), link_slot, lh_spec.cell.value())
        &&& pub_msg.contains(lh_spec.cell.thread_view())
        &&& lh_spec.successor.loc() == old_meta.owner.1@.chunk_value().successor_location()
        &&& lh_spec.successor.hist().is_max_timestamp(lh_spec.succ_stamp)
        &&& (lh_spec.successor.get_timestamp(lh_spec.succ_stored_at) matches Some(sf) && lh_spec.succ_stamp <= sf)
        &&& pub_msg.contains(lh_spec.succ_stored_at)
        &&& 1 <= freeze_stamp && prior.tails@.positions().contains_key(cover_ts)
        &&& prior.tails@.positions()[cover_ts] == 2 * fr
        &&& prior.tail.hist().value(cover_ts) & RESIZING == 0
        &&& pub_msg.contains(prior.tail.hist().thread_view(cover_ts))
        &&& full_old.valid()
        &&& seen_at(lp_pt, l_old.floor, l_old.empties[link_slot])
        &&& lp_pt.covers_writes(l_old.empties[link_slot], l_old.floor)
        &&& crate::queues::verus::front_history::front_history(
            lp_pt, l_old.empties[link_slot], S::link_vacancy(), None,
        )
    }) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior, g));
        let l_old = Life::from_parts(eg_before.life.unwrap());
        let full_old = l_old.with_link_word(eg_before.link_point@);
        full_old.key.index_is_mod(fr);
        full_old.slot_words(link_slot);
    };

    // Prove load_acquire saw the LINK release store (not EMPTY).
    lh_spec.publication@.expose_record(lw_spec);
    let ghost empty_link_ts = Life::from_parts(eg_before.life.unwrap()).empties[link_slot];
    let tracked old_parts = state.generations.tracked_remove(g);
    let tracked mut old_entry_gen = GenEntry::unpack(old_parts);
    let tracked lh_parts = old_entry_gen.link_handoff.tracked_take();
    let tracked link_word = old_entry_gen.link_word.tracked_take();
    let tracked old_life = Life::unpack(old_entry_gen.life.tracked_take(), old_entry_gen.instance.clone());
    let ghost old_life_snap = old_life;
    let ghost old_floor = old_life.floor;
    old_life.reader.agree(&cursor.reader);
    assert(load.timestamp == lh_spec.publication@.receipt().timestamp) by {
        let lp_pt = eg_before.link_point@.unwrap();
        lp_pt.get_timestamp_monotonic(before_acq, old_floor);
        lp_pt.get_timestamp_loc(lw_spec, before_acq);
        assert(lw_spec.get_timestamp(before_acq) matches Some(bf) && empty_link_ts <= bf);
        assert(empty_link_ts <= load.timestamp);
        if load.timestamp != lh_spec.publication@.receipt().timestamp {
            assert(lp_pt.hist().contains_timestamp(load.timestamp));
            assert(load.timestamp <= empty_link_ts);
            assert(load.timestamp == empty_link_ts);
            assert(lp_pt.hist().get(load.timestamp) == lw_spec.hist().get(load.timestamp));
            assert(lp_pt.hist().get_value(empty_link_ts) == Some(S::link_vacancy()));
            assert(val == S::link_vacancy());
            assert(false);
        }
    };
    assert(val == lh_spec.publication@.marker());
    assert(load.message_view == pub_msg);
    assert(after_view@.contains(pub_msg));
    assert(S::is_link(val));

    // Retire `g`'s frozen `Life` and unpack `FrozenLinkHandoff`.
    let tracked (old_vac, old_pts, old_empties, retired) = old_life.retire_frozen_link(
        &cursor.reader, old_entry_gen.link_point@.unwrap(),
    );
    let ghost retired_snap = retired;
    old_entry_gen.life = None;
    old_entry_gen.retired = Some(retired.pack());
    old_entry_gen.link_handoff = None;
    old_entry_gen.link_word = None;
    state.generations.tracked_insert(g, old_entry_gen.pack());

    let tracked lh = FrozenLinkHandoff::unpack(lh_parts);
    ThreadView::contains_trans(after_view@, pub_msg, lh.link_share.0.thread_view());
    ThreadView::contains_trans(after_view@, pub_msg, lh.cell.thread_view());
    ThreadView::contains_trans(after_view@, pub_msg, lh.succ_stored_at);
    ThreadView::contains_trans(after_view@, pub_msg, prior.tail.hist().thread_view(cover_ts));
    ThreadView::contains_trans(after_view@, before_acq, old_floor);
    ThreadView::contains_trans(after_view@, before_acq, key.base);
    ThreadView::contains_trans(after_view@, before_acq, prior_c.head_view);
    ThreadView::contains_trans(after_view@, before_acq, cursor.give.unwrap()@.view);
    lh.successor.get_timestamp_monotonic(after_view@, lh.succ_stored_at);
    link_word.get_timestamp_monotonic(after_view@, pub_msg);
    eg_before.link_point@.unwrap().covers_publication(
        link_word, empty_link_ts, old_floor, val, load.timestamp, pub_msg, after_view@,
    );
    let tracked old_entry_right = cursor.entry.tracked_take();
    mp_entry_right_monotonic(old_entry_right, old_meta, key.words.head(), before_acq, after_view@);
    assert(forall |i: usize| i < key.slots && i != link_slot ==>
        #[trigger] old_pts[i].loc() == old_meta.owner.1@.chunk_value().slot_values()[i as int].link_location()) by {
        assert forall |i: usize| i < key.slots && i != link_slot implies
            #[trigger] old_pts[i].loc() == old_meta.owner.1@.chunk_value().slot_values()[i as int].link_location() by {
            S::physical_is_link_word(
                old_meta.owner.1@.chunk_value().slot_values()[i as int],
            );
        };
    };
    S::physical_is_link_word(
        old_meta.owner.1@.chunk_value().slot_values()[link_slot as int],
    );

    // Move consumer onto `g_next`, whether `g_next` is already in `state.generations` or still in `state.staged_next`.
    let tracked (Ghost(f_next), Ghost(vacated_next), share_next, reader_next, entry_next) =
        cross_link_enter_next_gen(
            key, prior, state, g, g_next, fr, old_meta,
            lh.successor, lh.succ_stamp, pub_msg, after_view,
        );

    assert(state.generations.dom() =~= prior.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior.generations, prior.staged_next));
    let tracked gen_receipt_next = observations::register_gen(
        &mut state.gen_log, &state.gen_log_inst,
        all_gen_fixed_map(state.generations, state.staged_next), g_next, f_next,
    );
    state.tails@.positions_cover(state.tail);
    view_covers_tail_from_message(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
        after_view@, cover_ts,
    );
    state.consumer_auth.update(&mut cursor.head_tok, ConsumerHeadState {
        gen_stamp: g_next,
        gen_consumed: fr,
        gen_vacated: vacated_next,
        gen_cover_stamp: cover_ts,
        gen_cover_view: after_view@,
        word_loaned: false,
        word_loan_hist: None,
        ..prior_c
    });
    cursor.share = Some(share_next);
    cursor.reader = reader_next;
    cursor.entry = Some(entry_next);
    cursor.gen_receipt = gen_receipt_next;

    cross_link_retire_finish_inv(key, prior, *state, g, g_next, fr, f_next, old_life_snap, retired_snap);
    assert(old_meta.key.first < fr) by {
        reveal(live_inv);
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, *state, g));
    };

    MpCrossLinkRetirement {
        old_gen: g,
        old_meta,
        link_pos: fr,
        link_slot,
        old_entry: old_entry_right,
        old_vac,
        old_pts,
        old_empties: old_empties@,
        old_floor,
        link_share: lh.link_share,
        cell: lh.cell,
        link_word,
        successor: lh.successor,
        succ_stamp: lh.succ_stamp,
        publication: lh.publication@,
        load,
    }
}

} // verus!
