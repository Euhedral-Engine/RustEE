// verus: proven
//! Zero-branch unified consumer head and queue-size word operations across SPSC, live MP, and
//! stationary bounded MP protocols.

use super::QueueWord;
use crate::queues::chunk::SlotStorage;
use std::sync::atomic::Ordering;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::live::{
    ConsumerHeadState, ConsumerHeadTok, HeadRead, LiveOptInv, LiveState, idle_head, idle_tail,
    live_mp_inv_iff, open_live_words, register_head_bound, register_head_read,
};
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::live_transitions::commit_head_release;
#[cfg(verus_keep_ghost)]
use super::super::verus::multi_producer::observations::{self, StartBound};
#[cfg(verus_keep_ghost)]
use super::super::verus::{
    BoundaryHead, ConsumerPosition, HeadCursor, HeadFloor, HeadRight, HeadSample, IdleSize,
    SizeWord, TicketEvidence, TicketObservation, consumer_fields, head_fields, latest_position,
    reads_position, ticket_fields,
};
#[cfg(verus_keep_ghost)]
use super::spsc_words::consumer::{
    borrow_spsc_consumer_head, borrow_spsc_size_head, borrow_spsc_size_tail, commit_spsc_head_word,
    take_spsc_head_word,
};
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::ReaderProgress;
#[cfg(verus_keep_ghost)]
use crate::queues::queue_utils::RESIZING;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_mp::{BoundedMpAccess, BoundedMpOptInv, BoundedMpState};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_physical::PhysicalReader;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::bounded_reuse_view::covers_head_message;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::{
    ConsumerMode, GrowingReaderMeta, GrowingReaderToken, SpscInterval, SpscKey, SpscOptInv,
    SpscParts,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{represents, sees_latest};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, group_view_history, load_acquire, load_relaxed,
    store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
#[cfg(verus_keep_ghost)]
use vstd::invariant::InvariantPredicate;

verus! {
broadcast use {
    group_view_history,
    group_thread_view_axioms,
    head_fields,
    ticket_fields,
    consumer_fields,
    live_mp_inv_iff,
};

/// The consumer already sees the last head publication. Its relaxed load
/// therefore selects that position, even when the signed word has wrapped.
#[cfg(verus_keep_ghost)]
proof fn decode_published_head(
    right: HeadRight, before: ThreadView, after: ThreadView, value: i64, read: LoadData,
)
    requires
        right.valid(),
        sees_latest(right.word(), before, right.tip()),
        load_relaxed(right.word(), before, after, value, read.timestamp, read.message_view),
    ensures
        read.timestamp == right.tip(),
        right.word().hist().contains_timestamp(read.timestamp),
        right.word().hist().value(read.timestamp) == value,
        right.positions().contains_key(read.timestamp),
        right.positions()[read.timestamp] % 2 == 0,
        represents(value, right.positions()[read.timestamp]),
        value & RESIZING == 0,
{
    assert(right.word().hist().contains_timestamp(read.timestamp));
    assert(read.timestamp == right.tip());
    assert(right.positions().contains_key(read.timestamp));
    assert(RESIZING == 1) by (compute);
    assert(crate::queues::verus::sp_credit::TICKET_PERIOD % 2 == 0) by (compute);
    assert((value as int) % 2 == 0);
    assert(value & 1i64 == 0) by (bit_vector)
        requires value % 2 == 0;
}

#[cfg(verus_keep_ghost)]
proof fn borrow_unified_load_head_pt<'a, T, S: SlotStorage<T>>(
    mode: ConsumerMode,
    tracked spsc: &'a SpscParts<S::Record, S::Vacancy, S::MarkerWord>,
    spsc_key: Option<SpscKey<S::Record, S::Vacancy, S::MarkerWord>>,
    tracked mp_state: &'a Option<LiveState<T, S>>,
    mp_key: Option<super::super::verus::multi_producer::live::LiveKey<T, S>>,
    tracked bmp_state: &'a Option<BoundedMpState<T, S>>,
    tracked bmp_access: Option<&BoundedMpAccess<T, S>>,
    tracked reader: Option<&PhysicalReader>,
    tracked mp_tok: Option<&ConsumerHeadTok>,
    word_loc: CellId,
    before: ThreadView,
) -> (tracked out: (&'a AtomicPointsTo<i64>, Ghost<Option<HeadRight>>))
    requires
        match mode {
            ConsumerMode::Spsc => {
                &&& spsc_key matches Some(skey)
                &&& SpscInterval::inv(skey, *spsc)
                &&& word_loc == skey.head()
                &&& reader matches Some(r) && r.id() == skey.reader() && !r@.parked && before.contains(r@.seen)
            }
            ConsumerMode::LiveMp => {
                &&& mp_key matches Some(key)
                &&& mp_state matches Some(st)
                &&& super::super::verus::multi_producer::live::live_inv(key, *st)
                &&& word_loc == key.words.head()
                &&& mp_tok matches Some(tok) && tok.id() == key.consumer_id && before.contains(tok@.head_view)
            }
            ConsumerMode::BoundedMp => {
                &&& bmp_access matches Some(acc)
                &&& bmp_state matches Some(st)
                &&& crate::queues::verus::bounded_mp::BoundedMpPred::inv(acc.key(), *st)
                &&& word_loc == acc.key().head_loc
                &&& reader matches Some(r) && r.id() == acc.consumer_id() && !r@.parked
                    && r@.at_published_head() && before.contains(r@.seen)
            }
        },
    ensures
        out.0.loc() == word_loc,
        match mode {
            ConsumerMode::Spsc => {
                let skey = spsc_key.unwrap();
                let r = reader.unwrap();
                &&& out.1@ matches Some(right)
                &&& right.valid()
                &&& right.word() == *out.0
                &&& right.positions()[right.tip()] == 2 * r@.published
                &&& sees_latest(*out.0, before, right.tip())
            }
            ConsumerMode::LiveMp => {
                let tok = mp_tok.unwrap();
                &&& out.1@ matches Some(right)
                &&& right == HeadRight::from_parts(mp_state.unwrap().head)
                &&& right.valid()
                &&& right.word() == *out.0
                &&& right.positions()[right.tip()] == tok@.head_pos
                &&& sees_latest(*out.0, before, right.tip())
            }
            ConsumerMode::BoundedMp => {
                &&& *out.0 == bmp_state.unwrap().1.0.0.1.1.0
            }
        },
{
    match mode {
        ConsumerMode::Spsc => {
            let tracked (pt, Ghost(right)) = borrow_spsc_consumer_head(
                spsc, spsc_key.unwrap(), reader.tracked_unwrap(), before,
            );
            (pt, Ghost(Some(right)))
        }
        ConsumerMode::LiveMp => {
            let tracked st = mp_state.tracked_borrow();
            let ghost key = mp_key.unwrap();
            open_live_words(key, *st);
            st.consumer_auth.agree(mp_tok.tracked_unwrap());
            HeadRight::original_word(st.head);
            let ghost right = HeadRight::from_parts(st.head);
            right.word().get_timestamp_monotonic(before, mp_tok.unwrap()@.head_view);
            (&st.head.0, Ghost(Some(right)))
        }
        ConsumerMode::BoundedMp => {
            let tracked acc = bmp_access.tracked_unwrap();
            let tracked st = bmp_state.tracked_borrow();
            let tracked pt = acc.borrow_head_pt(st);
            (pt, Ghost(None))
        }
    }
}

#[cfg(verus_keep_ghost)]
proof fn borrow_unified_size_pt<'a, T, S: SlotStorage<T>, const IS_HEAD: bool>(
    mode: ConsumerMode,
    tracked spsc: &'a SpscParts<S::Record, S::Vacancy, S::MarkerWord>,
    spsc_key: Option<SpscKey<S::Record, S::Vacancy, S::MarkerWord>>,
    tracked mp_state: &'a Option<LiveState<T, S>>,
    mp_key: Option<super::super::verus::multi_producer::live::LiveKey<T, S>>,
    tracked bmp_state: &'a Option<BoundedMpState<T, S>>,
    tracked bmp_access: Option<&BoundedMpAccess<T, S>>,
    word_loc: CellId,
    tracked idle: Option<&IdleSize>,
    before: ThreadView,
) -> (tracked pt: &'a AtomicPointsTo<i64>)
    requires
        idle matches Some(bound) ==> before.contains(bound.ready),
        match mode {
            ConsumerMode::Spsc => {
                &&& spsc_key matches Some(skey)
                &&& SpscInterval::inv(skey, *spsc)
                &&& (idle matches Some(bound) ==> bound.spsc(skey.reader(), skey.writer()))
                &&& word_loc == (if IS_HEAD { skey.head() } else { skey.tail() })
            }
            ConsumerMode::LiveMp => {
                &&& mp_key matches Some(key)
                &&& mp_state matches Some(st)
                &&& super::super::verus::multi_producer::live::live_inv(key, *st)
                &&& (idle matches Some(bound) ==> bound.live(key))
                &&& word_loc == (if IS_HEAD { key.words.head() } else { key.words.tail() })
            }
            ConsumerMode::BoundedMp => {
                &&& idle.is_none()
                &&& bmp_access matches Some(acc)
                &&& bmp_state matches Some(st)
                &&& crate::queues::verus::bounded_mp::BoundedMpPred::inv(acc.key(), *st)
                &&& word_loc == (if IS_HEAD { acc.key().head_loc } else { acc.key().tail_loc })
            }
        },
    ensures
        pt.loc() == word_loc,
        mode is LiveMp && IS_HEAD ==> *pt == mp_state.unwrap().head.0,
        mode is Spsc && IS_HEAD && (idle matches Some(bound) && bound.checkout.is_some()) ==>
            *pt == super::spsc_words::consumer::size_head(*spsc, spsc_key.unwrap()),
        mode is LiveMp && IS_HEAD && mp_key.unwrap().words.bounded() ==> (
            idle matches Some(bound) ==> !bound.parked() ==>
                2 * (bound.end - bound.first) <= mp_key.unwrap().words.window()
        ),
        idle matches Some(bound) ==> (!IS_HEAD || !bound.parked() && !(mode is Spsc && bound.checkout.is_some())) ==> reads_position(*pt, before, 2 * (if IS_HEAD { bound.first } else { bound.end })),
{
    match mode {
        ConsumerMode::Spsc => {
            let ghost key = spsc_key.unwrap();
            if IS_HEAD {
                if let Some(bound) = idle {
                    if bound.checkout.is_some() {
                        return borrow_spsc_size_head(spsc, key).0;
                    }
                    let tracked reader = bound.reader.tracked_unwrap();
                    ThreadView::contains_trans(before, bound.ready, reader@.seen);
                    let tracked (pt, Ghost(right)) = borrow_spsc_consumer_head(spsc, key, reader, before);
                    assert(right.positions().contains_key(right.tip()));
                    latest_position(*pt, before, right.tip(), 2 * bound.first);
                    pt
                } else {
                    borrow_spsc_size_head(spsc, key).0
                }
            } else {
                let tracked writer = match idle {
                    Some(bound) => bound.writer,
                    None => None,
                };
                let tracked (pt, Ghost(tickets)) = borrow_spsc_size_tail(spsc, key, writer);
                if let Some(bound) = idle {
                    let state = bound.writer.unwrap();
                    let seen = state.writer()@.seen;
                    ThreadView::contains_trans(before, bound.ready, seen);
                    tickets.visible_later(seen, before);
                    latest_position(*pt, before, tickets.positions().tail_stamp, 2 * bound.end);
                }
                pt
            }
        }
        ConsumerMode::LiveMp => {
            let tracked st = mp_state.tracked_borrow();
            open_live_words(mp_key.unwrap(), *st);
            if IS_HEAD {
                if let Some(bound) = idle {
                    if !bound.parked() {
                        idle_head(mp_key.unwrap(), st, bound, before);
                    }
                }
                HeadRight::original_word(st.head);
                &st.head.0
            } else {
                if let Some(bound) = idle { idle_tail(mp_key.unwrap(), st, bound, before); }
                &st.tail
            }
        }
        ConsumerMode::BoundedMp => {
            let tracked acc = bmp_access.tracked_unwrap();
            let tracked st = bmp_state.tracked_borrow();
            if IS_HEAD {
                acc.borrow_head_pt(st)
            } else {
                acc.borrow_tail_pt(st)
            }
        }
    }
}
} // verus!

#[verus_verify]
impl QueueWord {
    /// Reads the sole consumer's advertised head with one `Relaxed` load across all three protocols.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "protocol invariants and head cursor vanish from native code"
    )]
    #[verus_spec(value =>
        with Ghost(mode): Ghost<ConsumerMode>,
            Tracked(spsc_inv): Tracked<&SpscOptInv<S::Record, S::Vacancy, S::MarkerWord>>,
            Tracked(mp_inv): Tracked<&LiveOptInv<T, S>>,
            Tracked(bmp_inv): Tracked<&BoundedMpOptInv<T, S>>,
            Tracked(bmp_access): Tracked<Option<&BoundedMpAccess<T, S>>>,
            Tracked(reader): Tracked<Option<&PhysicalReader>>,
            Tracked(mp_tok): Tracked<Option<&ConsumerHeadTok>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(limit): Ghost<u64>
            -> sample: (Tracked<HeadCursor>, Ghost<Option<HeadSample>>, Tracked<Option<StartBound>>)
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            spsc_inv.namespace() != bmp_inv.namespace(),
            mp_inv.namespace() != bmp_inv.namespace(),
            match mode {
                ConsumerMode::Spsc => {
                    &&& spsc_inv.constant() matches Some(skey)
                    &&& mp_inv.constant().is_none()
                    &&& bmp_inv.constant().is_none()
                    &&& self.loc() == skey.head()
                    &&& reader matches Some(r) && r.id() == skey.reader()
                        && !r@.parked && old(view)@.contains(r@.seen)
                }
                ConsumerMode::LiveMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant() matches Some(key)
                    &&& bmp_inv.constant().is_none()
                    &&& self.loc() == key.words.head()
                    &&& mp_tok matches Some(tok) && tok.id() == key.consumer_id
                        && old(view)@.contains(tok@.head_view)
                }
                ConsumerMode::BoundedMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant().is_none()
                    &&& bmp_access matches Some(acc)
                    &&& bmp_inv.constant() == Some(acc.key())
                    &&& self.loc() == acc.key().head_loc
                    &&& reader matches Some(r) && r.id() == acc.consumer_id()
                        && !r@.parked && r@.at_published_head() && old(view)@.contains(r@.seen)
                }
            },
        ensures
            final(view)@.contains(old(view)@),
            sample.0@.at(value),
            sample.0@.position().word == self.loc(),
            sample.0@.position().limit == limit,
            sample.0@.position().completed == 0,
            !sample.0@.position().pending,
            match mode {
                ConsumerMode::Spsc => {
                    let r = reader.unwrap();
                    &&& sample.0@.position().first == 2 * r@.published
                    &&& sample.1@ matches Some(hs)
                        && hs.word == value
                        && hs.at(self.loc(), r@.published, old(view)@, final(view)@)
                        && sample.0@.position().published_stamp == hs.read.timestamp
                    &&& sample.2@.is_none()
                }
                ConsumerMode::LiveMp => {
                    let key = mp_inv.constant().unwrap();
                    let tok = mp_tok.unwrap();
                    &&& sample.0@.position().first == tok@.head_pos
                    &&& represents(value, tok@.head_pos)
                    &&& sample.2@ matches Some(hb) && {
                        &&& observations::start_bound_issued(hb, key.head_bounds)
                        &&& hb.1@.0 == old(view)@
                        &&& hb.1@.2 == tok@.head_pos
                    }
                }
                ConsumerMode::BoundedMp => {
                    let r = reader.unwrap();
                    let acc = bmp_access.unwrap();
                    &&& sample.0@.position().first == 2 * r@.published
                    &&& represents(value, 2 * r@.published)
                    &&& 0 <= r@.published
                    &&& r@.seen.contains(acc.base_view())
                    &&& r@.seen.contains(acc.allocation_view())
                    &&& sample.2@.is_none()
                }
            },
        opens_invariants [spsc_inv.namespace(), mp_inv.namespace(), bmp_inv.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn sc_load_head_unified<T, S: SlotStorage<T>>(&self) -> i64 {
        proof_decl! {
            let tracked cursor;
            let ghost mut receipt: Option<HeadSample> = None;
            let tracked mut head_bound: Option<StartBound> = None;
        }
        let value;
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_parts => {
                    open_atomic_invariant!(bmp_inv.inner() => bmp_opt => {
                        let ghost before = view@;
                        let tracked mut mp_state_opt: Option<LiveState<T, S>> = None;
                        let tracked mut bmp_state_opt: Option<BoundedMpState<T, S>> = None;
                        proof {
                            if mode is LiveMp {
                                let tracked p = mp_parts;
                                mp_parts = None;
                                mp_state_opt = Some(LiveState::unpack(p));
                            } else if mode is BoundedMp {
                                let tracked b = bmp_opt;
                                bmp_opt = None;
                                bmp_state_opt = Some(b.tracked_unwrap());
                            }
                        }
                        let tracked (head_pt, Ghost(right_opt)) = borrow_unified_load_head_pt::<T, S>(
                            mode, &spsc, spsc_inv.constant(),
                            &mp_state_opt, mp_inv.constant(),
                            &bmp_state_opt, bmp_access,
                            reader, mp_tok, self.loc(), before,
                        );
                        let (raw, Ghost(read)) =
                            (self.0).load(Ordering::Relaxed, Tracked(view), Tracked(head_pt));
                        value = raw;
                        proof {
                            match mode {
                                ConsumerMode::Spsc => {
                                    let ghost right = right_opt.unwrap();
                                    let ghost r = reader.unwrap();
                                    decode_published_head(right, before, view@, raw, read);
                                    cursor = HeadCursor { position: ConsumerPosition {
                                        word: self.loc(), first: right.positions()[right.tip()],
                                        published_stamp: read.timestamp, limit, completed: 0, pending: false,
                                    } };
                                    receipt = Some(HeadSample {
                                        head: right, word: raw, ticket: r@.published, before, after: view@, read,
                                    });
                                }
                                ConsumerMode::LiveMp => {
                                    let ghost right = right_opt.unwrap();
                                    let ghost key = mp_inv.constant().unwrap();
                                    decode_published_head(right, before, view@, raw, read);
                                    let tracked mut st = mp_state_opt.tracked_unwrap();
                                    let tracked hb = register_head_bound(
                                        key, &mut st, before, read.timestamp, right.positions()[right.tip()],
                                    );
                                    head_bound = Some(hb);
                                    cursor = HeadCursor { position: ConsumerPosition {
                                        word: self.loc(), first: right.positions()[right.tip()],
                                        published_stamp: read.timestamp, limit, completed: 0, pending: false,
                                    } };
                                    mp_parts = st.pack();
                                }
                                ConsumerMode::BoundedMp => {
                                    let tracked acc = bmp_access.tracked_unwrap();
                                    let tracked st = bmp_state_opt.tracked_unwrap();
                                    let tracked r = reader.tracked_unwrap();
                                    acc.finish_sc_load_head(&st, r, raw, read, before, view@);
                                    cursor = HeadCursor { position: ConsumerPosition {
                                        word: self.loc(), first: 2 * r@.published,
                                        published_stamp: read.timestamp, limit, completed: 0, pending: false,
                                    } };
                                    bmp_opt = Some(st);
                                }
                            }
                        }
                    });
                });
            });
        }};
        proof_with! { |= (Tracked(cursor), Ghost(receipt), Tracked(head_bound)) }
        value
    }

    /// Advertises `target` via one `Release` store on the consumer head across all three protocols.
    ///
    /// # Safety
    ///
    /// The caller must hold exclusive consumer access and have retired every slot before `target`.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        clippy::unused_unit,
        reason = "protocol invariants and head receipts vanish from native code"
    )]
    #[verus_spec(
        with Ghost(mode): Ghost<ConsumerMode>,
            Tracked(spsc_inv): Tracked<&SpscOptInv<S::Record, S::Vacancy, S::MarkerWord>>,
            Tracked(mp_inv): Tracked<&LiveOptInv<T, S>>,
            Tracked(bmp_inv): Tracked<&BoundedMpOptInv<T, S>>,
            Tracked(bmp_access): Tracked<Option<&BoundedMpAccess<T, S>>>,
            Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
            Tracked(rmeta): Tracked<&mut Option<GrowingReaderToken<S::Record, S::Vacancy, S::MarkerWord>>>,
            Tracked(mp_tok): Tracked<&mut Option<ConsumerHeadTok>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Ghost(target): Ghost<int>,
            Ghost(activation): Ghost<Option<(CellId, nat)>>
            -> out: (Tracked<Option<BoundaryHead>>, Tracked<Option<HeadRead>>, Ghost<StoreData>)
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            spsc_inv.namespace() != bmp_inv.namespace(),
            mp_inv.namespace() != bmp_inv.namespace(),
            represents(value, 2 * target),
            match mode {
                ConsumerMode::Spsc => {
                    &&& spsc_inv.constant() matches Some(skey)
                    &&& mp_inv.constant().is_none()
                    &&& bmp_inv.constant().is_none()
                    &&& self.loc() == skey.head()
                    &&& *old(reader) matches Some(r) && {
                        &&& r.id() == skey.reader()
                        &&& !r@.parked && !r@.taken && !r@.front_parked
                        &&& skey.is_bounded() ==> !r@.loaned()
                        &&& r@.published <= target <= r@.ticket - (if r@.claimed() { 1int } else { 0int })
                        &&& old(view)@.contains(r@.seen)
                    }
                    &&& !skey.is_bounded() ==> (
                        *old(rmeta) matches Some(rm) && rm.id() == skey->Growing_0.reader_meta
                    )
                }
                ConsumerMode::LiveMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant() matches Some(key)
                    &&& bmp_inv.constant().is_none()
                    &&& activation.is_none()
                    &&& key.observer.is_none()
                    &&& self.loc() == key.words.head()
                    &&& *old(mp_tok) matches Some(tok) && {
                        &&& tok.id() == key.consumer_id
                        &&& tok@.head_pos <= 2 * target <= 2 * tok@.gen_consumed
                        &&& old(view)@.contains(tok@.head_view)
                        &&& old(view)@.contains(tok@.gen_cover_view)
                        &&& forall |i: usize| i < key.slots
                            && #[trigger] tok@.gen_vacated.contains_key(i)
                            && 2 * tok@.gen_vacated[i].ticket < 2 * target
                            ==> old(view)@.contains(tok@.gen_vacated[i].seen)
                    }
                }
                ConsumerMode::BoundedMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant().is_none()
                    &&& activation.is_none()
                    &&& bmp_access matches Some(acc)
                    &&& bmp_inv.constant() == Some(acc.key())
                    &&& self.loc() == acc.key().head_loc
                    &&& *old(reader) matches Some(r) && {
                        &&& r.id() == acc.consumer_id()
                        &&& !r@.parked && !r@.loaned() && !r@.claimed()
                        &&& target == r@.ticket
                        &&& old(view)@.contains(r@.seen)
                    }
                }
            },
        ensures
            final(view)@.contains(old(view)@),
            out.2@.order == Ordering::Release,
            match mode {
                ConsumerMode::Spsc => {
                    let skey = spsc_inv.constant().unwrap();
                    let or = old(reader).unwrap();
                    &&& *final(reader) matches Some(fr)
                    &&& *final(mp_tok) == *old(mp_tok)
                    &&& fr.id() == or.id()
                    &&& fr@ == (ReaderProgress { published: target, seen: final(view)@, ..or@ })
                    &&& (!skey.is_bounded() ==> {
                        let orm = old(rmeta).unwrap();
                        let floor = HeadFloor {
                            head: self.loc(), stamp: out.2@.timestamp, position: 2 * target, seen: final(view)@,
                        };
                        &&& *final(rmeta) matches Some(frm)
                        &&& frm.id() == orm.id()
                        &&& frm@ == (GrowingReaderMeta { last_head: floor, ..orm@ })
                        &&& activation matches Some(act) ==> (
                            out.0@ matches Some(bh) && bh.activation() == act && bh.floor() == floor
                        )
                    })
                    &&& (skey.is_bounded() ==> *final(rmeta) == *old(rmeta))
                    &&& (activation.is_none() ==> out.0@.is_none())
                    &&& out.1@.is_none()
                }
                ConsumerMode::LiveMp => {
                    let key = mp_inv.constant().unwrap();
                    let ot = old(mp_tok).unwrap();
                    &&& *final(reader) == *old(reader)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(mp_tok) matches Some(ft)
                    &&& out.0@.is_none()
                    &&& ft.id() == key.consumer_id
                    &&& ft@ == (ConsumerHeadState {
                        head_tip: out.2@.timestamp, head_pos: 2 * target, head_view: final(view)@, ..ot@
                    })
                    &&& out.1@ matches Some(hr) && {
                        &&& observations::issued(hr, key.head_reads)
                        &&& hr.1@.0.observation().word == self.loc()
                        &&& hr.1@.0.observation().ticket == value
                        &&& hr.1@.0.observation().stamp == out.2@.timestamp
                        &&& hr.1@.0.observation().message == out.2@.message_view
                        &&& hr.1@.0.observation().seen == final(view)@
                        &&& hr.1@.1 == 2 * target
                    }
                    &&& final(view)@.contains(out.2@.message_view)
                }
                ConsumerMode::BoundedMp => {
                    let or = old(reader).unwrap();
                    &&& *final(reader) matches Some(fr)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(mp_tok) == *old(mp_tok)
                    &&& out.0@.is_none()
                    &&& out.1@.is_none()
                    &&& fr.id() == or.id()
                    &&& !fr@.parked
                    &&& fr@.at_published_head()
                    &&& fr@.ticket == or@.ticket
                    &&& fr@.published == or@.ticket
                    &&& fr@.seen == final(view)@
                }
            },
        opens_invariants [spsc_inv.namespace(), mp_inv.namespace(), bmp_inv.namespace()]
        no_unwind
    )]
    pub(in crate::queues) unsafe fn sc_commit_head_unified<T, S: SlotStorage<T>>(
        &self,
        value: i64,
    ) {
        proof_decl! {
            let tracked mut boundary_out: Option<BoundaryHead> = None;
            let tracked mut head_read_out: Option<HeadRead> = None;
            let ghost write_out: StoreData;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_parts => {
                    open_atomic_invariant!(bmp_inv.inner() => bmp_opt => {
                        let ghost before = view@;
                        let tracked mut spsc_ctx = None;
                        let tracked mut mp_ctx = None;
                        let tracked mut bmp_ctx = None;
                        let tracked mut head_pt: AtomicPointsTo<i64>;
                        proof {
                            match mode {
                                ConsumerMode::Spsc => {
                                    let ghost skey = spsc_inv.constant().unwrap();
                                    let tracked s = spsc;
                                    spsc = (None, None);
                                    let tracked (head_right, ctx) = take_spsc_head_word(
                                        s, skey, reader.tracked_borrow(),
                                        match rmeta { Some(rm) => Some(rm), None => None },
                                        before, target,
                                    );
                                    let ghost prior_head = head_right;
                                    head_right.expose_word();
                                    let tracked HeadRight { point, logical, tip } = head_right;
                                    head_pt = point;
                                    spsc_ctx = Some((ctx, logical, tip, Ghost(prior_head)));
                                }
                                ConsumerMode::LiveMp => {
                                    let ghost key = mp_inv.constant().unwrap();
                                    let tracked p = mp_parts;
                                    mp_parts = None;
                                    let tracked state = LiveState::unpack(p);
                                    let ghost prior_state = state;
                                    open_live_words(key, prior_state);
                                    state.consumer_auth.agree(mp_tok.tracked_borrow());
                                    let tracked (head_parts, rest) = state.extract_head();
                                    let tracked head_right = HeadRight::unpack(head_parts);
                                    let ghost prior_head = head_right;
                                    head_right.word().get_timestamp_monotonic(before, mp_tok.unwrap()@.head_view);
                                    head_right.expose_word();
                                    let tracked HeadRight { point, logical, tip } = head_right;
                                    head_pt = point;
                                    mp_ctx = Some((rest, Ghost(prior_state), logical, tip, Ghost(prior_head)));
                                }
                                ConsumerMode::BoundedMp => {
                                    let tracked acc = bmp_access.tracked_unwrap();
                                    let tracked b = bmp_opt;
                                    bmp_opt = None;
                                    let tracked (pt, rest) = acc.extract_head_pt(b.tracked_unwrap());
                                    let ghost old_pt = pt;
                                    head_pt = pt;
                                    bmp_ctx = Some((rest, Ghost(old_pt)));
                                }
                            }
                        }
                        let Ghost(w) = self.0.store(
                            value, Ordering::Release, Tracked(&mut *view), Tracked(&mut head_pt),
                        );
                        proof {
                            write_out = w;
                            match mode {
                                ConsumerMode::Spsc => {
                                    let ghost skey = spsc_inv.constant().unwrap();
                                    let tracked (ctx, logical, tip, Ghost(prior_head)) = spsc_ctx.tracked_unwrap();
                                    let tracked head_after = HeadRight { point: head_pt, logical, tip };
                                    let tracked (next_spsc, Ghost(_after_head), Ghost(floor)) = commit_spsc_head_word(
                                        ctx, skey, head_after, prior_head,
                                        reader.tracked_borrow_mut(), rmeta,
                                        value, target, w, before, view@,
                                    );
                                    spsc = next_spsc;
                                    if let Some(act) = activation {
                                        boundary_out = Some(BoundaryHead::new(act, floor));
                                    }
                                }
                                ConsumerMode::LiveMp => {
                                    let ghost key = mp_inv.constant().unwrap();
                                    let tracked (rest, Ghost(prior_state), logical, tip, Ghost(prior_head)) =
                                        mp_ctx.tracked_unwrap();
                                    let tracked mut head_right = HeadRight { point: head_pt, logical, tip };
                                    head_right.expose_word();
                                    head_right.record_head_release(prior_head, value, 2 * target, before, view@, w);
                                    let tracked new_head_parts = head_right.pack();
                                    let tracked mut state = LiveState::restore_head(new_head_parts, rest, prior_state);
                                    let tracked mut no_witness: super::super::verus::multi_producer::live::LiveWitness<T, S> = None;
                                    let tracked hr = commit_head_release(
                                        key, prior_state, &mut state, mp_tok.tracked_borrow_mut(),
                                        value, 2 * target, before, view@, w, &mut no_witness,
                                    );
                                    head_read_out = Some(hr);
                                    mp_parts = state.pack();
                                }
                                ConsumerMode::BoundedMp => {
                                    let tracked acc = bmp_access.tracked_unwrap();
                                    let tracked (rest, Ghost(old_pt)) = bmp_ctx.tracked_unwrap();
                                    ThreadView::contains_strict_contains(view@, before);
                                    bmp_opt = Some(acc.finish_sc_publish_head(
                                        rest, old_pt, head_pt, value, before, view@, w,
                                        reader.tracked_borrow_mut(),
                                    ));
                                }
                            }
                        }
                    });
                });
            });
        }};
        proof_with! { |= (Tracked(boundary_out), Tracked(head_read_out), Ghost(write_out)) }
        ()
    }

    /// Acquire-loads the consumer head word for size queries across all three protocols.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "protocol invariants vanish from native code"
    )]
    #[verus_spec(value =>
        with Ghost(mode): Ghost<ConsumerMode>,
            Tracked(spsc_inv): Tracked<&SpscOptInv<S::Record, S::Vacancy, S::MarkerWord>>,
            Tracked(mp_inv): Tracked<&LiveOptInv<T, S>>,
            Tracked(bmp_inv): Tracked<&BoundedMpOptInv<T, S>>,
            Tracked(bmp_access): Tracked<Option<&BoundedMpAccess<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(idle): Tracked<Option<&IdleSize>>,
            Tracked(claim): Tracked<&crate::queues::consumer_claim::QueueClaim>,
            Tracked(enrollment): Tracked<Option<&crate::queues::consumer_reader::ReaderEnrollment>>
            -> observation: (Ghost<SizeWord>, Tracked<Option<HeadRead>>)
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            spsc_inv.namespace() != bmp_inv.namespace(),
            mp_inv.namespace() != bmp_inv.namespace(),
            idle matches Some(bound) ==> old(view)@.contains(bound.ready),
            match mode {
                ConsumerMode::Spsc => {
                    &&& spsc_inv.constant() matches Some(skey)
                    &&& self.loc() == skey.head()
                    &&& spsc_inv.namespace() != crate::queues::consumer_claim::claim_namespace()
                    &&& (idle matches Some(bound) ==> bound.checkout matches Some(token) ==> {
                        &&& claim.ready() && claim.initial_reader_view().is_none()
                        &&& token.valid(claim.checkout_id(), claim.release_history())
                        &&& enrollment matches Some(receipt)
                        &&& receipt.id() == claim.enrollment_id() && receipt.parking_id().is_none()
                        &&& receipt@ == Some(skey.reader())
                    })
                    &&& (idle matches Some(bound) ==> bound.spsc(skey.reader(), skey.writer()))
                    &&& mp_inv.constant().is_none()
                    &&& bmp_inv.constant().is_none()
                }
                ConsumerMode::LiveMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant() matches Some(key)
                    &&& self.loc() == key.words.head()
                    &&& (idle matches Some(bound) ==> bound.live(key))
                    &&& bmp_inv.constant().is_none()
                }
                ConsumerMode::BoundedMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant().is_none()
                    &&& idle.is_none()
                    &&& bmp_access matches Some(acc)
                    &&& bmp_inv.constant() == Some(acc.key())
                    &&& self.loc() == acc.key().head_loc
                }
            },
        ensures
            final(view)@.contains(old(view)@),
            observation.0@.acquired(self.loc(), old(view)@),
            observation.0@.after == final(view)@,
            observation.0@.wire == value,
            idle matches Some(bound) ==> if !bound.parked() {
                &&& represents(value, 2 * bound.first)
                &&& mode is Spsc && bound.checkout.is_some() && spsc_inv.constant().unwrap() is Bounded ==>
                    bound.end - bound.first <= (spsc_inv.constant().unwrap()->Bounded_0).window.capacity
                &&& mode is LiveMp && mp_inv.constant().unwrap().words.bounded() ==>
                    2 * (bound.end - bound.first) <= mp_inv.constant().unwrap().words.window()
            } else {
                &&& mode is LiveMp
                &&& observation.1@ matches Some(receipt)
                &&& observations::issued(receipt, mp_inv.constant().unwrap().head_reads)
                &&& receipt.1@.0.observation().ticket == value
                &&& receipt.1@.0.observation().seen == final(view)@
                &&& receipt.1@.0.observation().stamp == observation.0@.read.timestamp
            },
        opens_invariants [spsc_inv.namespace(), mp_inv.namespace(), bmp_inv.namespace(), crate::queues::consumer_claim::claim_namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn acquire_head_unified<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let tracked credit = vstd::invariant::create_open_invariant_credit(); }
        proof_decl! { let ghost sample; let tracked mut receipt = None; }
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                proof {
                    if mode is Spsc {
                        if let Some(bound) = idle {
                            if bound.checkout.is_some() {
                                super::spsc_words::consumer::reserved_size_head(
                                    &spsc, spsc_inv.constant().unwrap(), bound, old(view)@, claim,
                                    enrollment.tracked_unwrap(), credit,
                                );
                            }
                        }
                    }
                }
                open_atomic_invariant!(mp_inv.inner() => mp_parts => {
                    open_atomic_invariant!(bmp_inv.inner() => bmp_opt => {
                        let tracked mut mp_state_opt: Option<LiveState<T, S>> = None;
                        let tracked mut bmp_state_opt: Option<BoundedMpState<T, S>> = None;
                        proof {
                            if mode is LiveMp {
                                let tracked p = mp_parts;
                                mp_parts = None;
                                mp_state_opt = Some(LiveState::unpack(p));
                            } else if mode is BoundedMp {
                                let tracked b = bmp_opt;
                                bmp_opt = None;
                                bmp_state_opt = Some(b.tracked_unwrap());
                            }
                        }
                        let tracked pt = borrow_unified_size_pt::<T, S, true>(
                            mode, &spsc, spsc_inv.constant(),
                            &mp_state_opt, mp_inv.constant(),
                            &bmp_state_opt, bmp_access, self.loc(), idle, old(view)@,
                        );
                        let (raw, Ghost(read)) =
                            (self.0).load(Ordering::Acquire, Tracked(view), Tracked(pt));
                        value = raw;
                        proof {
                            sample = SizeWord { point: *pt, read, wire: raw, after: view@ };
                            if let Some(bound) = idle {
                                if !bound.parked() {
                                    sample.exact(old(view)@, 2 * bound.first);
                                } else {
                                    let ghost key = mp_inv.constant().unwrap();
                                    let tracked st = mp_state_opt.tracked_borrow_mut();
                                    open_live_words(key, *st);
                                    HeadRight::original_word(st.head);
                                    let evidence = TicketEvidence::from_observation(TicketObservation {
                                        word: self.loc(), ticket: raw, stamp: read.timestamp,
                                        message: read.message_view, seen: view@,
                                    });
                                    assert(HeadRight::from_parts(st.head).word().hist().contains_timestamp(read.timestamp));
                                    assert(HeadRight::from_parts(st.head).positions().contains_key(read.timestamp));
                                    receipt = Some(register_head_read(key, st, evidence));
                                }
                            }
                            if mode is LiveMp {
                                mp_parts = mp_state_opt.tracked_unwrap().pack();
                            } else if mode is BoundedMp {
                                bmp_opt = Some(bmp_state_opt.tracked_unwrap());
                            }
                        }
                    });
                });
            });
        }};
        proof_with! { |= (Ghost(sample), Tracked(receipt)) }
        value
    }

    /// Acquire-loads the producer tail word for size queries across all three protocols.
    #[inline(always)]
    #[allow(
        clippy::extra_unused_type_parameters,
        reason = "protocol invariants vanish from native code"
    )]
    #[verus_spec(value =>
        with Ghost(mode): Ghost<ConsumerMode>,
            Tracked(spsc_inv): Tracked<&SpscOptInv<S::Record, S::Vacancy, S::MarkerWord>>,
            Tracked(mp_inv): Tracked<&LiveOptInv<T, S>>,
            Tracked(bmp_inv): Tracked<&BoundedMpOptInv<T, S>>,
            Tracked(bmp_access): Tracked<Option<&BoundedMpAccess<T, S>>>,
            Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(idle): Tracked<Option<&IdleSize>>
            -> observation: Ghost<SizeWord>
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            spsc_inv.namespace() != bmp_inv.namespace(),
            mp_inv.namespace() != bmp_inv.namespace(),
            idle matches Some(bound) ==> old(view)@.contains(bound.ready),
            match mode {
                ConsumerMode::Spsc => {
                    &&& spsc_inv.constant() matches Some(skey)
                    &&& self.loc() == skey.tail()
                    &&& (idle matches Some(bound) ==> bound.spsc(skey.reader(), skey.writer()))
                    &&& mp_inv.constant().is_none()
                    &&& bmp_inv.constant().is_none()
                }
                ConsumerMode::LiveMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant() matches Some(key)
                    &&& self.loc() == key.words.tail()
                    &&& (idle matches Some(bound) ==> bound.live(key))
                    &&& bmp_inv.constant().is_none()
                }
                ConsumerMode::BoundedMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& mp_inv.constant().is_none()
                    &&& idle.is_none()
                    &&& bmp_access matches Some(acc)
                    &&& bmp_inv.constant() == Some(acc.key())
                    &&& self.loc() == acc.key().tail_loc
                }
            },
        ensures
            final(view)@.contains(old(view)@),
            observation@.acquired(self.loc(), old(view)@),
            observation@.after == final(view)@,
            observation@.wire == value,
            idle matches Some(bound) ==> represents(value, 2 * bound.end),
        opens_invariants [spsc_inv.namespace(), mp_inv.namespace(), bmp_inv.namespace()]
        no_unwind
    )]
    pub(in crate::queues) fn acquire_tail_unified<T, S: SlotStorage<T>>(&self) -> i64 {
        let value;
        proof_decl! { let ghost sample; }
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_parts => {
                    open_atomic_invariant!(bmp_inv.inner() => bmp_opt => {
                        let tracked mut mp_state_opt: Option<LiveState<T, S>> = None;
                        let tracked mut bmp_state_opt: Option<BoundedMpState<T, S>> = None;
                        proof {
                            if mode is LiveMp {
                                let tracked p = mp_parts;
                                mp_parts = None;
                                mp_state_opt = Some(LiveState::unpack(p));
                            } else if mode is BoundedMp {
                                let tracked b = bmp_opt;
                                bmp_opt = None;
                                bmp_state_opt = Some(b.tracked_unwrap());
                            }
                        }
                        let tracked pt = borrow_unified_size_pt::<T, S, false>(
                            mode, &spsc, spsc_inv.constant(),
                            &mp_state_opt, mp_inv.constant(),
                            &bmp_state_opt, bmp_access, self.loc(), idle, old(view)@,
                        );
                        let (raw, Ghost(read)) =
                            (self.0).load(Ordering::Acquire, Tracked(view), Tracked(pt));
                        value = raw;
                        proof {
                            sample = SizeWord { point: *pt, read, wire: raw, after: view@ };
                            if let Some(bound) = idle { sample.exact(old(view)@, 2 * bound.end); }
                            if mode is LiveMp {
                                mp_parts = mp_state_opt.tracked_unwrap().pack();
                            } else if mode is BoundedMp {
                                bmp_opt = Some(bmp_state_opt.tracked_unwrap());
                            }
                        }
                    });
                });
            });
        }};
        proof_with! { |= Ghost(sample) }
        value
    }
}
