// verus: proven
//! Zero-branch unified consumer slot operations across SPSC, live MP, and stationary bounded MP.

use core::ptr;
use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{Objective, ViewSeen};
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

use super::bounded_mp_slot::{BoundedMpSlotExec, BoundedMpSlotSpec};
#[cfg(verus_keep_ghost)]
use super::boxed_storage::spsc_ops_types::{SpscClaimed, SpscObserveOut};
use super::boxed_storage::spsc_ops_types::{
    SpscHeldFront, SpscReaderToken, SpscRegistry, SpscShared, SpscTakenSlot, SpscTicketInstance,
};
use super::compact_payload::recover_compact_lease;
use super::spsc_consumer::{SpscConsumerOps, SpscConsumerProof};
use super::{CompactPointer, EMPTY, PointerSlot, TaggedSlot};
#[cfg(verus_keep_ghost)]
use super::{FULL, LINK, SlotSpec};
use crate::queues::consumer_reader::PhysicalReader;
use crate::queues::queue_utils::compact_slot_state;

#[cfg(verus_keep_ghost)]
use super::bounded_mp_slot::{readable_to_tagged_parts, tagged_parts_to_readable};
#[cfg(verus_keep_ghost)]
use super::compact_payload::physical::{
    PublicationParts as CompactRecord, compact_parked_front_facts,
};
#[cfg(verus_keep_ghost)]
use super::compact_payload::{
    CompactPublication, compact_lease_value, compact_lease_visible_later, pack_release,
};
#[cfg(verus_keep_ghost)]
use super::link_clear::{
    LinkWord, expose_compact_link_constants, expose_compact_link_words,
    expose_tagged_link_constants, expose_tagged_link_words,
};
#[cfg(verus_keep_ghost)]
use super::slot_link::returned::{self, Payload};
#[cfg(verus_keep_ghost)]
use super::spsc_consumer::proof::{
    SpscReadCtx, borrow_spsc_read_point, bounded_republish_front_ctx, close_spsc_reobserve,
    close_spsc_take_poll, close_spsc_take_transfer, extract_spsc_front_word, open_spsc_read,
    spsc_front_ticket, spsc_observe_done, spsc_observe_ready, spsc_republish_done,
    spsc_republish_ready, spsc_take_poll_done, spsc_take_ready, spsc_take_transfer_done,
};
#[cfg(verus_keep_ghost)]
use super::spsc_consumer::{
    expose_compact_front_readable, expose_tagged_front_readable, finish_compact_observe_bounded,
    finish_compact_observe_growing_fresh, finish_compact_observe_growing_held,
    finish_tagged_observe_bounded, finish_tagged_observe_growing,
};
#[cfg(verus_keep_ghost)]
use super::spsc_ops::{SpscSlotSpec, expose_compact_spsc_spec, expose_tagged_spsc_spec};
#[cfg(verus_keep_ghost)]
use super::tagged_allocation::{match_tagged_vacancy, take_tagged_vacancy};
#[cfg(verus_keep_ghost)]
use super::tagged_payload::PublishedValue;
#[cfg(verus_keep_ghost)]
use super::tagged_payload::physical::{
    PublicationParts as TaggedRecord, Vacancy as TaggedVacancy, tagged_parked_front_facts,
};
#[cfg(verus_keep_ghost)]
use crate::queues::verus::front_history::FrontMessage;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::consumer::growing_republish_front;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::growing_spsc::spsc_growing;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::sees_latest;
#[cfg(verus_keep_ghost)]
use crate::queues::verus::spsc_front_park::ParkedFrontEntry;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::{
    LoadData, StoreData, group_view_history, load_acquire, load_relaxed, store_relaxed,
    store_release,
};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, group_thread_view_axioms};

pub(in crate::queues) use super::boxed_storage::unified_consumer_types::{
    UnifiedBmpHeld, UnifiedConsumerMode, UnifiedMpHeld, UnifiedMpTaken, UnifiedObserveOut,
    UnifiedSpscOptInv, UnifiedTakePollOut, UnifiedTakeTransferOut,
};

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod proof_types;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use proof_types::MpObserveStep;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

/// Zero-cycle protocol adapter supplying live-MP and stationary bounded-MP invariant transitions
/// to `UnifiedConsumerOps<T>` without coupling `SlotOps<T>` to `Chunk` or `LiveShared`.
#[allow(
    private_bounds,
    private_interfaces,
    reason = "unified consumer window trait stays inside crate::queues"
)]
pub(in crate::queues) trait UnifiedConsumerWindow<
    T,
    S: SpscConsumerProof<T> + BoundedMpSlotSpec<T>,
>: Sized
{
    type MpKey;
    type MpState: Objective;
    type MpPred: InvariantPredicate<Self::MpKey, Self::MpState>;
    type MpCursor;
    type MpShare;
    type MpHeldMeta;
    type MpTakenMeta;
    type MpLinkRet;
    type MpConsumeReceipt;
    type MpObsCtx;
    type MpWriteCtx;

    type BmpKey;
    type BmpState: Objective;
    type BmpPred: InvariantPredicate<Self::BmpKey, Self::BmpState>;
    type BmpAccess;
    type BmpLoanMeta;
    type BmpObsCtx;
    type BmpWriteCtx;

    spec fn mp_key_active(mp_key: Self::MpKey) -> bool;
    spec fn bmp_key_active(bmp_key: Self::BmpKey, acc: &Self::BmpAccess) -> bool;

    spec fn mp_observe_ready(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        share: Self::MpShare,
        held: Option<UnifiedMpHeld<T, S, Self>>,
        view: ThreadView,
    ) -> bool;

    spec fn mp_obs_ctx_pt(ctx: Self::MpObsCtx) -> AtomicPointsTo<S::MarkerWord>;

    spec fn mp_obs_ctx_valid(
        mp_key: Self::MpKey,
        ctx: Self::MpObsCtx,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        share: Self::MpShare,
        held: Option<UnifiedMpHeld<T, S, Self>>,
        before: ThreadView,
    ) -> bool;

    spec fn mp_observe_done(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        old_cursor: Self::MpCursor,
        new_cursor: Self::MpCursor,
        share: Self::MpShare,
        old_held: Option<UnifiedMpHeld<T, S, Self>>,
        before: ThreadView,
        after: ThreadView,
        for_peek: bool,
        state: u8,
        out_held: Option<UnifiedMpHeld<T, S, Self>>,
        out_link: Option<Self::MpLinkRet>,
    ) -> bool;

    spec fn mp_held_valid(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        held: UnifiedMpHeld<T, S, Self>,
        view: ThreadView,
        need_loan: bool,
    ) -> bool;

    spec fn mp_held_index(meta: Self::MpHeldMeta) -> usize;
    spec fn mp_held_point(meta: Self::MpHeldMeta) -> AtomicPointsTo<S::MarkerWord>;
    spec fn mp_held_msg(meta: Self::MpHeldMeta) -> FrontMessage<S::MarkerWord>;
    spec fn mp_held_seen(meta: Self::MpHeldMeta) -> ThreadView;
    spec fn mp_held_item(meta: Self::MpHeldMeta) -> T;

    spec fn mp_write_ctx_valid(
        mp_key: Self::MpKey,
        ctx: Self::MpWriteCtx,
        point: AtomicPointsTo<S::MarkerWord>,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        for_republish: bool,
    ) -> bool;

    spec fn mp_take_poll_done(
        mp_key: Self::MpKey,
        old_cursor: Self::MpCursor,
        new_cursor: Self::MpCursor,
        meta: Self::MpHeldMeta,
        before: ThreadView,
        after: ThreadView,
        item: T,
        receipt: Self::MpConsumeReceipt,
    ) -> bool;

    spec fn mp_take_transfer_done(
        mp_key: Self::MpKey,
        slots: Seq<S>,
        old_cursor: Self::MpCursor,
        new_cursor: Self::MpCursor,
        meta: Self::MpHeldMeta,
        before: ThreadView,
        after: ThreadView,
        item: T,
        taken: UnifiedMpTaken<T, S, Self>,
    ) -> bool;

    spec fn mp_republish_ready(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        taken: UnifiedMpTaken<T, S, Self>,
        value: T,
        view: ThreadView,
    ) -> bool;

    spec fn mp_republish_done(
        mp_key: Self::MpKey,
        old_cursor: Self::MpCursor,
        new_cursor: Self::MpCursor,
        before: ThreadView,
        after: ThreadView,
    ) -> bool;

    spec fn mp_taken_index(meta: Self::MpTakenMeta) -> usize;
    spec fn mp_taken_seen(meta: Self::MpTakenMeta) -> ThreadView;

    spec fn bmp_observe_ready(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        slot: &S,
        slots: Seq<S>,
        reader: PhysicalReader,
        view: ThreadView,
    ) -> bool;

    spec fn bmp_obs_ctx_pt(ctx: Self::BmpObsCtx) -> AtomicPointsTo<S::MarkerWord>;

    spec fn bmp_obs_ctx_valid(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        ctx: Self::BmpObsCtx,
        slot: &S,
        slots: Seq<S>,
        reader: PhysicalReader,
        before: ThreadView,
    ) -> bool;

    spec fn bmp_observe_done(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        slot: &S,
        slots: Seq<S>,
        old_reader: PhysicalReader,
        new_reader: PhysicalReader,
        before: ThreadView,
        after: ThreadView,
        state: u8,
        out_held: Option<UnifiedBmpHeld<T, S, Self>>,
    ) -> bool;

    spec fn bmp_held_valid(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        slot: &S,
        slots: Seq<S>,
        reader: PhysicalReader,
        held: UnifiedBmpHeld<T, S, Self>,
        view: ThreadView,
    ) -> bool;

    spec fn bmp_held_index(meta: Self::BmpLoanMeta) -> usize;
    spec fn bmp_held_point(meta: Self::BmpLoanMeta) -> AtomicPointsTo<S::MarkerWord>;
    spec fn bmp_held_msg(meta: Self::BmpLoanMeta) -> FrontMessage<S::MarkerWord>;
    spec fn bmp_held_item(meta: Self::BmpLoanMeta) -> T;

    spec fn bmp_write_ctx_valid(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        ctx: Self::BmpWriteCtx,
        point: AtomicPointsTo<S::MarkerWord>,
        slots: Seq<S>,
        reader: PhysicalReader,
    ) -> bool;

    spec fn bmp_take_poll_done(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        old_reader: PhysicalReader,
        new_reader: PhysicalReader,
        meta: Self::BmpLoanMeta,
        before: ThreadView,
        after: ThreadView,
        item: T,
    ) -> bool;

    proof fn mp_held_facts(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        held: UnifiedMpHeld<T, S, Self>,
        view: ThreadView,
        need_loan: bool,
    )
        requires
            Self::mp_held_valid(mp_key, slot, slots, cursor, held, view, need_loan),
        ensures
            Self::mp_held_index(held.meta) < slots.len(),
            *slot == slots[Self::mp_held_index(held.meta) as int],
            S::front_readable_matches_record(
                slot,
                held.readable,
                Self::mp_held_point(held.meta),
                Self::mp_held_msg(held.meta),
                Self::mp_held_item(held.meta),
            ),
            sees_latest(
                Self::mp_held_point(held.meta),
                Self::mp_held_seen(held.meta),
                Self::mp_held_msg(held.meta).stamp,
            ),
            view.contains(Self::mp_held_seen(held.meta)),
            Self::mp_held_seen(held.meta).contains(Self::mp_held_msg(held.meta).message),
            held.word_loan.is_some() == need_loan;

    proof fn mp_taken_facts(
        mp_key: Self::MpKey,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        taken: UnifiedMpTaken<T, S, Self>,
        value: T,
        view: ThreadView,
    )
        requires
            Self::mp_republish_ready(mp_key, slot, slots, cursor, taken, value, view),
        ensures
            Self::mp_taken_index(taken.meta) < slots.len(),
            *slot == slots[Self::mp_taken_index(taken.meta) as int],
            (S::spsc_vacant(slots))(Self::mp_taken_index(taken.meta), taken.vacancy, Self::mp_taken_seen(taken.meta)),
            view.contains(Self::mp_taken_seen(taken.meta));

    proof fn bmp_held_facts(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        slot: &S,
        slots: Seq<S>,
        reader: PhysicalReader,
        held: UnifiedBmpHeld<T, S, Self>,
        view: ThreadView,
    )
        requires
            Self::bmp_held_valid(bmp_key, acc, slot, slots, reader, held, view),
        ensures
            Self::bmp_held_index(held.meta) < slots.len(),
            *slot == slots[Self::bmp_held_index(held.meta) as int],
            S::front_readable_matches_record(
                slot,
                held.readable,
                Self::bmp_held_point(held.meta),
                Self::bmp_held_msg(held.meta),
                Self::bmp_held_item(held.meta),
            ),
            view.contains(Self::bmp_held_msg(held.meta).message);

    proof fn open_mp_observe(
        mp_key: Self::MpKey,
        tracked mp_state: Self::MpState,
        slot: &S,
        slots: Seq<S>,
        tracked cursor: &Self::MpCursor,
        share: Self::MpShare,
        held: Option<UnifiedMpHeld<T, S, Self>>,
        before: ThreadView,
    ) -> (tracked ctx: Self::MpObsCtx)
        requires
            Self::MpPred::inv(mp_key, mp_state),
            Self::mp_observe_ready(mp_key, slot, slots, *cursor, share, held, before),
        ensures
            Self::mp_obs_ctx_valid(mp_key, ctx, slot, slots, *cursor, share, held, before);

    proof fn open_mp_for_take_read(
        mp_key: Self::MpKey,
        tracked mp_state: Self::MpState,
        slot: &S,
        slots: Seq<S>,
        tracked cursor: &Self::MpCursor,
        held: UnifiedMpHeld<T, S, Self>,
        before: ThreadView,
    ) -> (tracked ctx: Self::MpObsCtx)
        requires
            Self::MpPred::inv(mp_key, mp_state),
            Self::mp_held_valid(mp_key, slot, slots, *cursor, held, before, false),
        ensures
            Self::mp_obs_ctx_valid(mp_key, ctx, slot, slots, *cursor, arbitrary(), Some(held), before);

    proof fn borrow_mp_observe_pt<'a>(
        mp_key: Self::MpKey,
        tracked ctx: &'a Self::MpObsCtx,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        share: Self::MpShare,
        held: Option<UnifiedMpHeld<T, S, Self>>,
        before: ThreadView,
    ) -> (tracked pt: &'a AtomicPointsTo<S::MarkerWord>)
        requires
            Self::mp_obs_ctx_valid(mp_key, *ctx, slot, slots, cursor, share, held, before),
        ensures
            pt.loc() == slot.link_location(),
            *pt == Self::mp_obs_ctx_pt(*ctx),
            held matches Some(h) ==> {
                &&& sees_latest(*pt, before, Self::mp_held_msg(h.meta).stamp)
                &&& pt.hist().get(Self::mp_held_msg(h.meta).stamp)
                    == Some((Self::mp_held_msg(h.meta).word, Self::mp_held_msg(h.meta).message))
            };

    proof fn close_mp_reobserve(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpObsCtx,
        slot: &S,
        slots: Seq<S>,
        cursor: Self::MpCursor,
        held: UnifiedMpHeld<T, S, Self>,
        before: ThreadView,
    ) -> (tracked mp_state: Self::MpState)
        requires
            Self::mp_obs_ctx_valid(mp_key, ctx, slot, slots, cursor, arbitrary(), Some(held), before),
        ensures
            Self::MpPred::inv(mp_key, mp_state);

    proof fn finish_mp_observe(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpObsCtx,
        slot: &S,
        slots: Seq<S>,
        tracked cursor: &mut Self::MpCursor,
        share: Self::MpShare,
        tracked held_meta: Option<Self::MpHeldMeta>,
        old_held_spec: Option<UnifiedMpHeld<T, S, Self>>,
        pt_val: AtomicPointsTo<S::MarkerWord>,
        word: S::MarkerWord,
        load: LoadData,
        before: ThreadView,
        tracked after: ViewSeen,
        for_peek: bool,
    ) -> (tracked out: (
        Self::MpState,
        MpObserveStep<S::Record, S::MarkerWord, Self::MpHeldMeta, Self::MpLinkRet>,
    ))
        requires
            Self::mp_observe_ready(mp_key, slot, slots, *old(cursor), share, old_held_spec, before),
            Self::mp_obs_ctx_valid(mp_key, ctx, slot, slots, *old(cursor), share, old_held_spec, before),
            held_meta.is_some() == old_held_spec.is_some(),
            old_held_spec matches Some(h) ==> held_meta == Some(h.meta),
            pt_val == Self::mp_obs_ctx_pt(ctx),
            pt_val.loc() == slot.link_location(),
            load.order == Ordering::Acquire,
            load_acquire(pt_val, before, after@, word, load.timestamp, load.message_view),
            after@.contains(before),
        ensures
            Self::MpPred::inv(mp_key, out.0),
            (out.1.reobserved.is_some() ==> out.1.lent.is_none() && out.1.link.is_none()),
            (out.1.lent.is_some() ==> out.1.reobserved.is_none() && out.1.link.is_none()),
            (out.1.link.is_some() ==> out.1.reobserved.is_none() && out.1.lent.is_none()),
            out.1.reobserved.is_some() == old_held_spec.is_some(),
            out.1.reobserved matches Some((meta, wl)) ==> {
                let oh = old_held_spec.unwrap();
                let out_h = UnifiedMpHeld {
                    phantom: core::marker::PhantomData,
                    readable: oh.readable,
                    word_loan: wl,
                    meta,
                };
                &&& S::is_payload_word(word)
                &&& Self::mp_observe_done(
                    mp_key, slot, slots, *old(cursor), *final(cursor), share,
                    old_held_spec, before, after@, for_peek && S::spsc_needs_word_loan(),
                    FULL, Some(out_h), None,
                )
            },
            out.1.lent matches Some((rec, pt, msg, meta, wl)) ==> {
                &&& S::is_payload_word(word)
                &&& Self::mp_held_index(meta) < slots.len()
                &&& *slot == slots[Self::mp_held_index(meta) as int]
                &&& (S::spsc_records(slots))(Self::mp_held_index(meta), Some(rec), pt@, msg@)
                &&& S::item(rec) == Self::mp_held_item(meta)
                &&& msg@.word == word
                &&& after@.contains(msg@.message)
                &&& sees_latest(pt@, after@, msg@.stamp)
                &&& pt@.covers_messages(msg@.stamp, after@)
                &&& wl.is_some() == (for_peek && S::spsc_needs_word_loan())
                &&& (wl matches Some(wpt) ==> wpt == pt@)
                &&& forall |readable: S::FrontReadable|
                    #[trigger] S::front_readable_matches_record(slot, readable, pt@, msg@, S::item(rec))
                    && S::front_readable_from_record(slot, readable, rec)
                    && (for_peek && S::spsc_needs_word_loan() ==> S::front_readable_valid(slot, readable, wl, after@))
                    ==> Self::mp_observe_done(
                        mp_key, slot, slots, *old(cursor), *final(cursor), share,
                        old_held_spec, before, after@, for_peek && S::spsc_needs_word_loan(),
                        FULL,
                        Some(UnifiedMpHeld {
                            phantom: core::marker::PhantomData,
                            readable,
                            word_loan: wl,
                            meta,
                        }),
                        None,
                    )
            },
            out.1.link matches Some(ret) ==> {
                &&& S::is_link(word)
                &&& Self::mp_observe_done(
                    mp_key, slot, slots, *old(cursor), *final(cursor), share,
                    old_held_spec, before, after@, for_peek && S::spsc_needs_word_loan(),
                    LINK, None, Some(ret),
                )
            },
            (out.1.reobserved.is_none() && out.1.lent.is_none() && out.1.link.is_none()) ==> {
                &&& word == S::link_vacancy()
                &&& Self::mp_observe_done(
                    mp_key, slot, slots, *old(cursor), *final(cursor), share,
                    old_held_spec, before, after@, for_peek && S::spsc_needs_word_loan(),
                    EMPTY, None, None,
                )
            };

    proof fn extract_mp_write_word(
        mp_key: Self::MpKey,
        tracked mp_state: Self::MpState,
        slots: Seq<S>,
        tracked cursor: &Self::MpCursor,
        for_republish: bool,
        held_opt: Option<UnifiedMpHeld<T, S, Self>>,
        taken_opt: Option<(UnifiedMpTaken<T, S, Self>, T)>,
        slot: &S,
        view: ThreadView,
    ) -> (tracked out: (AtomicPointsTo<S::MarkerWord>, Self::MpWriteCtx))
        requires
            Self::MpPred::inv(mp_key, mp_state),
            !for_republish ==> (held_opt matches Some(h) && Self::mp_held_valid(mp_key, slot, slots, *cursor, h, view, false)),
            for_republish ==> (taken_opt matches Some((tk, v)) && Self::mp_republish_ready(mp_key, slot, slots, *cursor, tk, v, view)),
        ensures
            out.0.loc() == slot.link_location(),
            Self::mp_write_ctx_valid(mp_key, out.1, out.0, slots, *cursor, for_republish);

    proof fn finish_mp_take_poll(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpWriteCtx,
        slots: Seq<S>,
        tracked cursor: &mut Self::MpCursor,
        tracked meta: Self::MpHeldMeta,
        held: UnifiedMpHeld<T, S, Self>,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        prior_point: AtomicPointsTo<S::MarkerWord>,
        tracked vac: S::Vacancy,
        clear: StoreData,
        init_view: ThreadView,
        start: ThreadView,
        after: ThreadView,
        item: T,
    ) -> (tracked out: (Self::MpState, Self::MpConsumeReceipt))
        requires
            Self::mp_write_ctx_valid(mp_key, ctx, prior_point, slots, *old(cursor), false),
            held.meta == meta,
            Self::mp_held_index(meta) < slots.len(),
            Self::mp_held_valid(
                mp_key, &slots[Self::mp_held_index(meta) as int], slots, *old(cursor), held, init_view, false,
            ),
            item == Self::mp_held_item(meta),
            (S::spsc_vacant(slots))(Self::mp_held_index(meta), vac, after),
            start.contains(init_view),
            start.contains(Self::mp_held_seen(meta)),
            after.contains(start),
            clear.order == Ordering::Relaxed,
            store_relaxed(prior_point, point, start, after, S::link_vacancy(), clear.timestamp, clear.message_view),
        ensures
            Self::MpPred::inv(mp_key, out.0),
            Self::mp_take_poll_done(mp_key, *old(cursor), *final(cursor), meta, init_view, after, item, out.1);

    proof fn finish_mp_take_transfer(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpWriteCtx,
        slots: Seq<S>,
        tracked cursor: &mut Self::MpCursor,
        tracked meta: Self::MpHeldMeta,
        held: UnifiedMpHeld<T, S, Self>,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        prior_point: AtomicPointsTo<S::MarkerWord>,
        tracked vac: S::Vacancy,
        clear: StoreData,
        init_view: ThreadView,
        start: ThreadView,
        after: ThreadView,
        item: T,
    ) -> (tracked out: (Self::MpState, UnifiedMpTaken<T, S, Self>))
        requires
            Self::mp_write_ctx_valid(mp_key, ctx, prior_point, slots, *old(cursor), false),
            held.meta == meta,
            Self::mp_held_index(meta) < slots.len(),
            Self::mp_held_valid(
                mp_key, &slots[Self::mp_held_index(meta) as int], slots, *old(cursor), held, init_view, false,
            ),
            item == Self::mp_held_item(meta),
            (S::spsc_vacant(slots))(Self::mp_held_index(meta), vac, after),
            start.contains(init_view),
            start.contains(Self::mp_held_seen(meta)),
            after.contains(start),
            clear.order == Ordering::Relaxed,
            store_relaxed(prior_point, point, start, after, S::link_vacancy(), clear.timestamp, clear.message_view),
        ensures
            Self::MpPred::inv(mp_key, out.0),
            Self::mp_take_transfer_done(mp_key, slots, *old(cursor), *final(cursor), meta, init_view, after, item, out.1);

    proof fn finish_mp_republish(
        mp_key: Self::MpKey,
        tracked ctx: Self::MpWriteCtx,
        slots: Seq<S>,
        tracked cursor: &mut Self::MpCursor,
        tracked meta: Self::MpTakenMeta,
        taken: UnifiedMpTaken<T, S, Self>,
        tracked record: S::Record,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        prior_point: AtomicPointsTo<S::MarkerWord>,
        word: S::MarkerWord,
        release: StoreData,
        init_view: ThreadView,
        start: ThreadView,
        after: ThreadView,
        value: T,
    ) -> (tracked mp_state: Self::MpState)
        requires
            Self::mp_write_ctx_valid(mp_key, ctx, prior_point, slots, *old(cursor), true),
            taken.meta == meta,
            Self::mp_taken_index(meta) < slots.len(),
            Self::mp_republish_ready(
                mp_key, &slots[Self::mp_taken_index(meta) as int], slots, *old(cursor), taken, value, init_view,
            ),
            start.contains(init_view),
            start.contains(Self::mp_taken_seen(meta)),
            after.contains(start),
            release.order == Ordering::Release,
            S::is_payload_word(word),
            (S::spsc_payload_word())(word),
            store_release(prior_point, point, start, after, word, release.timestamp, release.message_view),
            (S::spsc_records(slots))(
                Self::mp_taken_index(meta), Some(record), point,
                FrontMessage { stamp: release.timestamp, word, message: release.message_view },
            ),
            S::item(record) == value,
        ensures
            Self::MpPred::inv(mp_key, mp_state),
            Self::mp_republish_done(mp_key, *old(cursor), *final(cursor), init_view, after);

    proof fn open_bmp_observe(
        bmp_key: Self::BmpKey,
        tracked acc: &Self::BmpAccess,
        tracked bmp_state: Self::BmpState,
        slot: &S,
        slots: Seq<S>,
        tracked reader: &PhysicalReader,
        before: ThreadView,
    ) -> (tracked ctx: Self::BmpObsCtx)
        requires
            Self::BmpPred::inv(bmp_key, bmp_state),
            Self::bmp_observe_ready(bmp_key, acc, slot, slots, *reader, before),
        ensures
            Self::bmp_obs_ctx_valid(bmp_key, acc, ctx, slot, slots, *reader, before);

    proof fn borrow_bmp_observe_pt<'a>(
        bmp_key: Self::BmpKey,
        acc: &Self::BmpAccess,
        tracked ctx: &'a Self::BmpObsCtx,
        slot: &S,
        slots: Seq<S>,
        reader: PhysicalReader,
        before: ThreadView,
    ) -> (tracked pt: &'a AtomicPointsTo<S::MarkerWord>)
        requires
            Self::bmp_obs_ctx_valid(bmp_key, acc, *ctx, slot, slots, reader, before),
        ensures
            pt.loc() == slot.link_location(),
            *pt == Self::bmp_obs_ctx_pt(*ctx);

    proof fn finish_bmp_observe(
        bmp_key: Self::BmpKey,
        tracked acc: &Self::BmpAccess,
        tracked ctx: Self::BmpObsCtx,
        slot: &S,
        slots: Seq<S>,
        tracked reader: &mut PhysicalReader,
        pt_val: AtomicPointsTo<S::MarkerWord>,
        word: S::MarkerWord,
        load: LoadData,
        before: ThreadView,
        after: ThreadView,
    ) -> (tracked out: (
        Self::BmpState,
        Option<(S::PublishedParts, Ghost<AtomicPointsTo<S::MarkerWord>>, Ghost<FrontMessage<S::MarkerWord>>, Self::BmpLoanMeta)>,
    ))
        requires
            Self::bmp_obs_ctx_valid(bmp_key, acc, ctx, slot, slots, *old(reader), before),
            pt_val == Self::bmp_obs_ctx_pt(ctx),
            pt_val.loc() == slot.link_location(),
            load.order == Ordering::Acquire,
            load_acquire(pt_val, before, after, word, load.timestamp, load.message_view),
            after.contains(before),
        ensures
            Self::BmpPred::inv(bmp_key, out.0),
            out.1.is_some() == S::is_payload_word(word),
            out.1.is_none() ==> {
                &&& word == S::link_vacancy()
                &&& Self::bmp_observe_done(
                    bmp_key, acc, slot, slots, *old(reader), *final(reader), before, after, EMPTY, None,
                )
            },
            out.1 matches Some((parts, pt, msg, meta)) ==> {
                &&& Self::bmp_held_index(meta) < slots.len()
                &&& *slot == slots[Self::bmp_held_index(meta) as int]
                &&& S::packed_records(slots, Self::bmp_held_index(meta), parts, pt@, msg@)
                &&& S::packed_item(parts) == Self::bmp_held_item(meta)
                &&& after.contains(S::parts_thread_view(parts))
                &&& after.contains(msg@.message)
                &&& forall |readable: S::FrontReadable|
                    #[trigger] S::front_readable_matches_record(slot, readable, pt@, msg@, S::packed_item(parts))
                    ==> Self::bmp_observe_done(
                        bmp_key, acc, slot, slots, *old(reader), *final(reader), before, after, FULL,
                        Some(UnifiedBmpHeld {
                            phantom: core::marker::PhantomData,
                            readable,
                            meta,
                        }),
                    )
            };

    proof fn extract_bmp_write_word(
        bmp_key: Self::BmpKey,
        tracked acc: &Self::BmpAccess,
        tracked bmp_state: Self::BmpState,
        slot: &S,
        slots: Seq<S>,
        tracked reader: &PhysicalReader,
        held: UnifiedBmpHeld<T, S, Self>,
        view: ThreadView,
    ) -> (tracked out: (AtomicPointsTo<S::MarkerWord>, Self::BmpWriteCtx))
        requires
            Self::BmpPred::inv(bmp_key, bmp_state),
            Self::bmp_held_valid(bmp_key, acc, slot, slots, *reader, held, view),
        ensures
            out.0.loc() == slot.link_location(),
            Self::bmp_write_ctx_valid(bmp_key, acc, out.1, out.0, slots, *reader);

    proof fn finish_bmp_take_poll(
        bmp_key: Self::BmpKey,
        tracked acc: &Self::BmpAccess,
        tracked ctx: Self::BmpWriteCtx,
        slots: Seq<S>,
        tracked reader: &mut PhysicalReader,
        tracked meta: Self::BmpLoanMeta,
        held: UnifiedBmpHeld<T, S, Self>,
        tracked point: AtomicPointsTo<S::MarkerWord>,
        prior_point: AtomicPointsTo<S::MarkerWord>,
        tracked vac: ViewAt<S::LinkCell>,
        clear: StoreData,
        init_view: ThreadView,
        start: ThreadView,
        after: ThreadView,
        item: T,
    ) -> (tracked bmp_state: Self::BmpState)
        requires
            Self::bmp_write_ctx_valid(bmp_key, acc, ctx, prior_point, slots, *old(reader)),
            held.meta == meta,
            Self::bmp_held_index(meta) < slots.len(),
            Self::bmp_held_valid(
                bmp_key, acc, &slots[Self::bmp_held_index(meta) as int], slots, *old(reader), held, init_view,
            ),
            item == Self::bmp_held_item(meta),
            S::link_cell_vacant(slots, Self::bmp_held_index(meta), vac.value()),
            start.contains(init_view),
            after.contains(vac.thread_view()),
            after.contains(start),
            clear.order == Ordering::Relaxed,
            store_relaxed(prior_point, point, start, after, S::link_vacancy(), clear.timestamp, clear.message_view),
        ensures
            Self::BmpPred::inv(bmp_key, bmp_state),
            Self::bmp_take_poll_done(bmp_key, acc, *old(reader), *final(reader), meta, init_view, after, item);
}

#[cfg(verus_keep_ghost)]
proof fn borrow_unified_observe_pt<'a, T, S: SpscConsumerProof<T> + BoundedMpSlotSpec<T>, W: UnifiedConsumerWindow<T, S>>(
    mode: UnifiedConsumerMode,
    slot: &S,
    slots: Seq<S>,
    spsc_shared: Option<&SpscShared<S>>,
    tracked spsc_ctx: &'a Option<SpscReadCtx<S::Record, S::Vacancy, S::MarkerWord>>,
    mp_key: W::MpKey,
    tracked mp_ctx: &'a Option<W::MpObsCtx>,
    bmp_key: W::BmpKey,
    bmp_access: Option<&W::BmpAccess>,
    tracked bmp_ctx: &'a Option<W::BmpObsCtx>,
    tracked reader: Option<&PhysicalReader>,
    rmeta_ghost: Option<crate::queues::verus::growing_spsc::GrowingReaderMeta<S::Record, S::Vacancy, S::MarkerWord>>,
    inst_ghost: Option<SpscTicketInstance>,
    mp_cursor: Option<W::MpCursor>,
    mp_share: Option<W::MpShare>,
    mp_held: Option<UnifiedMpHeld<T, S, W>>,
    before: ThreadView,
) -> (tracked pt: &'a AtomicPointsTo<S::MarkerWord>)
    requires
        match mode {
            UnifiedConsumerMode::Spsc => {
                &&& spsc_shared matches Some(sh)
                &&& spsc_ctx matches Some(ctx)
                &&& reader matches Some(r)
                &&& super::spsc_consumer::proof::spsc_read_ctx_valid(sh.spsc_key(), *ctx, *r, rmeta_ghost, inst_ghost)
                &&& 0 < slots.len()
                &&& slots.len() <= usize::MAX
                &&& slots.len() == sh.spsc_key().slots()
                &&& 0 <= spsc_front_ticket(*r)
                &&& *slot == slots[spsc_front_ticket(*r) % (slots.len() as int)]
                &&& sh.is_bounded() ==> sh.constant().window.cells[spsc_front_ticket(*r) % (slots.len() as int)] == slot.link_location()
                &&& !sh.is_bounded() ==> (rmeta_ghost matches Some(rm) && rm.life_key.cells.len() == slots.len()
                    && rm.life_key.cells[spsc_front_ticket(*r) % (slots.len() as int)] == slot.link_location())
            }
            UnifiedConsumerMode::LiveMp => {
                &&& mp_ctx matches Some(ctx)
                &&& mp_cursor matches Some(cur)
                &&& mp_share matches Some(sh)
                &&& W::mp_obs_ctx_valid(mp_key, *ctx, slot, slots, cur, sh, mp_held, before)
            }
            UnifiedConsumerMode::BoundedMp => {
                &&& bmp_access matches Some(acc)
                &&& bmp_ctx matches Some(ctx)
                &&& reader matches Some(r)
                &&& W::bmp_obs_ctx_valid(bmp_key, acc, *ctx, slot, slots, *r, before)
            }
        },
    ensures
        pt.loc() == slot.link_location(),
        mode is Spsc ==> {
            let sh = spsc_shared.unwrap();
            let ctx = spsc_ctx.unwrap();
            let r = reader.unwrap();
            let idx = (spsc_front_ticket(*r) % (slots.len() as int)) as usize;
            &&& (sh.is_bounded() ==> ctx.bounded.unwrap().0.1.0.contains_key(idx) && *pt == ctx.bounded.unwrap().0.1.0[idx].0)
            &&& (!sh.is_bounded() ==> (ctx.growing matches Some(gr) && *pt == gr.1.points[idx]))
            &&& (r@.claimed() ==> ((if sh.is_bounded() { sh.constant().claim_history } else { sh.growing_key().claim_history })(*pt) == r@.claim.unwrap().history))
        },
        mode is LiveMp ==> {
            &&& *pt == W::mp_obs_ctx_pt(mp_ctx.unwrap())
            &&& (mp_held matches Some(h) ==> {
                &&& sees_latest(*pt, before, W::mp_held_msg(h.meta).stamp)
                &&& pt.hist().get(W::mp_held_msg(h.meta).stamp)
                    == Some((W::mp_held_msg(h.meta).word, W::mp_held_msg(h.meta).message))
            })
        },
        mode is BoundedMp ==> *pt == W::bmp_obs_ctx_pt(bmp_ctx.unwrap()),
{
    match mode {
        UnifiedConsumerMode::Spsc => {
            let ghost skey = spsc_shared.unwrap().spsc_key();
            let tracked ctx = spsc_ctx.tracked_borrow();
            let tracked r = reader.tracked_unwrap();
            let ghost rem = spsc_front_ticket(*r) % (slots.len() as int);
            assert(0 <= rem < slots.len());
            let ghost idx = rem as usize;
            let tracked pt = borrow_spsc_read_point(skey, ctx, r, rmeta_ghost, inst_ghost);
            if spsc_shared.unwrap().is_bounded() {
                assert(spsc_shared.unwrap().constant().window.cells[idx as int] == slot.link_location());
            } else {
                let tracked (_, rl, _, _, _) = ctx.growing.tracked_borrow();
                rl.key.index_is_mod(rl.consumed);
                assert(rmeta_ghost.unwrap().life_key.cells[idx as int] == slot.link_location());
            }
            pt
        }
        UnifiedConsumerMode::LiveMp => W::borrow_mp_observe_pt(
            mp_key, mp_ctx.tracked_borrow(), slot, slots, mp_cursor.unwrap(), mp_share.unwrap(), mp_held, before,
        ),
        UnifiedConsumerMode::BoundedMp => W::borrow_bmp_observe_pt(
            bmp_key, bmp_access.unwrap(), bmp_ctx.tracked_borrow(), slot, slots, *reader.unwrap(), before,
        ),
    }
}

/// Sealed proof helpers combining SPSC and bounded-MP slot representations.
#[allow(
    private_bounds,
    private_interfaces,
    reason = "internal to the sealed unified consumer protocol"
)]
pub(in crate::queues) trait UnifiedConsumerProof<T>:
    SpscConsumerProof<T> + BoundedMpSlotSpec<T>
{
    /// Repacks a readable front slot back into `PublishedParts` for stationary bounded-MP give-back.
    proof fn readable_to_bmp_parts(
        slots: Seq<Self>,
        index: usize,
        tracked readable: Self::FrontReadable,
        point: AtomicPointsTo<Self::MarkerWord>,
        msg: FrontMessage<Self::MarkerWord>,
        item: T,
        tracked view: &mut ViewSeen,
    ) -> (tracked parts: Self::PublishedParts)
        requires
            !Self::spsc_needs_word_loan(),
            index < slots.len(),
            Self::front_readable_matches_record(&slots[index as int], readable, point, msg, item),
        ensures
            final(view)@.contains(old(view)@),
            final(view)@.contains(Self::parts_thread_view(parts)),
            Self::repacked_matches(slots, index, parts, item),
            Self::packed_item(parts) == item;
}

impl<T> UnifiedConsumerProof<T> for TaggedSlot<T> {
    proof fn readable_to_bmp_parts(
        slots: Seq<Self>,
        index: usize,
        tracked readable: Self::FrontReadable,
        point: AtomicPointsTo<u8>,
        msg: FrontMessage<u8>,
        item: T,
        tracked view: &mut ViewSeen,
    ) -> (tracked parts: Self::PublishedParts) {
        expose_tagged_front_readable(&slots[index as int], readable, None, point, msg, item, None, view@);
        readable_to_tagged_parts(slots, index, readable, view)
    }
}

impl<T: CompactPointer> UnifiedConsumerProof<T> for PointerSlot<T> {
    proof fn readable_to_bmp_parts(
        _slots: Seq<Self>,
        _index: usize,
        tracked _readable: Self::FrontReadable,
        _point: AtomicPointsTo<*mut u8>,
        _msg: FrontMessage<*mut u8>,
        _item: T,
        tracked _view: &mut ViewSeen,
    ) -> (tracked parts: Self::PublishedParts) {
        assert(Self::spsc_needs_word_loan());
        proof_from_false()
    }
}

/// Sealed unified 3-protocol consumer slot operations for [`TaggedSlot`] and [`PointerSlot`].
#[allow(
    private_bounds,
    private_interfaces,
    reason = "internal to the sealed unified consumer protocol"
)]
pub(in crate::queues) trait UnifiedConsumerOps<T>:
    UnifiedConsumerProof<T> + SpscConsumerOps<T> + BoundedMpSlotExec<T>
{
    /// Observes the front slot with one Acquire load across SPSC, live MP, and stationary bounded MP.
    ///
    /// # Safety
    ///
    /// The caller must hold exclusive consumer access and borrow the current head chunk's front slot.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verifier::spinoff_prover]
    unsafe fn observe_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        Ghost(mode): Ghost<UnifiedConsumerMode>,
        Tracked(spsc_inv): Tracked<&UnifiedSpscOptInv<Self>>,
        Tracked(mp_inv): Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        Tracked(bmp_inv): Tracked<&ObjectiveInvariant<W::BmpKey, W::BmpState, W::BmpPred>>,
        Tracked(spsc_shared): Tracked<Option<&SpscShared<Self>>>,
        Tracked(registry): Tracked<Option<&SpscRegistry>>,
        Tracked(bmp_access): Tracked<Option<&W::BmpAccess>>,
        Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
        Tracked(rmeta): Tracked<&mut Option<SpscReaderToken<Self>>>,
        Tracked(instance): Tracked<Option<SpscTicketInstance>>,
        Tracked(spsc_held): Tracked<Option<SpscHeldFront<T, Self>>>,
        Tracked(mp_cursor): Tracked<&mut Option<W::MpCursor>>,
        Ghost(mp_share): Ghost<Option<W::MpShare>>,
        Tracked(mp_held): Tracked<Option<UnifiedMpHeld<T, Self, W>>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
        Ghost(for_peek): Ghost<bool>,
    ) -> (out: (u8, Tracked<UnifiedObserveOut<T, Self, W>>))
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            spsc_inv.namespace() != bmp_inv.namespace(),
            mp_inv.namespace() != bmp_inv.namespace(),
            mode is BoundedMp ==> !Self::spsc_needs_word_loan(),
            match mode {
                UnifiedConsumerMode::Spsc => {
                    &&& spsc_shared matches Some(sh)
                    &&& spsc_inv.constant() == Some(sh.spsc_key())
                    &&& registry matches Some(reg)
                    &&& *old(reader) matches Some(r)
                    &&& spsc_observe_ready(
                        self, sh, reg, r, *old(rmeta), instance, spsc_held, old(view)@, slots,
                    )
                    &&& !W::mp_key_active(mp_inv.constant())
                }
                UnifiedConsumerMode::LiveMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& W::mp_key_active(mp_inv.constant())
                    &&& *old(mp_cursor) matches Some(cur)
                    &&& mp_share matches Some(sh)
                    &&& W::mp_observe_ready(mp_inv.constant(), self, slots, cur, sh, mp_held, old(view)@)
                }
                UnifiedConsumerMode::BoundedMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& !W::mp_key_active(mp_inv.constant())
                    &&& bmp_access matches Some(acc)
                    &&& W::bmp_key_active(bmp_inv.constant(), acc)
                    &&& *old(reader) matches Some(r)
                    &&& W::bmp_observe_ready(bmp_inv.constant(), acc, self, slots, r, old(view)@)
                }
            },
        ensures
            final(view)@.contains(old(view)@),
            match mode {
                UnifiedConsumerMode::Spsc => {
                    &&& *final(mp_cursor) == *old(mp_cursor)
                    &&& *final(reader) matches Some(fr)
                    &&& out.1@.spsc matches Some(so)
                    &&& out.1@.mp_held.is_none()
                    &&& out.1@.mp_link.is_none()
                    &&& out.1@.bmp_held.is_none()
                    &&& spsc_observe_done(
                        self, spsc_shared.unwrap(), registry.unwrap(),
                        old(reader).unwrap(), fr, *old(rmeta), *final(rmeta),
                        spsc_held, old(view)@, final(view)@, slots,
                        for_peek && Self::spsc_needs_word_loan(), out.0, so,
                    )
                }
                UnifiedConsumerMode::LiveMp => {
                    &&& *final(reader) == *old(reader)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(mp_cursor) matches Some(fcur)
                    &&& out.1@.spsc.is_none()
                    &&& out.1@.bmp_held.is_none()
                    &&& W::mp_observe_done(
                        mp_inv.constant(), self, slots,
                        old(mp_cursor).unwrap(), fcur, mp_share.unwrap(),
                        mp_held, old(view)@, final(view)@,
                        for_peek && Self::spsc_needs_word_loan(),
                        out.0, out.1@.mp_held, out.1@.mp_link,
                    )
                }
                UnifiedConsumerMode::BoundedMp => {
                    &&& *final(mp_cursor) == *old(mp_cursor)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(reader) matches Some(fr)
                    &&& out.1@.spsc.is_none()
                    &&& out.1@.mp_held.is_none()
                    &&& out.1@.mp_link.is_none()
                    &&& W::bmp_observe_done(
                        bmp_inv.constant(), bmp_access.unwrap(), self, slots,
                        old(reader).unwrap(), fr, old(view)@, final(view)@,
                        out.0, out.1@.bmp_held,
                    )
                }
            },
        opens_invariants [spsc_inv.namespace(), mp_inv.namespace(), bmp_inv.namespace()]
        no_unwind;

    /// Takes the claimed front item and retires its slot vacancy across all three protocols.
    ///
    /// # Safety
    ///
    /// The caller must hold exclusive consumer access and own the claimed front slot.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verifier::spinoff_prover]
    unsafe fn take_poll_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        Ghost(mode): Ghost<UnifiedConsumerMode>,
        Tracked(spsc_inv): Tracked<&UnifiedSpscOptInv<Self>>,
        Tracked(mp_inv): Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        Tracked(bmp_inv): Tracked<&ObjectiveInvariant<W::BmpKey, W::BmpState, W::BmpPred>>,
        Tracked(spsc_shared): Tracked<Option<&SpscShared<Self>>>,
        Tracked(registry): Tracked<Option<&SpscRegistry>>,
        Tracked(bmp_access): Tracked<Option<&W::BmpAccess>>,
        Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
        Tracked(rmeta): Tracked<&mut Option<SpscReaderToken<Self>>>,
        Tracked(instance): Tracked<Option<SpscTicketInstance>>,
        Tracked(spsc_held): Tracked<Option<SpscHeldFront<T, Self>>>,
        Tracked(mp_cursor): Tracked<&mut Option<W::MpCursor>>,
        Tracked(mp_held): Tracked<Option<UnifiedMpHeld<T, Self, W>>>,
        Tracked(bmp_held): Tracked<Option<UnifiedBmpHeld<T, Self, W>>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
    ) -> (out: (T, Tracked<UnifiedTakePollOut<T, Self, W>>))
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            spsc_inv.namespace() != bmp_inv.namespace(),
            mp_inv.namespace() != bmp_inv.namespace(),
            mode is BoundedMp ==> !Self::spsc_needs_word_loan(),
            match mode {
                UnifiedConsumerMode::Spsc => {
                    &&& spsc_shared matches Some(sh)
                    &&& spsc_inv.constant() == Some(sh.spsc_key())
                    &&& registry matches Some(reg)
                    &&& *old(reader) matches Some(r)
                    &&& spsc_held matches Some(hf)
                    &&& spsc_take_ready(self, sh, reg, r, *old(rmeta), instance, hf, old(view)@, slots)
                }
                UnifiedConsumerMode::LiveMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& W::mp_key_active(mp_inv.constant())
                    &&& *old(mp_cursor) matches Some(cur)
                    &&& mp_held matches Some(hf)
                    &&& W::mp_held_valid(mp_inv.constant(), self, slots, cur, hf, old(view)@, false)
                }
                UnifiedConsumerMode::BoundedMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& bmp_access matches Some(acc)
                    &&& W::bmp_key_active(bmp_inv.constant(), acc)
                    &&& *old(reader) matches Some(r)
                    &&& bmp_held matches Some(hf)
                    &&& W::bmp_held_valid(bmp_inv.constant(), acc, self, slots, r, hf, old(view)@)
                }
            },
        ensures
            final(view)@.contains(old(view)@),
            match mode {
                UnifiedConsumerMode::Spsc => {
                    &&& *final(mp_cursor) == *old(mp_cursor)
                    &&& *final(reader) matches Some(fr)
                    &&& out.1@.spsc matches Some(cl)
                    &&& out.1@.mp.is_none()
                    &&& spsc_take_poll_done(
                        spsc_shared.unwrap(), old(reader).unwrap(), fr,
                        *old(rmeta), *final(rmeta), spsc_held.unwrap(),
                        old(view)@, final(view)@, out.0, cl,
                    )
                }
                UnifiedConsumerMode::LiveMp => {
                    &&& *final(reader) == *old(reader)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(mp_cursor) matches Some(fcur)
                    &&& out.1@.spsc.is_none()
                    &&& out.1@.mp matches Some(rcpt)
                    &&& W::mp_take_poll_done(
                        mp_inv.constant(), old(mp_cursor).unwrap(), fcur,
                        mp_held.unwrap().meta, old(view)@, final(view)@, out.0, rcpt,
                    )
                }
                UnifiedConsumerMode::BoundedMp => {
                    &&& *final(mp_cursor) == *old(mp_cursor)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(reader) matches Some(fr)
                    &&& out.1@.spsc.is_none()
                    &&& out.1@.mp.is_none()
                    &&& W::bmp_take_poll_done(
                        bmp_inv.constant(), bmp_access.unwrap(),
                        old(reader).unwrap(), fr, bmp_held.unwrap().meta,
                        old(view)@, final(view)@, out.0,
                    )
                }
            },
        opens_invariants any
        no_unwind;

    /// Takes the claimed front item leaving its slot in `Taken` for `sc_transfer` (SPSC & live MP).
    ///
    /// # Safety
    ///
    /// The caller must hold exclusive consumer access and own the claimed front slot.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verifier::spinoff_prover]
    unsafe fn take_transfer_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        Ghost(mode): Ghost<UnifiedConsumerMode>,
        Tracked(spsc_inv): Tracked<&UnifiedSpscOptInv<Self>>,
        Tracked(mp_inv): Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        Tracked(spsc_shared): Tracked<Option<&SpscShared<Self>>>,
        Tracked(registry): Tracked<Option<&SpscRegistry>>,
        Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
        Tracked(rmeta): Tracked<&mut Option<SpscReaderToken<Self>>>,
        Tracked(instance): Tracked<Option<SpscTicketInstance>>,
        Tracked(spsc_held): Tracked<Option<SpscHeldFront<T, Self>>>,
        Tracked(mp_cursor): Tracked<&mut Option<W::MpCursor>>,
        Tracked(mp_held): Tracked<Option<UnifiedMpHeld<T, Self, W>>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
    ) -> (out: (T, Tracked<UnifiedTakeTransferOut<T, Self, W>>))
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            !(mode is BoundedMp),
            match mode {
                UnifiedConsumerMode::Spsc => {
                    &&& spsc_shared matches Some(sh)
                    &&& spsc_inv.constant() == Some(sh.spsc_key())
                    &&& registry matches Some(reg)
                    &&& *old(reader) matches Some(r)
                    &&& spsc_held matches Some(hf)
                    &&& spsc_take_ready(self, sh, reg, r, *old(rmeta), instance, hf, old(view)@, slots)
                }
                UnifiedConsumerMode::LiveMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& W::mp_key_active(mp_inv.constant())
                    &&& *old(mp_cursor) matches Some(cur)
                    &&& mp_held matches Some(hf)
                    &&& W::mp_held_valid(mp_inv.constant(), self, slots, cur, hf, old(view)@, false)
                }
                UnifiedConsumerMode::BoundedMp => false,
            },
        ensures
            final(view)@.contains(old(view)@),
            match mode {
                UnifiedConsumerMode::Spsc => {
                    &&& *final(mp_cursor) == *old(mp_cursor)
                    &&& *final(reader) matches Some(fr)
                    &&& out.1@.spsc matches Some(tk)
                    &&& out.1@.mp.is_none()
                    &&& spsc_take_transfer_done(
                        spsc_shared.unwrap(), registry.unwrap(), slots,
                        old(reader).unwrap(), fr, *old(rmeta), *final(rmeta),
                        spsc_held.unwrap(), old(view)@, final(view)@, out.0, tk,
                    )
                }
                UnifiedConsumerMode::LiveMp => {
                    &&& *final(reader) == *old(reader)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(mp_cursor) matches Some(fcur)
                    &&& out.1@.spsc.is_none()
                    &&& out.1@.mp matches Some(tk)
                    &&& W::mp_take_transfer_done(
                        mp_inv.constant(), slots, old(mp_cursor).unwrap(), fcur,
                        mp_held.unwrap().meta, old(view)@, final(view)@, out.0, tk,
                    )
                }
                UnifiedConsumerMode::BoundedMp => false,
            },
        opens_invariants any
        no_unwind;

    /// Republishes a rejected item back into the taken front slot (SPSC & live MP).
    ///
    /// # Safety
    ///
    /// The caller must hold exclusive consumer access and own the taken front slot.
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verifier::spinoff_prover]
    unsafe fn republish_transfer_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        value: T,
        Ghost(mode): Ghost<UnifiedConsumerMode>,
        Tracked(spsc_inv): Tracked<&UnifiedSpscOptInv<Self>>,
        Tracked(mp_inv): Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        Tracked(spsc_shared): Tracked<Option<&SpscShared<Self>>>,
        Tracked(registry): Tracked<Option<&SpscRegistry>>,
        Tracked(reader): Tracked<&mut Option<PhysicalReader>>,
        Tracked(rmeta): Tracked<&mut Option<SpscReaderToken<Self>>>,
        Tracked(instance): Tracked<Option<SpscTicketInstance>>,
        Tracked(spsc_taken): Tracked<Option<SpscTakenSlot<T, Self>>>,
        Tracked(mp_cursor): Tracked<&mut Option<W::MpCursor>>,
        Tracked(mp_taken): Tracked<Option<UnifiedMpTaken<T, Self, W>>>,
        Tracked(view): Tracked<&mut ViewSeen>,
        Ghost(slots): Ghost<Seq<Self>>,
    )
        requires
            spsc_inv.namespace() != mp_inv.namespace(),
            !(mode is BoundedMp),
            match mode {
                UnifiedConsumerMode::Spsc => {
                    &&& spsc_shared matches Some(sh)
                    &&& spsc_inv.constant() == Some(sh.spsc_key())
                    &&& registry matches Some(reg)
                    &&& *old(reader) matches Some(r)
                    &&& spsc_taken matches Some(tk)
                    &&& spsc_republish_ready(
                        self, value, sh, reg, r, *old(rmeta), instance, tk, old(view)@, slots,
                    )
                }
                UnifiedConsumerMode::LiveMp => {
                    &&& spsc_inv.constant().is_none()
                    &&& W::mp_key_active(mp_inv.constant())
                    &&& *old(mp_cursor) matches Some(cur)
                    &&& mp_taken matches Some(tk)
                    &&& W::mp_republish_ready(mp_inv.constant(), self, slots, cur, tk, value, old(view)@)
                }
                UnifiedConsumerMode::BoundedMp => false,
            },
        ensures
            final(view)@.contains(old(view)@),
            match mode {
                UnifiedConsumerMode::Spsc => {
                    &&& *final(mp_cursor) == *old(mp_cursor)
                    &&& *final(reader) matches Some(fr)
                    &&& spsc_republish_done::<T, Self>(
                        spsc_shared.unwrap(), old(reader).unwrap(), fr,
                        *old(rmeta), *final(rmeta), old(view)@, final(view)@,
                    )
                }
                UnifiedConsumerMode::LiveMp => {
                    &&& *final(reader) == *old(reader)
                    &&& *final(rmeta) == *old(rmeta)
                    &&& *final(mp_cursor) matches Some(fcur)
                    &&& W::mp_republish_done(
                        mp_inv.constant(), old(mp_cursor).unwrap(), fcur, old(view)@, final(view)@,
                    )
                }
                UnifiedConsumerMode::BoundedMp => false,
            },
        opens_invariants any
        no_unwind;
}

} // verus!

#[verus_verify]
impl<T> UnifiedConsumerOps<T> for TaggedSlot<T> {
    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn observe_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        _mode: Ghost<UnifiedConsumerMode>,
        _spsc_inv: Tracked<&UnifiedSpscOptInv<Self>>,
        _mp_inv: Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        _bmp_inv: Tracked<&ObjectiveInvariant<W::BmpKey, W::BmpState, W::BmpPred>>,
        _spsc_shared: Tracked<Option<&SpscShared<Self>>>,
        _registry: Tracked<Option<&SpscRegistry>>,
        _bmp_access: Tracked<Option<&W::BmpAccess>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _spsc_held: Tracked<Option<SpscHeldFront<T, Self>>>,
        _mp_cursor: Tracked<&mut Option<W::MpCursor>>,
        _mp_share: Ghost<Option<W::MpShare>>,
        _mp_held: Tracked<Option<UnifiedMpHeld<T, Self, W>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
        _for_peek: Ghost<bool>,
    ) -> (u8, Tracked<UnifiedObserveOut<T, Self, W>>) {
        proof_decl! {
            let ghost mode = _mode@;
            let tracked spsc_inv = _spsc_inv.get();
            let tracked mp_inv = _mp_inv.get();
            let tracked bmp_inv = _bmp_inv.get();
            let tracked spsc_shared = _spsc_shared.get();
            let tracked registry = _registry.get();
            let tracked bmp_access = _bmp_access.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked spsc_held = _spsc_held.get();
            let tracked mp_cursor = _mp_cursor.get();
            let ghost mp_share = _mp_share@;
            let tracked mp_held = _mp_held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            let ghost for_peek = _for_peek@;
            expose_tagged_spsc_spec::<T>(slots);
            expose_tagged_link_constants::<T>(LINK);
            expose_tagged_link_words(self, LINK);
            self.bounded_word_is_tag();
            let ghost mp_held_spec = mp_held;
            let tracked (spsc_held_opt, wl_opt) = if spsc_held.is_some() {
                let tracked SpscHeldFront { phantom: _, front, word_loan } = spsc_held.tracked_unwrap();
                (Some(front), word_loan)
            } else {
                (None, None)
            };
            let tracked (mp_held_readable, mp_held_meta) = if mp_held.is_some() {
                let tracked UnifiedMpHeld { phantom: _, readable, word_loan: _, meta } = mp_held.tracked_unwrap();
                (Some(readable), Some(meta))
            } else {
                (None, None)
            };
            let ghost inst_ghost = instance;
            let ghost rmeta_ghost = if rmeta.is_some() { Some(rmeta.unwrap()@) } else { None };
            if mode is Spsc {
                if let Some(hf) = &spsc_held_opt {
                    tagged_parked_front_facts(slots, registry.unwrap().id(), reader.unwrap()@.claim.unwrap(), view@, *hf);
                }
            }
            let tracked mut out_obs;
        }
        let state;
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    open_atomic_invariant!(bmp_inv.inner() => bmp_state => {
                        let ghost before = view@;
                        let tracked mut mp_slot = Some(mp_state);
                        let tracked mut bmp_slot = Some(bmp_state);
                        let tracked mut spsc_ctx = None;
                        let tracked mut mp_ctx = None;
                        let tracked mut bmp_ctx = None;
                        proof {
                            match mode {
                                UnifiedConsumerMode::Spsc => {
                                    let ghost skey = spsc_shared.unwrap().spsc_key();
                                    let tracked s = spsc;
                                    spsc = (None, None);
                                    spsc_ctx = Some(open_spsc_read(
                                        skey, s, reader.tracked_borrow_mut(),
                                        match &*rmeta { Some(rm) => Some(rm), None => None },
                                        instance, wl_opt, Self::spsc_claim_history(),
                                    ));
                                    let ghost rem = spsc_front_ticket(reader.unwrap()) % (slots.len() as int);
                                    assert(0 <= rem < slots.len());
                                    if spsc_shared.unwrap().is_bounded() {
                                        assert(Self::spsc_bounded_key_typed(spsc_shared.unwrap().constant(), slots));
                                        assert(spsc_shared.unwrap().constant().window.cells[rem] == self.bounded_word());
                                        assert(spsc_shared.unwrap().constant().window.cells[rem] == self.link_location());
                                    } else {
                                        assert(rmeta_ghost == Some(rmeta.unwrap()@));
                                        assert(rmeta_ghost.unwrap().life_key.cells[rem] == self.link_location());
                                    }
                                }
                                UnifiedConsumerMode::LiveMp => {
                                    let tracked ms = mp_slot.tracked_take();
                                    mp_ctx = Some(W::open_mp_observe(
                                        mp_inv.constant(), ms, self, slots,
                                        mp_cursor.tracked_borrow(), mp_share.unwrap(), mp_held_spec, before,
                                    ));
                                }
                                UnifiedConsumerMode::BoundedMp => {
                                    let tracked bs = bmp_slot.tracked_take();
                                    bmp_ctx = Some(W::open_bmp_observe(
                                        bmp_inv.constant(), bmp_access.tracked_unwrap(), bs,
                                        self, slots, reader.tracked_borrow(), before,
                                    ));
                                }
                            }
                        }
                        let tracked point = borrow_unified_observe_pt::<T, Self, W>(
                            mode, self, slots, spsc_shared, &spsc_ctx,
                            mp_inv.constant(), &mp_ctx,
                            bmp_inv.constant(), bmp_access, &bmp_ctx,
                            match &*reader { Some(r) => Some(r), None => None },
                            rmeta_ghost, inst_ghost, *mp_cursor, mp_share, mp_held_spec, before,
                        );
                        let (raw, Ghost(read)) = self.state.atomic.load(
                            Ordering::Acquire, Tracked(&mut *view), Tracked(point),
                        );
                        state = raw;
                        proof {
                            let ghost pt_val = *point;
                            expose_tagged_link_constants::<T>(raw);
                            match mode {
                                UnifiedConsumerMode::Spsc => {
                                    let tracked sh = spsc_shared.tracked_unwrap();
                                    let tracked reg = registry.tracked_unwrap();
                                    let tracked r = reader.tracked_borrow_mut();
                                    let ghost ticket = spsc_front_ticket(*r);
                                    let ghost idx = (ticket % (slots.len() as int)) as usize;
                                    let tracked ctx = spsc_ctx.tracked_unwrap();
                                    let tracked (next_spsc, obs) = if ctx.bounded.is_some() {
                                        finish_tagged_observe_bounded(
                                            self, sh, reg, slots, idx, ticket, raw, read, before, *view,
                                            ctx.bounded.tracked_unwrap(), pt_val, r, spsc_held_opt,
                                        )
                                    } else {
                                        let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) =
                                            ctx.growing.tracked_unwrap();
                                        let tracked rm = rmeta.tracked_borrow_mut();
                                        finish_tagged_observe_growing(
                                            self, sh, reg, slots, idx, ticket, raw, read, before, *view,
                                            parts, rl, rl_reader, before_rl_parts@, before_rl@, r, rm, spsc_held_opt,
                                        )
                                    };
                                    spsc = next_spsc;
                                    out_obs = UnifiedObserveOut {
                                        spsc: Some(obs), mp_held: None, mp_link: None, bmp_held: None,
                                    };
                                }
                                UnifiedConsumerMode::LiveMp => {
                                    let tracked (next_mp, step) = W::finish_mp_observe(
                                        mp_inv.constant(), mp_ctx.tracked_unwrap(), self, slots,
                                        mp_cursor.tracked_borrow_mut(), mp_share.unwrap(),
                                        mp_held_meta, mp_held_spec, pt_val, raw, read, before, *view, for_peek,
                                    );
                                    mp_slot = Some(next_mp);
                                    if step.reobserved.is_some() {
                                        let tracked (meta, wl) = step.reobserved.tracked_unwrap();
                                        let tracked readable = mp_held_readable.tracked_unwrap();
                                        assert(raw == FULL);
                                        out_obs = UnifiedObserveOut {
                                            spsc: None,
                                            mp_held: Some(UnifiedMpHeld {
                                                phantom: core::marker::PhantomData, readable, word_loan: wl, meta,
                                            }),
                                            mp_link: None,
                                            bmp_held: None,
                                        };
                                    } else if step.lent.is_some() {
                                        let tracked (rec, Ghost(pt), Ghost(msg), meta, wl) = step.lent.tracked_unwrap();
                                        let ghost idx = W::mp_held_index(meta);
                                        let tracked pub_val = PublishedValue::unpack_recorded(slots, idx, rec, pt, msg);
                                        let tracked readable = pub_val.access_recorded(self, pt, *view);
                                        returned::expose_tagged_item(rec);
                                        expose_tagged_front_readable(self, readable, Some(rec), pt, msg, Self::item(rec), wl, view@);
                                        assert(Self::front_readable_matches_record(self, readable, pt, msg, Self::item(rec)));
                                        assert(Self::front_readable_from_record(self, readable, rec));
                                        assert(raw == FULL);
                                        out_obs = UnifiedObserveOut {
                                            spsc: None,
                                            mp_held: Some(UnifiedMpHeld {
                                                phantom: core::marker::PhantomData, readable, word_loan: wl, meta,
                                            }),
                                            mp_link: None,
                                            bmp_held: None,
                                        };
                                    } else if step.link.is_some() {
                                        assert(raw == LINK);
                                        out_obs = UnifiedObserveOut {
                                            spsc: None, mp_held: None, mp_link: step.link, bmp_held: None,
                                        };
                                    } else {
                                        assert(raw == EMPTY);
                                        out_obs = UnifiedObserveOut {
                                            spsc: None, mp_held: None, mp_link: None, bmp_held: None,
                                        };
                                    }
                                }
                                UnifiedConsumerMode::BoundedMp => {
                                    let tracked (next_bmp, lent_opt) = W::finish_bmp_observe(
                                        bmp_inv.constant(), bmp_access.tracked_unwrap(), bmp_ctx.tracked_unwrap(),
                                        self, slots, reader.tracked_borrow_mut(), pt_val, raw, read, before, view@,
                                    );
                                    bmp_slot = Some(next_bmp);
                                    if lent_opt.is_some() {
                                        let tracked (parts, Ghost(pt), Ghost(msg), meta) = lent_opt.tracked_unwrap();
                                        let ghost idx = W::bmp_held_index(meta);
                                        let tracked readable = tagged_parts_to_readable(slots, idx, parts, pt, msg, *view);
                                        expose_tagged_front_readable(self, readable, None, pt, msg, Self::packed_item(parts), None, view@);
                                        assert(Self::front_readable_matches_record(
                                            self, readable, pt, msg, Self::packed_item(parts),
                                        ));
                                        assert(raw == FULL);
                                        out_obs = UnifiedObserveOut {
                                            spsc: None,
                                            mp_held: None,
                                            mp_link: None,
                                            bmp_held: Some(UnifiedBmpHeld {
                                                phantom: core::marker::PhantomData, readable, meta,
                                            }),
                                        };
                                    } else {
                                        assert(raw == EMPTY);
                                        out_obs = UnifiedObserveOut {
                                            spsc: None, mp_held: None, mp_link: None, bmp_held: None,
                                        };
                                    }
                                }
                            }
                            mp_state = mp_slot.tracked_unwrap();
                            bmp_state = bmp_slot.tracked_unwrap();
                        }
                    });
                });
            });
            (state, Tracked(out_obs))
        }}
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn take_poll_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        _mode: Ghost<UnifiedConsumerMode>,
        _spsc_inv: Tracked<&UnifiedSpscOptInv<Self>>,
        _mp_inv: Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        _bmp_inv: Tracked<&ObjectiveInvariant<W::BmpKey, W::BmpState, W::BmpPred>>,
        _spsc_shared: Tracked<Option<&SpscShared<Self>>>,
        _registry: Tracked<Option<&SpscRegistry>>,
        _bmp_access: Tracked<Option<&W::BmpAccess>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _spsc_held: Tracked<Option<SpscHeldFront<T, Self>>>,
        _mp_cursor: Tracked<&mut Option<W::MpCursor>>,
        _mp_held: Tracked<Option<UnifiedMpHeld<T, Self, W>>>,
        _bmp_held: Tracked<Option<UnifiedBmpHeld<T, Self, W>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (T, Tracked<UnifiedTakePollOut<T, Self, W>>) {
        proof_decl! {
            let ghost mode = _mode@;
            let tracked spsc_inv = _spsc_inv.get();
            let tracked mp_inv = _mp_inv.get();
            let tracked bmp_inv = _bmp_inv.get();
            let tracked spsc_shared = _spsc_shared.get();
            let tracked registry = _registry.get();
            let tracked bmp_access = _bmp_access.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked spsc_held = _spsc_held.get();
            let tracked mp_cursor = _mp_cursor.get();
            let tracked mp_held = _mp_held.get();
            let tracked bmp_held = _bmp_held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_tagged_spsc_spec::<T>(slots);
            expose_tagged_link_constants::<T>(EMPTY);
            expose_tagged_link_words(self, EMPTY);
            self.bounded_word_is_tag();
            let ghost init_view = view@;
            let ghost mp_held_spec = mp_held;
            let ghost bmp_held_spec = bmp_held;
            let tracked inst_retire = match &instance { Some(i) => Some(i.clone()), None => None };
            let tracked mut spsc_claim_opt = None;
            let ghost mut spsc_meta = (0usize, 0nat, init_view, arbitrary::<AtomicPointsTo<u8>>());
            let tracked mut mp_meta_opt = None;
            let tracked mut bmp_meta_opt = None;
            let tracked mut perm = match mode {
                UnifiedConsumerMode::Spsc => {
                    let tracked hf = spsc_held.tracked_unwrap();
                    tagged_parked_front_facts(
                        slots, registry.unwrap().id(), reader.unwrap()@.claim.unwrap(), init_view, hf.front,
                    );
                    hf.front.readable.expose_matches_slot(self, hf.front.point);
                    returned::expose_tagged_item(hf.front.claim.record().payload);
                    spsc_meta = (hf.front.index, hf.front.message.stamp, hf.front.seen, hf.front.point);
                    let tracked SpscHeldFront { phantom: _, front, word_loan: _ } = hf;
                    let tracked ParkedFrontEntry { readable, claim, .. } = front;
                    spsc_claim_opt = Some(claim);
                    readable.into_value(self)
                }
                UnifiedConsumerMode::LiveMp => {
                    let tracked hf = mp_held.tracked_unwrap();
                    W::mp_held_facts(mp_inv.constant(), self, slots, mp_cursor.unwrap(), hf, init_view, false);
                    let tracked UnifiedMpHeld { phantom: _, readable, word_loan: _, meta } = hf;
                    expose_tagged_front_readable(
                        self, readable, None, W::mp_held_point(meta), W::mp_held_msg(meta), W::mp_held_item(meta), None, init_view,
                    );
                    mp_meta_opt = Some(meta);
                    readable.into_value(self)
                }
                UnifiedConsumerMode::BoundedMp => {
                    let tracked hf = bmp_held.tracked_unwrap();
                    W::bmp_held_facts(
                        bmp_inv.constant(), bmp_access.unwrap(), self, slots, reader.unwrap(), hf, init_view,
                    );
                    let tracked UnifiedBmpHeld { phantom: _, readable, meta } = hf;
                    expose_tagged_front_readable(
                        self, readable, None, W::bmp_held_point(meta), W::bmp_held_msg(meta), W::bmp_held_item(meta), None, init_view,
                    );
                    bmp_meta_opt = Some(meta);
                    readable.into_value(self)
                }
            };
        }
        let item = {
            proof_with! { Tracked(&mut perm) }
            self.value.take()
        };
        proof_decl! {
            let tracked (vac, taken_view) = ViewAt::new_incl(perm, *view);
            *view = taken_view;
            let ghost start = view@;
            let tracked mut out_poll;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    open_atomic_invariant!(bmp_inv.inner() => bmp_state => {
                        let tracked mut mp_slot = Some(mp_state);
                        let tracked mut bmp_slot = Some(bmp_state);
                        let tracked mut spsc_ctx = None;
                        let tracked mut mp_ctx = None;
                        let tracked mut bmp_ctx = None;
                        let tracked mut point: AtomicPointsTo<u8>;
                        proof {
                            match mode {
                                UnifiedConsumerMode::Spsc => {
                                    let ghost skey = spsc_shared.unwrap().spsc_key();
                                    let tracked s = spsc;
                                    spsc = (None, None);
                                    let tracked (pt, ctx) = extract_spsc_front_word(
                                        skey, s, reader.tracked_borrow(),
                                        match &*rmeta { Some(rm) => Some(rm), None => None },
                                        instance,
                                    );
                                    point = pt;
                                    spsc_ctx = Some(ctx);
                                }
                                UnifiedConsumerMode::LiveMp => {
                                    let tracked ms = mp_slot.tracked_take();
                                    let tracked (pt, ctx) = W::extract_mp_write_word(
                                        mp_inv.constant(), ms, slots, mp_cursor.tracked_borrow(),
                                        false, mp_held_spec, None, self, init_view,
                                    );
                                    point = pt;
                                    mp_ctx = Some(ctx);
                                }
                                UnifiedConsumerMode::BoundedMp => {
                                    let tracked bs = bmp_slot.tracked_take();
                                    let tracked (pt, ctx) = W::extract_bmp_write_word(
                                        bmp_inv.constant(), bmp_access.tracked_unwrap(), bs,
                                        self, slots, reader.tracked_borrow(), bmp_held_spec.unwrap(), init_view,
                                    );
                                    point = pt;
                                    bmp_ctx = Some(ctx);
                                }
                            }
                        }
                        let ghost prior_pt = point;
                        let Ghost(clear) = self.state.atomic.store(
                            EMPTY, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut point),
                        );
                        proof {
                            ThreadView::contains_trans(view@, start, vac.thread_view());
                            ThreadView::contains_trans(view@, start, init_view);
                            match mode {
                                UnifiedConsumerMode::Spsc => {
                                    let ghost skey = spsc_shared.unwrap().spsc_key();
                                    let tracked r = reader.tracked_borrow_mut();
                                    ThreadView::contains_trans(start, init_view, r@.seen);
                                    ThreadView::contains_trans(start, init_view, spsc_meta.2);
                                    match_tagged_vacancy(slots, spsc_meta.0, vac, view@);
                                    spsc = close_spsc_take_poll(
                                        skey, spsc_ctx.tracked_unwrap(), point, vac, clear, start, view@,
                                        spsc_meta.1, spsc_meta.2, spsc_meta.3, r, rmeta, inst_retire,
                                    );
                                    out_poll = UnifiedTakePollOut { spsc: spsc_claim_opt, mp: None };
                                }
                                UnifiedConsumerMode::LiveMp => {
                                    let tracked meta = mp_meta_opt.tracked_unwrap();
                                    let ghost idx = W::mp_held_index(meta);
                                    ThreadView::contains_trans(start, init_view, W::mp_held_seen(meta));
                                    match_tagged_vacancy(slots, idx, vac, view@);
                                    let tracked (next_mp, rcpt) = W::finish_mp_take_poll(
                                        mp_inv.constant(), mp_ctx.tracked_unwrap(), slots,
                                        mp_cursor.tracked_borrow_mut(), meta, mp_held_spec.unwrap(),
                                        point, prior_pt, vac, clear, init_view, start, view@, item,
                                    );
                                    mp_slot = Some(next_mp);
                                    out_poll = UnifiedTakePollOut { spsc: None, mp: Some(rcpt) };
                                }
                                UnifiedConsumerMode::BoundedMp => {
                                    let tracked meta = bmp_meta_opt.tracked_unwrap();
                                    let ghost idx = W::bmp_held_index(meta);
                                    TaggedSlot::<T>::match_chunk_cell_vacant(slots, idx, vac.value());
                                    bmp_slot = Some(W::finish_bmp_take_poll(
                                        bmp_inv.constant(), bmp_access.tracked_unwrap(), bmp_ctx.tracked_unwrap(),
                                        slots, reader.tracked_borrow_mut(), meta, bmp_held_spec.unwrap(),
                                        point, prior_pt, vac, clear, init_view, start, view@, item,
                                    ));
                                    out_poll = UnifiedTakePollOut { spsc: None, mp: None };
                                }
                            }
                            mp_state = mp_slot.tracked_unwrap();
                            bmp_state = bmp_slot.tracked_unwrap();
                        }
                    });
                });
            });
            (item, Tracked(out_poll))
        }}
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn take_transfer_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        _mode: Ghost<UnifiedConsumerMode>,
        _spsc_inv: Tracked<&UnifiedSpscOptInv<Self>>,
        _mp_inv: Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        _spsc_shared: Tracked<Option<&SpscShared<Self>>>,
        _registry: Tracked<Option<&SpscRegistry>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _spsc_held: Tracked<Option<SpscHeldFront<T, Self>>>,
        _mp_cursor: Tracked<&mut Option<W::MpCursor>>,
        _mp_held: Tracked<Option<UnifiedMpHeld<T, Self, W>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (T, Tracked<UnifiedTakeTransferOut<T, Self, W>>) {
        proof_decl! {
            let ghost mode = _mode@;
            let tracked spsc_inv = _spsc_inv.get();
            let tracked mp_inv = _mp_inv.get();
            let tracked spsc_shared = _spsc_shared.get();
            let tracked registry = _registry.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked spsc_held = _spsc_held.get();
            let tracked mp_cursor = _mp_cursor.get();
            let tracked mp_held = _mp_held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_tagged_spsc_spec::<T>(slots);
            expose_tagged_link_constants::<T>(EMPTY);
            expose_tagged_link_words(self, EMPTY);
            self.bounded_word_is_tag();
            let ghost init_view = view@;
            let ghost mp_held_spec = mp_held;
            let tracked mut spsc_claim_opt = None;
            let ghost mut spsc_meta = (0int, 0usize, 0nat, init_view, arbitrary::<AtomicPointsTo<u8>>());
            let tracked mut mp_meta_opt = None;
            let tracked mut perm = if mode is Spsc {
                let tracked hf = spsc_held.tracked_unwrap();
                tagged_parked_front_facts(
                    slots, registry.unwrap().id(), reader.unwrap()@.claim.unwrap(), init_view, hf.front,
                );
                hf.front.readable.expose_matches_slot(self, hf.front.point);
                returned::expose_tagged_item(hf.front.claim.record().payload);
                spsc_meta = (hf.front.ticket, hf.front.index, hf.front.message.stamp, hf.front.seen, hf.front.point);
                let tracked SpscHeldFront { phantom: _, front, word_loan: _ } = hf;
                let tracked ParkedFrontEntry { readable, claim, .. } = front;
                ThreadView::contains_trans(init_view, front.seen, front.message.message);
                ThreadView::contains_trans(init_view, front.message.message, claim.record().message.message);
                claim.ready_later(front.message.message, init_view);
                spsc_claim_opt = Some(claim);
                readable.into_value(self)
            } else {
                let tracked hf = mp_held.tracked_unwrap();
                W::mp_held_facts(mp_inv.constant(), self, slots, mp_cursor.unwrap(), hf, init_view, false);
                let tracked UnifiedMpHeld { phantom: _, readable, word_loan: _, meta } = hf;
                expose_tagged_front_readable(
                    self, readable, None, W::mp_held_point(meta), W::mp_held_msg(meta), W::mp_held_item(meta), None, init_view,
                );
                mp_meta_opt = Some(meta);
                readable.into_value(self)
            };
        }
        let item = {
            proof_with! { Tracked(&mut perm) }
            self.value.take()
        };
        proof_decl! {
            let tracked (vac, taken_view) = ViewAt::new_incl(perm, *view);
            *view = taken_view;
            let ghost start = view@;
            let tracked mut out_taken;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    let tracked mut mp_slot = Some(mp_state);
                    let tracked mut spsc_ctx = None;
                    let tracked mut mp_ctx = None;
                    let tracked mut point: AtomicPointsTo<u8>;
                    proof {
                        if mode is Spsc {
                            let ghost skey = spsc_shared.unwrap().spsc_key();
                            let tracked s = spsc;
                            spsc = (None, None);
                            let tracked (pt, ctx) = extract_spsc_front_word(
                                skey, s, reader.tracked_borrow(),
                                match &*rmeta { Some(rm) => Some(rm), None => None },
                                instance,
                            );
                            point = pt;
                            spsc_ctx = Some(ctx);
                        } else {
                            let tracked ms = mp_slot.tracked_take();
                            let tracked (pt, ctx) = W::extract_mp_write_word(
                                mp_inv.constant(), ms, slots, mp_cursor.tracked_borrow(),
                                false, mp_held_spec, None, self, init_view,
                            );
                            point = pt;
                            mp_ctx = Some(ctx);
                        }
                    }
                    let ghost prior_pt = point;
                    let Ghost(clear) = self.state.atomic.store(
                        EMPTY, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut point),
                    );
                    proof {
                        ThreadView::contains_trans(view@, start, vac.thread_view());
                        ThreadView::contains_trans(view@, start, init_view);
                        if mode is Spsc {
                            let ghost skey = spsc_shared.unwrap().spsc_key();
                            let tracked r = reader.tracked_borrow_mut();
                            ThreadView::contains_trans(start, init_view, r@.seen);
                            ThreadView::contains_trans(start, init_view, spsc_meta.3);
                            match_tagged_vacancy(slots, spsc_meta.1, vac, view@);
                            let tracked (next_spsc, out_vac) = close_spsc_take_transfer(
                                skey, spsc_ctx.tracked_unwrap(), point, vac, clear, start, view@,
                                spsc_meta.2, spsc_meta.3, spsc_meta.4, r, rmeta,
                            );
                            spsc = next_spsc;
                            let tracked claim = spsc_claim_opt.tracked_borrow();
                            ThreadView::contains_trans(view@, init_view, claim.record().message.message);
                            claim.ready_later(init_view, view@);
                            out_taken = UnifiedTakeTransferOut {
                                spsc: Some(SpscTakenSlot {
                                    phantom: core::marker::PhantomData,
                                    vacancy: out_vac,
                                    claim: spsc_claim_opt.tracked_unwrap(),
                                    ticket: spsc_meta.0,
                                    index: spsc_meta.1,
                                    empty_stamp: clear.timestamp,
                                    seen: view@,
                                }),
                                mp: None,
                            };
                        } else {
                            let tracked meta = mp_meta_opt.tracked_unwrap();
                            let ghost idx = W::mp_held_index(meta);
                            ThreadView::contains_trans(start, init_view, W::mp_held_seen(meta));
                            match_tagged_vacancy(slots, idx, vac, view@);
                            let tracked (next_mp, tk) = W::finish_mp_take_transfer(
                                mp_inv.constant(), mp_ctx.tracked_unwrap(), slots,
                                mp_cursor.tracked_borrow_mut(), meta, mp_held_spec.unwrap(),
                                point, prior_pt, vac, clear, init_view, start, view@, item,
                            );
                            mp_slot = Some(next_mp);
                            out_taken = UnifiedTakeTransferOut { spsc: None, mp: Some(tk) };
                        }
                        mp_state = mp_slot.tracked_unwrap();
                    }
                });
            });
            (item, Tracked(out_taken))
        }}
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn republish_transfer_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        value: T,
        _mode: Ghost<UnifiedConsumerMode>,
        _spsc_inv: Tracked<&UnifiedSpscOptInv<Self>>,
        _mp_inv: Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        _spsc_shared: Tracked<Option<&SpscShared<Self>>>,
        _registry: Tracked<Option<&SpscRegistry>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _spsc_taken: Tracked<Option<SpscTakenSlot<T, Self>>>,
        _mp_cursor: Tracked<&mut Option<W::MpCursor>>,
        _mp_taken: Tracked<Option<UnifiedMpTaken<T, Self, W>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) {
        proof_decl! {
            let ghost mode = _mode@;
            let tracked spsc_inv = _spsc_inv.get();
            let tracked mp_inv = _mp_inv.get();
            let tracked spsc_shared = _spsc_shared.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked spsc_taken = _spsc_taken.get();
            let tracked mp_cursor = _mp_cursor.get();
            let tracked mp_taken = _mp_taken.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_tagged_spsc_spec::<T>(slots);
            expose_tagged_link_constants::<T>(FULL);
            expose_tagged_link_words(self, FULL);
            self.bounded_word_is_tag();
            let ghost init_view = view@;
            let ghost mp_taken_spec = if mp_taken.is_some() { Some((mp_taken.unwrap(), value)) } else { None };
            let ghost idx: usize;
            let tracked mut spsc_claim_opt = None;
            let tracked mut mp_meta_opt = None;
            let tracked mut perm = if mode is Spsc {
                let tracked tk = spsc_taken.tracked_unwrap();
                idx = tk.index;
                let tracked SpscTakenSlot { vacancy, claim, .. } = tk;
                spsc_claim_opt = Some(claim);
                take_tagged_vacancy(slots, idx, vacancy, tk.seen, *view)
            } else {
                let tracked tk = mp_taken.tracked_unwrap();
                W::mp_taken_facts(mp_inv.constant(), self, slots, mp_cursor.unwrap(), tk, value, init_view);
                idx = W::mp_taken_index(tk.meta);
                let ghost tk_seen = W::mp_taken_seen(tk.meta);
                let tracked UnifiedMpTaken { phantom: _, vacancy, meta } = tk;
                mp_meta_opt = Some(meta);
                take_tagged_vacancy(slots, idx, vacancy, tk_seen, *view)
            };
        }
        {
            proof_with! { Tracked(&mut perm) }
            self.value.put(value);
        }
        proof_decl! {
            let tracked (staged, initialized) = ViewAt::new_incl(perm, *view);
            *view = initialized;
            let ghost start = view@;
        }
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    let tracked mut mp_slot = Some(mp_state);
                    let tracked mut spsc_ctx = None;
                    let tracked mut mp_ctx = None;
                    let tracked mut point: AtomicPointsTo<u8>;
                    proof {
                        if mode is Spsc {
                            let ghost skey = spsc_shared.unwrap().spsc_key();
                            let tracked s = spsc;
                            spsc = (None, None);
                            let tracked (pt, ctx) = extract_spsc_front_word(
                                skey, s, reader.tracked_borrow(),
                                match &*rmeta { Some(rm) => Some(rm), None => None },
                                instance,
                            );
                            point = pt;
                            spsc_ctx = Some(ctx);
                        } else {
                            let tracked ms = mp_slot.tracked_take();
                            let tracked (pt, ctx) = W::extract_mp_write_word(
                                mp_inv.constant(), ms, slots, mp_cursor.tracked_borrow(),
                                true, None, mp_taken_spec, self, init_view,
                            );
                            point = pt;
                            mp_ctx = Some(ctx);
                        }
                    }
                    let ghost prior_pt = point;
                    let Tracked(seal) = self.state.publish_tag(Tracked(&mut point), Tracked(&mut *view));
                    proof {
                        let ghost release = seal.receipt();
                        let tracked published = PublishedValue::from_tag_release(self, point, staged, seal);
                        let tracked right_rec = published.pack_recorded(slots, idx, point);
                        returned::expose_tagged_item(right_rec);
                        ThreadView::contains_trans(view@, start, init_view);
                        if mode is Spsc {
                            let tracked claim = spsc_claim_opt.tracked_unwrap();
                            ThreadView::contains_trans(start, init_view, claim.record().message.message);
                            claim.ready_later(init_view, start);
                            returned::expose_tagged_item(claim.record().payload);
                            Self::spsc_same_item_eq(claim.record().payload, right_rec);
                            let tracked r = reader.tracked_borrow_mut();
                            ThreadView::contains_trans(start, init_view, r@.seen);
                            let tracked ctx = spsc_ctx.tracked_unwrap();
                            if ctx.bounded.is_some() {
                                let tracked (bctx, prior_point) = ctx.bounded.tracked_unwrap();
                                let ghost bkey = spsc_shared.unwrap().constant();
                                spsc = bounded_republish_front_ctx(
                                    bkey, bctx, point, prior_point@, right_rec, claim, FULL, release, start, view@, r,
                                );
                            } else {
                                let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) =
                                    ctx.growing.tracked_unwrap();
                                let ghost gkey = spsc_shared.unwrap().growing_key();
                                let tracked rm = rmeta.tracked_borrow_mut();
                                before_rl@.key.index_is_mod(before_rl@.consumed);
                                let tracked next_parts = growing_republish_front(
                                    gkey, parts, rl, rl_reader, before_rl_parts@, before_rl@,
                                    right_rec, claim, point, FULL, release, start, view@, r, rm,
                                );
                                spsc = spsc_growing(gkey, next_parts);
                            }
                        } else {
                            let tracked meta = mp_meta_opt.tracked_unwrap();
                            ThreadView::contains_trans(start, init_view, W::mp_taken_seen(meta));
                            mp_slot = Some(W::finish_mp_republish(
                                mp_inv.constant(), mp_ctx.tracked_unwrap(), slots,
                                mp_cursor.tracked_borrow_mut(), meta, mp_taken_spec.unwrap().0,
                                right_rec, point, prior_pt, FULL, release, init_view, start, view@, value,
                            ));
                        }
                        mp_state = mp_slot.tracked_unwrap();
                    }
                });
            });
        }}
    }
}

#[verus_verify]
impl<T: CompactPointer> UnifiedConsumerOps<T> for PointerSlot<T> {
    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn observe_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        _mode: Ghost<UnifiedConsumerMode>,
        _spsc_inv: Tracked<&UnifiedSpscOptInv<Self>>,
        _mp_inv: Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        _bmp_inv: Tracked<&ObjectiveInvariant<W::BmpKey, W::BmpState, W::BmpPred>>,
        _spsc_shared: Tracked<Option<&SpscShared<Self>>>,
        _registry: Tracked<Option<&SpscRegistry>>,
        _bmp_access: Tracked<Option<&W::BmpAccess>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _spsc_held: Tracked<Option<SpscHeldFront<T, Self>>>,
        _mp_cursor: Tracked<&mut Option<W::MpCursor>>,
        _mp_share: Ghost<Option<W::MpShare>>,
        _mp_held: Tracked<Option<UnifiedMpHeld<T, Self, W>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
        _for_peek: Ghost<bool>,
    ) -> (u8, Tracked<UnifiedObserveOut<T, Self, W>>) {
        proof_decl! {
            let ghost mode = _mode@;
            let tracked spsc_inv = _spsc_inv.get();
            let tracked mp_inv = _mp_inv.get();
            let tracked bmp_inv = _bmp_inv.get();
            let tracked spsc_shared = _spsc_shared.get();
            let tracked registry = _registry.get();
            let tracked bmp_access = _bmp_access.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked spsc_held = _spsc_held.get();
            let tracked mp_cursor = _mp_cursor.get();
            let ghost mp_share = _mp_share@;
            let tracked mp_held = _mp_held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            let ghost for_peek = _for_peek@;
            expose_compact_spsc_spec::<T>(slots);
            expose_compact_link_constants::<T>(Self::spsc_link_word());
            expose_compact_link_words(self, Self::spsc_link_word());
            self.bounded_word_is_tag();
            assert(!(mode is BoundedMp));
            let ghost mp_held_spec = mp_held;
            let tracked (spsc_held_opt, wl_opt) = if spsc_held.is_some() {
                let tracked SpscHeldFront { phantom: _, front, word_loan } = spsc_held.tracked_unwrap();
                (Some(front), word_loan)
            } else {
                (None, None)
            };
            let tracked (mp_held_readable, mp_held_meta) = if mp_held.is_some() {
                let tracked UnifiedMpHeld { phantom: _, readable, word_loan: _, meta } = mp_held.tracked_unwrap();
                (Some(readable), Some(meta))
            } else {
                (None, None)
            };
            let ghost inst_ghost = instance;
            let tracked inst_loan = match &instance { Some(i) => Some(i.clone()), None => None };
            let ghost rmeta_ghost = if rmeta.is_some() { Some(rmeta.unwrap()@) } else { None };
            if mode is Spsc {
                if let Some(hf) = &spsc_held_opt {
                    compact_parked_front_facts(slots, registry.unwrap().id(), reader.unwrap()@.claim.unwrap(), view@, *hf);
                }
            }
            let tracked mut out_obs;
        }
        let raw;
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    open_atomic_invariant!(bmp_inv.inner() => bmp_state => {
                        let ghost before = view@;
                        let tracked mut mp_slot = Some(mp_state);
                        let tracked mut spsc_ctx = None;
                        let tracked mut mp_ctx = None;
                        let tracked bmp_ctx: Option<W::BmpObsCtx> = None;
                        proof {
                            if mode is Spsc {
                                let ghost skey = spsc_shared.unwrap().spsc_key();
                                let tracked s = spsc;
                                spsc = (None, None);
                                spsc_ctx = Some(open_spsc_read(
                                    skey, s, reader.tracked_borrow_mut(),
                                    match &*rmeta { Some(rm) => Some(rm), None => None },
                                    instance, wl_opt, Self::spsc_claim_history(),
                                ));
                                let ghost rem = spsc_front_ticket(reader.unwrap()) % (slots.len() as int);
                                assert(0 <= rem < slots.len());
                                if spsc_shared.unwrap().is_bounded() {
                                    assert(Self::spsc_bounded_key_typed(spsc_shared.unwrap().constant(), slots));
                                    assert(spsc_shared.unwrap().constant().window.cells[rem] == self.bounded_word());
                                    assert(spsc_shared.unwrap().constant().window.cells[rem] == self.link_location());
                                } else {
                                    assert(rmeta_ghost == Some(rmeta.unwrap()@));
                                    assert(rmeta_ghost.unwrap().life_key.cells[rem] == self.link_location());
                                }
                            } else {
                                let tracked ms = mp_slot.tracked_take();
                                mp_ctx = Some(W::open_mp_observe(
                                    mp_inv.constant(), ms, self, slots,
                                    mp_cursor.tracked_borrow(), mp_share.unwrap(), mp_held_spec, before,
                                ));
                            }
                        }
                        let tracked point = borrow_unified_observe_pt::<T, Self, W>(
                            mode, self, slots, spsc_shared, &spsc_ctx,
                            mp_inv.constant(), &mp_ctx,
                            bmp_inv.constant(), bmp_access, &bmp_ctx,
                            match &*reader { Some(r) => Some(r), None => None },
                            rmeta_ghost, inst_ghost, *mp_cursor, mp_share, mp_held_spec, before,
                        );
                        let (loaded, Ghost(read)) = self.ptr.atomic.load(
                            Ordering::Acquire, Tracked(&mut *view), Tracked(point),
                        );
                        raw = loaded;
                        proof {
                            let ghost pt_val = *point;
                            if mode is Spsc {
                                let tracked sh = spsc_shared.tracked_unwrap();
                                let tracked reg = registry.tracked_unwrap();
                                let tracked r = reader.tracked_borrow_mut();
                                let ghost ticket = spsc_front_ticket(*r);
                                let ghost idx = (ticket % (slots.len() as int)) as usize;
                                let tracked ctx = spsc_ctx.tracked_unwrap();
                                let tracked (next_spsc, obs) = if ctx.bounded.is_some() {
                                    finish_compact_observe_bounded(
                                        self, sh, reg, slots, idx, ticket, loaded, read, before, *view, for_peek,
                                        ctx.bounded.tracked_unwrap(), pt_val, r, spsc_held_opt,
                                    )
                                } else {
                                    let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) =
                                        ctx.growing.tracked_unwrap();
                                    let tracked rm = rmeta.tracked_borrow_mut();
                                    if spsc_held_opt.is_some() {
                                        finish_compact_observe_growing_held(
                                            self, sh, reg, slots, idx, ticket, loaded, read, before, *view, for_peek,
                                            parts, rl, rl_reader, before_rl_parts@, before_rl@, r, rm, inst_loan,
                                            spsc_held_opt.tracked_unwrap(),
                                        )
                                    } else {
                                        finish_compact_observe_growing_fresh(
                                            self, sh, reg, slots, idx, ticket, loaded, read, before, *view, for_peek,
                                            parts, rl, rl_reader, before_rl_parts@, before_rl@, r, rm, inst_loan,
                                        )
                                    }
                                };
                                spsc = next_spsc;
                                out_obs = UnifiedObserveOut {
                                    spsc: Some(obs), mp_held: None, mp_link: None, bmp_held: None,
                                };
                            } else {
                                let tracked (next_mp, step) = W::finish_mp_observe(
                                    mp_inv.constant(), mp_ctx.tracked_unwrap(), self, slots,
                                    mp_cursor.tracked_borrow_mut(), mp_share.unwrap(),
                                    mp_held_meta, mp_held_spec, pt_val, loaded, read, before, *view, for_peek,
                                );
                                mp_slot = Some(next_mp);
                                super::link_clear::expose_compact_link_spec::<T>(loaded);
                                if step.reobserved.is_some() {
                                    let tracked (meta, wl) = step.reobserved.tracked_unwrap();
                                    let tracked readable = mp_held_readable.tracked_unwrap();
                                    assert(loaded.addr() != 0 && loaded.addr() != crate::queues::queue_utils::LINK_ADDRESS);
                                    out_obs = UnifiedObserveOut {
                                        spsc: None,
                                        mp_held: Some(UnifiedMpHeld {
                                            phantom: core::marker::PhantomData, readable, word_loan: wl, meta,
                                        }),
                                        mp_link: None,
                                        bmp_held: None,
                                    };
                                } else if step.lent.is_some() {
                                    let tracked (rec, Ghost(pt), Ghost(msg), meta, wl) = step.lent.tracked_unwrap();
                                    let ghost idx = W::mp_held_index(meta);
                                    let tracked pub_val = CompactPublication::unpack_recorded(slots, idx, rec, pt, msg);
                                    let tracked readable = pub_val.access_recorded(self, pt, *view);
                                    returned::expose_compact_item(rec);
                                    expose_compact_front_readable(self, readable, Some(rec), pt, msg, Self::item(rec), wl, view@);
                                    assert(Self::front_readable_matches_record(self, readable, pt, msg, Self::item(rec)));
                                    assert(Self::front_readable_from_record(self, readable, rec));
                                    if for_peek {
                                        assert(Self::front_readable_valid(self, readable, wl, view@));
                                    }
                                    assert(loaded.addr() != 0 && loaded.addr() != crate::queues::queue_utils::LINK_ADDRESS);
                                    out_obs = UnifiedObserveOut {
                                        spsc: None,
                                        mp_held: Some(UnifiedMpHeld {
                                            phantom: core::marker::PhantomData, readable, word_loan: wl, meta,
                                        }),
                                        mp_link: None,
                                        bmp_held: None,
                                    };
                                } else if step.link.is_some() {
                                    assert(loaded.addr() == crate::queues::queue_utils::LINK_ADDRESS);
                                    out_obs = UnifiedObserveOut {
                                        spsc: None, mp_held: None, mp_link: step.link, bmp_held: None,
                                    };
                                } else {
                                    assert(loaded.addr() == 0);
                                    out_obs = UnifiedObserveOut {
                                        spsc: None, mp_held: None, mp_link: None, bmp_held: None,
                                    };
                                }
                            }
                            mp_state = mp_slot.tracked_unwrap();
                        }
                    });
                });
            });
        }}
        let state = compact_slot_state(raw.addr());
        verus_exec_expr! { (state, Tracked(out_obs)) }
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn take_poll_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        _mode: Ghost<UnifiedConsumerMode>,
        _spsc_inv: Tracked<&UnifiedSpscOptInv<Self>>,
        _mp_inv: Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        _bmp_inv: Tracked<&ObjectiveInvariant<W::BmpKey, W::BmpState, W::BmpPred>>,
        _spsc_shared: Tracked<Option<&SpscShared<Self>>>,
        _registry: Tracked<Option<&SpscRegistry>>,
        _bmp_access: Tracked<Option<&W::BmpAccess>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _spsc_held: Tracked<Option<SpscHeldFront<T, Self>>>,
        _mp_cursor: Tracked<&mut Option<W::MpCursor>>,
        _mp_held: Tracked<Option<UnifiedMpHeld<T, Self, W>>>,
        _bmp_held: Tracked<Option<UnifiedBmpHeld<T, Self, W>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (T, Tracked<UnifiedTakePollOut<T, Self, W>>) {
        proof_decl! {
            let ghost mode = _mode@;
            let tracked spsc_inv = _spsc_inv.get();
            let tracked mp_inv = _mp_inv.get();
            let tracked bmp_inv = _bmp_inv.get();
            let tracked spsc_shared = _spsc_shared.get();
            let tracked registry = _registry.get();
            let tracked bmp_access = _bmp_access.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked spsc_held = _spsc_held.get();
            let tracked mp_cursor = _mp_cursor.get();
            let tracked mp_held = _mp_held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_compact_spsc_spec::<T>(slots);
            expose_compact_link_constants::<T>(ptr::null_mut());
            expose_compact_link_words(self, ptr::null_mut());
            self.bounded_word_is_tag();
            assert(!(mode is BoundedMp));
            let ghost init_view = view@;
            let ghost mp_held_spec = mp_held;
            let ghost inst_ghost = instance;
            let ghost rmeta_ghost = if rmeta.is_some() { Some(rmeta.unwrap()@) } else { None };
            let tracked inst_a = match &instance { Some(i) => Some(i.clone()), None => None };
            let tracked inst_b = match &instance { Some(i) => Some(i.clone()), None => None };
            let tracked mut spsc_claim_opt = None;
            let tracked mut mp_meta_opt = None;
            let ghost front_pt: AtomicPointsTo<*mut u8>;
            let ghost prev_stamp: nat;
            let ghost front_seen: ThreadView;
            let ghost front_msg_view: ThreadView;
            let ghost expected_raw: *mut u8;
            let tracked (lease, write_pub) = if mode is Spsc {
                let tracked hf = spsc_held.tracked_unwrap();
                compact_parked_front_facts(
                    slots, registry.unwrap().id(), reader.unwrap()@.claim.unwrap(), init_view, hf.front,
                );
                returned::expose_compact_item(hf.front.claim.record().payload);
                front_pt = hf.front.point;
                prev_stamp = hf.front.message.stamp;
                front_seen = hf.front.seen;
                front_msg_view = hf.front.message.message;
                expected_raw = hf.front.message.word;
                let tracked SpscHeldFront { phantom: _, front, word_loan: _ } = hf;
                let tracked ParkedFrontEntry { readable, claim, .. } = front;
                spsc_claim_opt = Some(claim);
                readable.into_lease_matched(self, front_pt)
            } else {
                let tracked hf = mp_held.tracked_unwrap();
                W::mp_held_facts(mp_inv.constant(), self, slots, mp_cursor.unwrap(), hf, init_view, false);
                front_pt = W::mp_held_point(hf.meta);
                prev_stamp = W::mp_held_msg(hf.meta).stamp;
                front_seen = W::mp_held_seen(hf.meta);
                front_msg_view = W::mp_held_msg(hf.meta).message;
                expected_raw = W::mp_held_msg(hf.meta).word;
                let tracked UnifiedMpHeld { phantom: _, readable, word_loan: _, meta } = hf;
                expose_compact_front_readable(
                    self, readable, None, front_pt, W::mp_held_msg(meta), W::mp_held_item(meta), None, init_view,
                );
                mp_meta_opt = Some(meta);
                readable.into_lease_matched(self, front_pt)
            };
        }
        let raw;
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    open_atomic_invariant!(bmp_inv.inner() => bmp_state => {
                        let tracked mut mp_slot = Some(mp_state);
                        let tracked mut spsc_ctx = None;
                        let tracked mut mp_ctx = None;
                        let tracked bmp_ctx: Option<W::BmpObsCtx> = None;
                        proof {
                            if mode is Spsc {
                                let ghost skey = spsc_shared.unwrap().spsc_key();
                                let tracked s = spsc;
                                spsc = (None, None);
                                spsc_ctx = Some(open_spsc_read(
                                    skey, s, reader.tracked_borrow_mut(),
                                    match &*rmeta { Some(rm) => Some(rm), None => None },
                                    inst_a, None, Self::spsc_claim_history(),
                                ));
                                let ghost rem = spsc_front_ticket(reader.unwrap()) % (slots.len() as int);
                                assert(0 <= rem < slots.len());
                                if spsc_shared.unwrap().is_bounded() {
                                    assert(Self::spsc_bounded_key_typed(spsc_shared.unwrap().constant(), slots));
                                    assert(spsc_shared.unwrap().constant().window.cells[rem] == self.bounded_word());
                                    assert(spsc_shared.unwrap().constant().window.cells[rem] == self.link_location());
                                } else {
                                    assert(rmeta_ghost == Some(rmeta.unwrap()@));
                                    assert(rmeta_ghost.unwrap().life_key.cells[rem] == self.link_location());
                                }
                            } else {
                                let tracked ms = mp_slot.tracked_take();
                                mp_ctx = Some(W::open_mp_for_take_read(
                                    mp_inv.constant(), ms, self, slots,
                                    mp_cursor.tracked_borrow(), mp_held_spec.unwrap(), init_view,
                                ));
                            }
                        }
                        let tracked point = borrow_unified_observe_pt::<T, Self, W>(
                            mode, self, slots, spsc_shared, &spsc_ctx,
                            mp_inv.constant(), &mp_ctx,
                            bmp_inv.constant(), bmp_access, &bmp_ctx,
                            match &*reader { Some(r) => Some(r), None => None },
                            rmeta_ghost, inst_ghost, *mp_cursor, Some(arbitrary()), mp_held_spec, init_view,
                        );
                        let (loaded, Ghost(read)) = self.ptr.atomic.load(
                            Ordering::Relaxed, Tracked(&mut *view), Tracked(point),
                        );
                        raw = loaded;
                        proof {
                            let ghost pt_val = *point;
                            if mode is Spsc {
                                assert(pt_val == front_pt);
                                write_pub.recorded_message(pt_val);
                                pt_val.get_timestamp_monotonic(init_view, front_seen);
                            }
                            assert(read.timestamp == prev_stamp);
                            assert(loaded == expected_raw);
                            if mode is Spsc {
                                spsc = close_spsc_reobserve(
                                    spsc_shared.unwrap().spsc_key(), spsc_ctx.tracked_unwrap(),
                                    reader.tracked_borrow(),
                                    match &*rmeta { Some(rm) => Some(rm), None => None },
                                    inst_ghost,
                                );
                            } else {
                                mp_slot = Some(W::close_mp_reobserve(
                                    mp_inv.constant(), mp_ctx.tracked_unwrap(), self, slots,
                                    mp_cursor.unwrap(), mp_held_spec.unwrap(), init_view,
                                ));
                            }
                            mp_state = mp_slot.tracked_unwrap();
                        }
                    });
                });
            });
        }}
        proof_decl! {
            let ghost start = view@;
            ThreadView::contains_trans(start, init_view, front_seen);
            let tracked mut out_poll;
        }
        let empty_ptr = ptr::null_mut();
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    open_atomic_invariant!(bmp_inv.inner() => bmp_state => {
                        let tracked mut mp_slot = Some(mp_state);
                        let tracked mut spsc_ctx = None;
                        let tracked mut mp_ctx = None;
                        let tracked mut point: AtomicPointsTo<*mut u8>;
                        proof {
                            if mode is Spsc {
                                let ghost skey = spsc_shared.unwrap().spsc_key();
                                let tracked s = spsc;
                                spsc = (None, None);
                                let tracked (pt, ctx) = extract_spsc_front_word(
                                    skey, s, reader.tracked_borrow(),
                                    match &*rmeta { Some(rm) => Some(rm), None => None },
                                    inst_b,
                                );
                                point = pt;
                                spsc_ctx = Some(ctx);
                            } else {
                                let tracked ms = mp_slot.tracked_take();
                                let tracked (pt, ctx) = W::extract_mp_write_word(
                                    mp_inv.constant(), ms, slots, mp_cursor.tracked_borrow(),
                                    false, mp_held_spec, None, self, init_view,
                                );
                                point = pt;
                                mp_ctx = Some(ctx);
                            }
                        }
                        let ghost prior_pt = point;
                        let Ghost(clear) = self.ptr.atomic.store(
                            empty_ptr, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut point),
                        );
                        proof {
                            ThreadView::contains_trans(view@, start, init_view);
                            if mode is Spsc {
                                let tracked r = reader.tracked_borrow_mut();
                                ThreadView::contains_trans(start, init_view, r@.seen);
                                spsc = close_spsc_take_poll(
                                    spsc_shared.unwrap().spsc_key(), spsc_ctx.tracked_unwrap(),
                                    point, (), clear, start, view@, prev_stamp, front_seen, front_pt,
                                    r, rmeta, instance,
                                );
                                out_poll = UnifiedTakePollOut { spsc: spsc_claim_opt, mp: None };
                            } else {
                                let tracked meta = mp_meta_opt.tracked_unwrap();
                                let tracked (next_mp, rcpt) = W::finish_mp_take_poll(
                                    mp_inv.constant(), mp_ctx.tracked_unwrap(), slots,
                                    mp_cursor.tracked_borrow_mut(), meta, mp_held_spec.unwrap(),
                                    point, prior_pt, (), clear, init_view, start, view@, compact_lease_value(lease),
                                );
                                mp_slot = Some(next_mp);
                                out_poll = UnifiedTakePollOut { spsc: None, mp: Some(rcpt) };
                            }
                            mp_state = mp_slot.tracked_unwrap();
                        }
                    });
                });
            });
        }}
        proof_decl! {
            ThreadView::contains_trans(view@, start, front_seen);
            ThreadView::contains_trans(view@, front_seen, front_msg_view);
            compact_lease_visible_later(lease, front_msg_view, view@);
        }
        // SAFETY: The latest load returned the exact original pointer and its lease is consumed.
        let value = verus_exec_expr! { unsafe { recover_compact_lease(raw, Tracked(lease), Tracked(&*view)) } };
        verus_exec_expr! { (value, Tracked(out_poll)) }
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn take_transfer_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        _mode: Ghost<UnifiedConsumerMode>,
        _spsc_inv: Tracked<&UnifiedSpscOptInv<Self>>,
        _mp_inv: Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        _spsc_shared: Tracked<Option<&SpscShared<Self>>>,
        _registry: Tracked<Option<&SpscRegistry>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _spsc_held: Tracked<Option<SpscHeldFront<T, Self>>>,
        _mp_cursor: Tracked<&mut Option<W::MpCursor>>,
        _mp_held: Tracked<Option<UnifiedMpHeld<T, Self, W>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) -> (T, Tracked<UnifiedTakeTransferOut<T, Self, W>>) {
        proof_decl! {
            let ghost mode = _mode@;
            let tracked spsc_inv = _spsc_inv.get();
            let tracked mp_inv = _mp_inv.get();
            let tracked spsc_shared = _spsc_shared.get();
            let tracked registry = _registry.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked spsc_held = _spsc_held.get();
            let tracked mp_cursor = _mp_cursor.get();
            let tracked mp_held = _mp_held.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            expose_compact_spsc_spec::<T>(slots);
            expose_compact_link_constants::<T>(ptr::null_mut());
            expose_compact_link_words(self, ptr::null_mut());
            self.bounded_word_is_tag();
            let ghost init_view = view@;
            let ghost mp_held_spec = mp_held;
            let ghost inst_ghost = instance;
            let ghost rmeta_ghost = if rmeta.is_some() { Some(rmeta.unwrap()@) } else { None };
            let tracked inst_a = match &instance { Some(i) => Some(i.clone()), None => None };
            let tracked mut spsc_claim_opt = None;
            let tracked mut mp_meta_opt = None;
            let ghost mut spsc_ids = (0int, 0usize);
            let ghost front_pt: AtomicPointsTo<*mut u8>;
            let ghost prev_stamp: nat;
            let ghost front_seen: ThreadView;
            let ghost front_msg_view: ThreadView;
            let ghost expected_raw: *mut u8;
            let tracked (lease, write_pub) = if mode is Spsc {
                let tracked hf = spsc_held.tracked_unwrap();
                compact_parked_front_facts(
                    slots, registry.unwrap().id(), reader.unwrap()@.claim.unwrap(), init_view, hf.front,
                );
                returned::expose_compact_item(hf.front.claim.record().payload);
                spsc_ids = (hf.front.ticket, hf.front.index);
                front_pt = hf.front.point;
                prev_stamp = hf.front.message.stamp;
                front_seen = hf.front.seen;
                front_msg_view = hf.front.message.message;
                expected_raw = hf.front.message.word;
                let tracked SpscHeldFront { phantom: _, front, word_loan: _ } = hf;
                let tracked ParkedFrontEntry { readable, claim, .. } = front;
                ThreadView::contains_trans(init_view, front.seen, front.message.message);
                ThreadView::contains_trans(init_view, front.message.message, claim.record().message.message);
                claim.ready_later(front.message.message, init_view);
                spsc_claim_opt = Some(claim);
                readable.into_lease_matched(self, front_pt)
            } else {
                let tracked hf = mp_held.tracked_unwrap();
                W::mp_held_facts(mp_inv.constant(), self, slots, mp_cursor.unwrap(), hf, init_view, false);
                front_pt = W::mp_held_point(hf.meta);
                prev_stamp = W::mp_held_msg(hf.meta).stamp;
                front_seen = W::mp_held_seen(hf.meta);
                front_msg_view = W::mp_held_msg(hf.meta).message;
                expected_raw = W::mp_held_msg(hf.meta).word;
                let tracked UnifiedMpHeld { phantom: _, readable, word_loan: _, meta } = hf;
                expose_compact_front_readable(
                    self, readable, None, front_pt, W::mp_held_msg(meta), W::mp_held_item(meta), None, init_view,
                );
                mp_meta_opt = Some(meta);
                readable.into_lease_matched(self, front_pt)
            };
        }
        let raw;
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    let tracked mut mp_slot = Some(mp_state);
                    let tracked mut spsc_ctx = None;
                    let tracked mut mp_ctx = None;
                    let tracked bmp_ctx: Option<W::BmpObsCtx> = None;
                    proof {
                        if mode is Spsc {
                            let ghost skey = spsc_shared.unwrap().spsc_key();
                            let tracked s = spsc;
                            spsc = (None, None);
                            spsc_ctx = Some(open_spsc_read(
                                skey, s, reader.tracked_borrow_mut(),
                                match &*rmeta { Some(rm) => Some(rm), None => None },
                                inst_a, None, Self::spsc_claim_history(),
                            ));
                            let ghost rem = spsc_front_ticket(reader.unwrap()) % (slots.len() as int);
                            assert(0 <= rem < slots.len());
                            if spsc_shared.unwrap().is_bounded() {
                                assert(Self::spsc_bounded_key_typed(spsc_shared.unwrap().constant(), slots));
                                assert(spsc_shared.unwrap().constant().window.cells[rem] == self.bounded_word());
                                assert(spsc_shared.unwrap().constant().window.cells[rem] == self.link_location());
                            } else {
                                assert(rmeta_ghost == Some(rmeta.unwrap()@));
                                assert(rmeta_ghost.unwrap().life_key.cells[rem] == self.link_location());
                            }
                        } else {
                            let tracked ms = mp_slot.tracked_take();
                            mp_ctx = Some(W::open_mp_for_take_read(
                                mp_inv.constant(), ms, self, slots,
                                mp_cursor.tracked_borrow(), mp_held_spec.unwrap(), init_view,
                            ));
                        }
                    }
                    let tracked point = borrow_unified_observe_pt::<T, Self, W>(
                        mode, self, slots, spsc_shared, &spsc_ctx,
                        mp_inv.constant(), &mp_ctx,
                        arbitrary(), None, &bmp_ctx,
                        match &*reader { Some(r) => Some(r), None => None },
                        rmeta_ghost, inst_ghost, *mp_cursor, Some(arbitrary()), mp_held_spec, init_view,
                    );
                    let (loaded, Ghost(read)) = self.ptr.atomic.load(
                        Ordering::Relaxed, Tracked(&mut *view), Tracked(point),
                    );
                    raw = loaded;
                    proof {
                        let ghost pt_val = *point;
                        if mode is Spsc {
                            assert(pt_val == front_pt);
                            write_pub.recorded_message(pt_val);
                            pt_val.get_timestamp_monotonic(init_view, front_seen);
                        }
                        assert(read.timestamp == prev_stamp);
                        assert(loaded == expected_raw);
                        if mode is Spsc {
                            spsc = close_spsc_reobserve(
                                spsc_shared.unwrap().spsc_key(), spsc_ctx.tracked_unwrap(),
                                reader.tracked_borrow(),
                                match &*rmeta { Some(rm) => Some(rm), None => None },
                                inst_ghost,
                            );
                        } else {
                            mp_slot = Some(W::close_mp_reobserve(
                                mp_inv.constant(), mp_ctx.tracked_unwrap(), self, slots,
                                mp_cursor.unwrap(), mp_held_spec.unwrap(), init_view,
                            ));
                        }
                        mp_state = mp_slot.tracked_unwrap();
                    }
                });
            });
        }}
        proof_decl! {
            let ghost start = view@;
            ThreadView::contains_trans(start, init_view, front_seen);
            let tracked mut out_taken;
        }
        let empty_ptr = ptr::null_mut();
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    let tracked mut mp_slot = Some(mp_state);
                    let tracked mut spsc_ctx = None;
                    let tracked mut mp_ctx = None;
                    let tracked mut point: AtomicPointsTo<*mut u8>;
                    proof {
                        if mode is Spsc {
                            let ghost skey = spsc_shared.unwrap().spsc_key();
                            let tracked s = spsc;
                            spsc = (None, None);
                            let tracked (pt, ctx) = extract_spsc_front_word(
                                skey, s, reader.tracked_borrow(),
                                match &*rmeta { Some(rm) => Some(rm), None => None },
                                instance,
                            );
                            point = pt;
                            spsc_ctx = Some(ctx);
                        } else {
                            let tracked ms = mp_slot.tracked_take();
                            let tracked (pt, ctx) = W::extract_mp_write_word(
                                mp_inv.constant(), ms, slots, mp_cursor.tracked_borrow(),
                                false, mp_held_spec, None, self, init_view,
                            );
                            point = pt;
                            mp_ctx = Some(ctx);
                        }
                    }
                    let ghost prior_pt = point;
                    let Ghost(clear) = self.ptr.atomic.store(
                        empty_ptr, Ordering::Relaxed, Tracked(&mut *view), Tracked(&mut point),
                    );
                    proof {
                        ThreadView::contains_trans(view@, start, init_view);
                        if mode is Spsc {
                            let tracked r = reader.tracked_borrow_mut();
                            ThreadView::contains_trans(start, init_view, r@.seen);
                            let tracked (next_spsc, out_vac) = close_spsc_take_transfer(
                                spsc_shared.unwrap().spsc_key(), spsc_ctx.tracked_unwrap(),
                                point, (), clear, start, view@, prev_stamp, front_seen, front_pt,
                                r, rmeta,
                            );
                            spsc = next_spsc;
                            let tracked claim = spsc_claim_opt.tracked_borrow();
                            ThreadView::contains_trans(view@, init_view, claim.record().message.message);
                            claim.ready_later(init_view, view@);
                            out_taken = UnifiedTakeTransferOut {
                                spsc: Some(SpscTakenSlot {
                                    phantom: core::marker::PhantomData,
                                    vacancy: out_vac,
                                    claim: spsc_claim_opt.tracked_unwrap(),
                                    ticket: spsc_ids.0,
                                    index: spsc_ids.1,
                                    empty_stamp: clear.timestamp,
                                    seen: view@,
                                }),
                                mp: None,
                            };
                        } else {
                            let tracked meta = mp_meta_opt.tracked_unwrap();
                            let tracked (next_mp, tk) = W::finish_mp_take_transfer(
                                mp_inv.constant(), mp_ctx.tracked_unwrap(), slots,
                                mp_cursor.tracked_borrow_mut(), meta, mp_held_spec.unwrap(),
                                point, prior_pt, (), clear, init_view, start, view@, compact_lease_value(lease),
                            );
                            mp_slot = Some(next_mp);
                            out_taken = UnifiedTakeTransferOut { spsc: None, mp: Some(tk) };
                        }
                        mp_state = mp_slot.tracked_unwrap();
                    }
                });
            });
        }}
        proof_decl! {
            ThreadView::contains_trans(view@, start, front_seen);
            ThreadView::contains_trans(view@, front_seen, front_msg_view);
            compact_lease_visible_later(lease, front_msg_view, view@);
        }
        // SAFETY: The latest load returned the exact original pointer and its lease is consumed.
        let value = verus_exec_expr! { unsafe { recover_compact_lease(raw, Tracked(lease), Tracked(&*view)) } };
        verus_exec_expr! { (value, Tracked(out_taken)) }
    }

    #[inline(always)]
    #[allow(
        clippy::too_many_arguments,
        reason = "ghost witnesses erase from native Rust"
    )]
    #[verus_verify(spinoff_prover)]
    unsafe fn republish_transfer_unified<W: UnifiedConsumerWindow<T, Self>>(
        &self,
        value: T,
        _mode: Ghost<UnifiedConsumerMode>,
        _spsc_inv: Tracked<&UnifiedSpscOptInv<Self>>,
        _mp_inv: Tracked<&ObjectiveInvariant<W::MpKey, W::MpState, W::MpPred>>,
        _spsc_shared: Tracked<Option<&SpscShared<Self>>>,
        _registry: Tracked<Option<&SpscRegistry>>,
        _reader: Tracked<&mut Option<PhysicalReader>>,
        _rmeta: Tracked<&mut Option<SpscReaderToken<Self>>>,
        _instance: Tracked<Option<SpscTicketInstance>>,
        _spsc_taken: Tracked<Option<SpscTakenSlot<T, Self>>>,
        _mp_cursor: Tracked<&mut Option<W::MpCursor>>,
        _mp_taken: Tracked<Option<UnifiedMpTaken<T, Self, W>>>,
        _view: Tracked<&mut ViewSeen>,
        _slots: Ghost<Seq<Self>>,
    ) {
        proof_decl! {
            let ghost mode = _mode@;
            let tracked spsc_inv = _spsc_inv.get();
            let tracked mp_inv = _mp_inv.get();
            let tracked spsc_shared = _spsc_shared.get();
            let tracked reader = _reader.get();
            let tracked rmeta = _rmeta.get();
            let tracked instance = _instance.get();
            let tracked spsc_taken = _spsc_taken.get();
            let tracked mp_cursor = _mp_cursor.get();
            let tracked mp_taken = _mp_taken.get();
            let tracked view = _view.get();
            let ghost slots = _slots@;
            let ghost init_view = view@;
            let ghost mp_taken_spec = if mp_taken.is_some() { Some((mp_taken.unwrap(), value)) } else { None };
            let ghost idx: usize;
            let tracked mut spsc_claim_opt = None;
            let tracked mut mp_meta_opt = None;
            if mode is Spsc {
                let tracked tk = spsc_taken.tracked_unwrap();
                idx = tk.index;
                spsc_claim_opt = Some(tk.claim);
            } else {
                let tracked tk = mp_taken.tracked_unwrap();
                W::mp_taken_facts(mp_inv.constant(), self, slots, mp_cursor.unwrap(), tk, value, init_view);
                idx = W::mp_taken_index(tk.meta);
                mp_meta_opt = Some(tk.meta);
            }
            let tracked owner;
        }
        let raw = {
            proof_with! { Tracked(&mut *view) => Tracked(owner) }
            Self::stage_payload(value)
        };
        proof_decl! {
            let ghost start = view@;
            expose_compact_spsc_spec::<T>(slots);
            expose_compact_link_constants::<T>(raw);
            expose_compact_link_words(self, raw);
            super::link_clear::expose_compact_link_spec::<T>(raw);
            self.bounded_word_is_tag();
        }
        verus_exec_expr! {{
            open_atomic_invariant!(spsc_inv.inner() => spsc => {
                open_atomic_invariant!(mp_inv.inner() => mp_state => {
                    let tracked mut mp_slot = Some(mp_state);
                    let tracked mut spsc_ctx = None;
                    let tracked mut mp_ctx = None;
                    let tracked mut point: AtomicPointsTo<*mut u8>;
                    proof {
                        if mode is Spsc {
                            let ghost skey = spsc_shared.unwrap().spsc_key();
                            let tracked s = spsc;
                            spsc = (None, None);
                            let tracked (pt, ctx) = extract_spsc_front_word(
                                skey, s, reader.tracked_borrow(),
                                match &*rmeta { Some(rm) => Some(rm), None => None },
                                instance,
                            );
                            point = pt;
                            spsc_ctx = Some(ctx);
                        } else {
                            let tracked ms = mp_slot.tracked_take();
                            let tracked (pt, ctx) = W::extract_mp_write_word(
                                mp_inv.constant(), ms, slots, mp_cursor.tracked_borrow(),
                                true, None, mp_taken_spec, self, init_view,
                            );
                            point = pt;
                            mp_ctx = Some(ctx);
                        }
                    }
                    let ghost prior_pt = point;
                    let Tracked(seal) = self.ptr.atomic.store_for_peek(
                        raw, Tracked(&mut point), Tracked(&mut *view),
                    );
                    proof {
                        let ghost release = seal.receipt();
                        let tracked right_rec = pack_release(slots, idx, point, owner, seal, raw, value);
                        returned::expose_compact_item(right_rec);
                        ThreadView::contains_trans(view@, start, init_view);
                        if mode is Spsc {
                            let tracked claim = spsc_claim_opt.tracked_unwrap();
                            ThreadView::contains_trans(start, init_view, claim.record().message.message);
                            claim.ready_later(init_view, start);
                            returned::expose_compact_item(claim.record().payload);
                            Self::spsc_same_item_eq(claim.record().payload, right_rec);
                            let tracked r = reader.tracked_borrow_mut();
                            ThreadView::contains_trans(start, init_view, r@.seen);
                            let tracked ctx = spsc_ctx.tracked_unwrap();
                            if ctx.bounded.is_some() {
                                let tracked (bctx, prior_point) = ctx.bounded.tracked_unwrap();
                                let ghost bkey = spsc_shared.unwrap().constant();
                                spsc = bounded_republish_front_ctx(
                                    bkey, bctx, point, prior_point@, right_rec, claim, raw, release, start, view@, r,
                                );
                            } else {
                                let tracked (parts, rl, rl_reader, before_rl_parts, before_rl) =
                                    ctx.growing.tracked_unwrap();
                                let ghost gkey = spsc_shared.unwrap().growing_key();
                                let tracked rm = rmeta.tracked_borrow_mut();
                                before_rl@.key.index_is_mod(before_rl@.consumed);
                                let tracked next_parts = growing_republish_front(
                                    gkey, parts, rl, rl_reader, before_rl_parts@, before_rl@,
                                    right_rec, claim, point, raw, release, start, view@, r, rm,
                                );
                                spsc = spsc_growing(gkey, next_parts);
                            }
                        } else {
                            let tracked meta = mp_meta_opt.tracked_unwrap();
                            ThreadView::contains_trans(start, init_view, W::mp_taken_seen(meta));
                            mp_slot = Some(W::finish_mp_republish(
                                mp_inv.constant(), mp_ctx.tracked_unwrap(), slots,
                                mp_cursor.tracked_borrow_mut(), meta, mp_taken_spec.unwrap().0,
                                right_rec, point, prior_pt, raw, release, init_view, start, view@, value,
                            ));
                        }
                        mp_state = mp_slot.tracked_unwrap();
                    }
                });
            });
        }}
    }
}
