// verus: proven
//! Live multi-epoch, multi-generation shared invariant for multi-producer queues.
//!
//! One `ObjectiveInvariant` (`LiveShared<T, S>`) governs both bounded stationary and unbounded
//! growing multi-producer queues across arbitrary epoch renewals, signed counter wraps, and chunk
//! resizes. Prior generations stay registered in `generations` so paused winners can publish into
//! their original chunk after peer resizes. A shared floor supports exact idle measurements until
//! callers relinquish it for independent reservation accounting.

use super::coherence::{
    self, claim_keeps, coherent, coherent_epoch_bounds, epoch_append_keeps, frozen_append_keeps,
    read_in_range, seen_by, tail_write_credit, tip_sees_install, unfrozen_append_keeps,
};
use super::custody::{ChunkGenerations, SlotGrant};
use super::cycle_budget::{
    CycleActiveSeq, CycleBudgetTok, CycleFloor, CycleGrant, CycleInstance, CycleMeter, CycleNextId,
    CycleObserverTok, CyclePermits, CyclePublished, CycleRetiredSeq, CycleRetiredTok, CycleTail,
    METER_START, PER_RESERVATION, granted, obs_floor, obs_id, obs_weight, retired_id,
    retired_weight, start_cycle_budget,
};
use super::head_cover::{
    self, covering_live_in_view, head_covered, head_covered_live, head_covered_live_at,
    head_covered_live_from_covered, view_covers_tail, view_covers_tail_from_message,
};
use super::observations::{
    self, ChunkRead, ChunkReadLog, GenLog, GenReceipt, PubLog, PubPosTok, PubReceipt,
    PubSlotsInstance, PubSlotsMap, ReadLog, StartBound, StartBoundLog, TailRead, start_pub_slots,
};
use super::{MpQueueWords, ResizeClaim, ResizeSample, TailReservation};
use crate::queues::chunk::front_selection::{FrontWord, Marker};
use crate::queues::chunk::mp_consumer_window::MpVacancy;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::returned::Payload;
use crate::queues::chunk::successor::verus::{LinkPublication, StagedLink};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::consumer_reader::ClaimedHistory;
use crate::queues::core::assembly::HeadChunkPointsTo as PointsTo;
use crate::queues::queue_utils::{INCREMENT, MAX_SIZE, RESIZING};
use crate::queues::sp_access::ReadPermit;
use crate::queues::sp_access::verus::{
    EntryRight, HeadParts, HeadRight, IdleSize, MpEpochHistory, MpTailHistory, TicketEvidence,
    TicketObservation, latest_position, reads_position, ticket_observation,
};
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
use crate::queues::verus::growing_physical::life::{
    Hold, Life, LifeKey, LinkRight, PosState, Reader, RetiredLife, RetiredLifeParts, SlotRight,
    Vacated, seen_at,
};
use crate::queues::verus::growing_physical::loan::{self, Loan, Released};
use crate::queues::verus::growing_physical::parts::LifeParts;
use crate::queues::verus::growing_physical::shares::{Guarded, guarded_key, remaining};
use crate::queues::verus::growing_physical::tickets::{TicketInstance, TicketNext, empty_tickets};
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents, sees_latest};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, LoadData, StoreData, UpdateData, group_view_history, load_acquire,
    load_relaxed, store_insert_history, store_relaxed, store_release, update_success,
};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use std::ptr;
use std::sync::atomic::Ordering;
use vstd::arithmetic::power2::pow2;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::invariant::OpenInvariantCredit;
use vstd::modes::tracked_swap;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::CountToken;
use vstd::tokens::ElementToken;
use vstd::tokens::UniqueElementToken;
use vstd::tokens::ValueToken;

verus! {

broadcast use {group_view_history, group_thread_view_axioms, ticket_observation};

/// Live allocation identity carried inside slot shares:
/// - growing mode: `(Some(lease), Ghost(lease))` (full ownership distributed across slots + consumer)
/// - bounded mode: `(None, Ghost(lease))` (`Core` retains the stationary first chunk)
pub(in crate::queues) type LiveLease<T, S> = (Option<ChunkLease<T, S>>, Ghost<ChunkLease<T, S>>);
pub(in crate::queues) type LiveRecord<T, S> = Guarded<<S as FrontWord>::Record, LiveLease<T, S>>;
pub(in crate::queues) type LiveVacancy<T, S> = Guarded<<S as FrontWord>::Vacancy, LiveLease<T, S>>;
pub(in crate::queues) type Key<S> = LifeKey<<S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>>;
pub(in crate::queues) type LiveSlots<T, S> = Life<LiveRecord<T, S>, LiveVacancy<T, S>, Marker<S>>;
pub(in crate::queues) type LiveLifeParts<T, S> = LifeParts<LiveRecord<T, S>, LiveVacancy<T, S>, Marker<S>>;
pub(in crate::queues) type EpochRead = TailRead;
pub(in crate::queues) type HeadRead = TailRead;

/// The tail and head loads used by a bounded producer's actual refusal.
pub(in crate::queues) tracked struct FullSample {
    pub(in crate::queues) tracked tail: TailRead,
    pub(in crate::queues) tracked head: HeadRead,
}

impl FullSample {
    pub(in crate::queues) open spec fn issued<T, S: SlotStorage<T>>(
        self, key: LiveKey<T, S>, observer: CycleObserver, before: ThreadView, after: ThreadView,
    ) -> bool {
        let distance = self.tail.1@.1 - self.head.1@.1;
        &&& key.words.bounded()
        &&& key.tail_read_ok(self.tail, observer)
        &&& key.head_read_ok(self.head, observer)
        &&& self.tail.1@.0.observation().seen.contains(before)
        &&& after.contains(self.tail.1@.0.observation().seen)
        &&& self.head.1@.0.observation().seen == after
        &&& distance == key.words.window()
    }
}

/// Immutable metadata for one chunk generation, authenticated across arbitrary resizes.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct GenFixed<T, S: SlotStorage<T>> {
    pub key: Key<S>,
    pub owner: LiveLease<T, S>,
    pub share_id: Loc,
    pub instance: TicketInstance,
    pub pointer: *mut Chunk<T, S>,
    pub born_tail_stamp: nat,
    pub born_epoch_stamp: nat,
    pub successor_empty: nat,
}

pub(in crate::queues) type LivePubAuth<T> = (PubReceipt<T>, PubPosTok);
pub(in crate::queues) type LiveGenReceipt<T, S> = GenReceipt<GenFixed<T, S>>;
pub(in crate::queues) type LiveGrant<T, S> = (SlotGrant<LiveLease<T, S>>, <S as FrontWord>::Vacancy, LiveGenReceipt<T, S>);
pub(in crate::queues) type LiveBatch<T, S> = (
    TailReservation,
    Ghost<nat>,
    Ghost<GenFixed<T, S>>,
    TicketInstance,
    Map<int, LiveGrant<T, S>>,
);
pub(in crate::queues) type ConsumerGenStart<T, S> = (
    Frac<LiveLease<T, S>>,
    GhostVar<Reader<LiveRecord<T, S>, LiveVacancy<T, S>>>,
    EntryRight,
);

/// Observer floor token paired with its authenticated head anchor (or base 0).
pub(in crate::queues) tracked struct CycleObserver {
    pub tracked token: CycleObserverTok,
    pub tracked anchor: Option<HeadRead>,
}

/// Retired observer quorum share that can be reclaimed into any active observer.
pub(in crate::queues) tracked struct ObserverShare {
    pub tracked token: CycleRetiredTok,
}

/// Authenticated sample of `(tail, epoch, chunk)` for one attempt of `mp_reserve`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct LiveSample<T, S: SlotStorage<T>> {
    pub tracked tail: TailRead,
    pub tracked epoch: EpochRead,
    pub tracked chunk: ChunkRead<T, S>,
    pub tracked tail_load: Option<ReadPermit<TailRead, TicketObservation>>,
    pub tracked epoch_load: Option<ReadPermit<TailRead, TicketObservation>>,
}

impl<T, S: SlotStorage<T>> LiveSample<T, S> {
    pub(in crate::queues) open spec fn has_tail_load(self) -> bool {
        self.tail_load matches Some(load) && load.matches_read(self.tail, self.tail.1@.0.observation())
    }

    pub(in crate::queues) open spec fn has_epoch_load(self) -> bool {
        self.epoch_load matches Some(load) && load.matches_read(self.epoch, self.epoch.1@.0.observation()) && load.follows(self.tail)
    }
}

/// Resize lifecycle tracked inside the shared invariant while `tail` has `RESIZING` set.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct ResizePhase<T, S: SlotStorage<T>> {
    pub frozen_at: Option<int>,
    pub freeze_stamp: Option<nat>,
    pub freeze_ticket: Option<i64>,
    pub freeze_view: Option<ThreadView>,
    pub freeze_epoch_stamp: Option<nat>,
    pub freeze_link_point: Option<AtomicPointsTo<Marker<S>>>,
    pub freeze_successor_loc: Option<CellId>,
    pub freeze_meta: Option<GenFixed<T, S>>,
    pub installed_epoch: Option<(nat, ThreadView)>,
    pub staged_gen: Option<nat>,
    pub staged_lease: Option<ChunkLease<T, S>>,
    pub staged_view: Option<ThreadView>,
    pub staged_meta: Option<GenFixed<T, S>>,
    pub link_published: Option<ThreadView>,
    pub epoch_reuse_floor: int,
}

pub(in crate::queues) type ResizePhaseTok<T, S> = GhostVar<ResizePhase<T, S>>;

/// Synchronized shared cycle-floor handle decoupled from consumer cursor ownership.
pub(in crate::queues) type CycleFloorTok = GhostVar<int>;

/// Sole-consumer head and active-generation progress synchronized with `LiveState`.
pub(in crate::queues) ghost struct ConsumerHeadState {
    pub head_tip: nat,
    pub head_pos: int,
    pub head_view: ThreadView,
    pub gen_stamp: nat,
    pub gen_consumed: int,
    pub gen_vacated: Map<usize, Vacated>,
    pub gen_cover_stamp: nat,
    pub gen_cover_view: ThreadView,
    pub word_loaned: bool,
    pub word_loan_hist: Option<ClaimedHistory>,
}

pub(in crate::queues) type ConsumerHeadTok = GhostVar<ConsumerHeadState>;

/// Sole-consumer handle holding its synchronized head/generation state and active chunk custody.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct ConsumerCursor<T, S: SlotStorage<T>> {
    pub tracked head_tok: ConsumerHeadTok,
    pub tracked share: Option<Frac<LiveLease<T, S>>>,
    pub tracked reader: GhostVar<Reader<LiveRecord<T, S>, LiveVacancy<T, S>>>,
    pub tracked entry: Option<EntryRight>,
    pub tracked give: Option<SideRight>,
    pub tracked head_chunk: Option<PointsTo<*mut Chunk<T, S>>>,
    pub tracked gen_receipt: LiveGenReceipt<T, S>,
    pub tracked expected: Option<PubReceipt<T>>,
    pub tracked vacancy: Option<MpVacancy<T, S>>,
}

/// Every cursor permission other than the objective head token stays
/// behind the view that parked it.
pub(in crate::queues) type CursorRemainder<T, S> = (
    Option<Frac<LiveLease<T, S>>>,
    GhostVar<Reader<LiveRecord<T, S>, LiveVacancy<T, S>>>,
    Option<EntryRight>,
    Option<SideRight>,
    Option<PointsTo<*mut Chunk<T, S>>>,
    LiveGenReceipt<T, S>,
    Option<PubReceipt<T>>,
    Option<MpVacancy<T, S>>,
);

impl<T, S: SlotStorage<T>> ConsumerCursor<T, S> {
    pub(in crate::queues) open spec fn restored(
        head_tok: ConsumerHeadTok, rest: CursorRemainder<T, S>,
    ) -> Self {
        Self {
            head_tok, share: rest.0, reader: rest.1, entry: rest.2, give: rest.3,
            head_chunk: rest.4, gen_receipt: rest.5, expected: rest.6, vacancy: rest.7,
        }
    }

    pub(in crate::queues) proof fn separate_head(tracked self)
        -> (tracked out: (ConsumerHeadTok, CursorRemainder<T, S>))
        ensures Self::restored(out.0, out.1) == self,
    {
        (self.head_tok, (self.share, self.reader, self.entry, self.give, self.head_chunk,
            self.gen_receipt, self.expected, self.vacancy))
    }

    pub(in crate::queues) proof fn restore_head(
        tracked head_tok: ConsumerHeadTok, tracked rest: CursorRemainder<T, S>,
    ) -> (tracked cursor: Self)
        ensures cursor == Self::restored(head_tok, rest),
    {
        let tracked (share, reader, entry, give, head_chunk, gen_receipt, expected, vacancy) = rest;
        Self { head_tok, share, reader, entry, give, head_chunk, gen_receipt, expected, vacancy }
    }
}

/// A visible publication at the requested position rules out a vacant drain step.
pub(in crate::queues) open spec fn visible_at<T, S: SlotStorage<T>>(
    prefix: Option<&Map<int, PubReceipt<T>>>, key: LiveKey<T, S>, pos: int, view: ThreadView,
) -> bool {
    prefix matches Some(entries) && entries.contains_key(pos)
        && observations::pub_issued(entries[pos], key.pub_log)
        && entries[pos].1@.0 == pos
        && view.contains(entries[pos].1@.4)
}

impl<T, S: SlotStorage<T>> ConsumerCursor<T, S> {
    pub(in crate::queues) open spec fn visible_front(self, key: LiveKey<T, S>, view: ThreadView) -> bool {
        self.expected matches Some(pr)
            && observations::pub_issued(pr, key.pub_log)
            && pr.1@.0 == self.head_tok@.gen_consumed
            && view.contains(pr.1@.4)
    }
}

/// Consumer-side handoff tokens for a frozen generation, deposited directly at LINK publication.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct FrozenLinkHandoff<T, S: SlotStorage<T>> {
    pub tracked link_right: ViewAt<LinkRight>,
    pub tracked link_share: Released<Frac<LiveLease<T, S>>>,
    pub tracked cell: ViewAt<<S as crate::queues::chunk::sealed::Sealed>::LinkCell>,
    pub tracked successor: AtomicPointsTo<*mut Chunk<T, S>>,
    pub ghost succ_stamp: nat,
    pub ghost succ_stored_at: ThreadView,
    pub tracked publication: Ghost<LinkPublication<Chunk<T, S>, Marker<S>>>,
    pub ghost next_gen: nat,
    pub ghost freeze_stamp: nat,
}

/// Objective nested-pair representation of `FrozenLinkHandoff` for `ObjectiveInvariant`.
pub(in crate::queues) type FrozenLinkHandoffParts<T, S> = (
    (ViewAt<LinkRight>, Released<Frac<LiveLease<T, S>>>),
    (
        (ViewAt<<S as crate::queues::chunk::sealed::Sealed>::LinkCell>, AtomicPointsTo<*mut Chunk<T, S>>),
        Ghost<(nat, ThreadView, LinkPublication<Chunk<T, S>, Marker<S>>, nat, nat)>,
    ),
);

impl<T, S: SlotStorage<T>> FrozenLinkHandoff<T, S> {
    pub(in crate::queues) open spec fn from_parts(parts: FrozenLinkHandoffParts<T, S>) -> Self {
        let ((link_right, link_share), ((cell, successor), meta)) = parts;
        let (succ_stamp, succ_stored_at, publication, next_gen, freeze_stamp) = meta@;
        Self {
            link_right, link_share, cell, successor, succ_stamp, succ_stored_at,
            publication: Ghost(publication), next_gen, freeze_stamp,
        }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: FrozenLinkHandoffParts<T, S>)
        ensures Self::from_parts(parts) == self,
    {
        (
            (self.link_right, self.link_share),
            (
                (self.cell, self.successor),
                Ghost((self.succ_stamp, self.succ_stored_at, self.publication@, self.next_gen, self.freeze_stamp)),
            ),
        )
    }

    pub(in crate::queues) proof fn unpack(tracked parts: FrozenLinkHandoffParts<T, S>) -> (tracked out: Self)
        ensures out == Self::from_parts(parts),
    {
        let tracked ((link_right, link_share), ((cell, successor), meta)) = parts;
        let ghost (succ_stamp, succ_stored_at, publication, next_gen, freeze_stamp) = meta@;
        Self {
            link_right, link_share, cell, successor, succ_stamp, succ_stored_at,
            publication: Ghost(publication), next_gen, freeze_stamp,
        }
    }
}

/// Next generation staged inside `LiveState` at LINK publication before `mp_finish_shared` reopens `tail`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct StagedNext<T, S: SlotStorage<T>> {
    pub ghost generation: nat,
    pub tracked fixed: Ghost<GenFixed<T, S>>,
    pub tracked instance: TicketInstance,
    pub tracked life: LiveLifeParts<T, S>,
    pub tracked successor: AtomicPointsTo<*mut Chunk<T, S>>,
    pub tracked consumer_start: Option<ViewAt<ConsumerGenStart<T, S>>>,
    pub ghost link_msg_view: ThreadView,
}

/// Objective nested-pair representation of `StagedNext` for `ObjectiveInvariant`.
pub(in crate::queues) type StagedNextParts<T, S> = (
    (Ghost<(nat, ThreadView)>, (Ghost<GenFixed<T, S>>, TicketInstance)),
    (LiveLifeParts<T, S>, (AtomicPointsTo<*mut Chunk<T, S>>, Option<ViewAt<ConsumerGenStart<T, S>>>)),
);

impl<T, S: SlotStorage<T>> StagedNext<T, S> {
    pub(in crate::queues) open spec fn from_parts(parts: StagedNextParts<T, S>) -> Self {
        let ((meta, (fixed, instance)), (life, (successor, consumer_start))) = parts;
        let (generation, link_msg_view) = meta@;
        Self { generation, fixed, instance, life, successor, consumer_start, link_msg_view }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: StagedNextParts<T, S>)
        ensures
            Self::from_parts(parts) == self,
            parts == ((Ghost((self.generation, self.link_msg_view)), (self.fixed, self.instance)),
                (self.life, (self.successor, self.consumer_start))),
    {
        ((Ghost((self.generation, self.link_msg_view)), (self.fixed, self.instance)),
            (self.life, (self.successor, self.consumer_start)))
    }

    pub(in crate::queues) proof fn unpack(tracked parts: StagedNextParts<T, S>) -> (tracked out: Self)
        ensures out == Self::from_parts(parts),
    {
        let tracked ((meta, (fixed, instance)), (life, (successor, consumer_start))) = parts;
        let ghost (generation, link_msg_view) = meta@;
        Self { generation, fixed, instance, life, successor, consumer_start, link_msg_view }
    }
}

/// Tracked state of one generation retained inside `LiveState.generations`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct GenEntry<T, S: SlotStorage<T>> {
    pub tracked fixed: Ghost<GenFixed<T, S>>,
    pub tracked instance: TicketInstance,
    pub tracked life: Option<LiveLifeParts<T, S>>,
    pub tracked retired: Option<RetiredLifeParts>,
    pub tracked link_point: Ghost<Option<AtomicPointsTo<Marker<S>>>>,
    pub tracked link_word: Option<AtomicPointsTo<Marker<S>>>,
    pub tracked successor: Option<AtomicPointsTo<*mut Chunk<T, S>>>,
    pub tracked consumer_start: Option<ViewAt<ConsumerGenStart<T, S>>>,
    pub tracked link_handoff: Option<FrozenLinkHandoffParts<T, S>>,
}

/// Objective nested-pair representation of `GenEntry` for `ObjectiveInvariant`.
pub(in crate::queues) type GenEntryParts<T, S> = (
    (Ghost<GenFixed<T, S>>, TicketInstance),
    (
        (
            (Option<LiveLifeParts<T, S>>, Option<RetiredLifeParts>),
            (Ghost<Option<AtomicPointsTo<Marker<S>>>>, Option<AtomicPointsTo<Marker<S>>>),
        ),
        (
            Option<AtomicPointsTo<*mut Chunk<T, S>>>,
            (Option<ViewAt<ConsumerGenStart<T, S>>>, Option<FrozenLinkHandoffParts<T, S>>),
        ),
    ),
);

impl<T, S: SlotStorage<T>> GenEntry<T, S> {
    pub(in crate::queues) open spec fn from_parts(parts: GenEntryParts<T, S>) -> Self {
        let ((fixed, instance), (((life, retired), (link_point, link_word)), (successor, (consumer_start, link_handoff)))) = parts;
        Self { fixed, instance, life, retired, link_point, link_word, successor, consumer_start, link_handoff }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: GenEntryParts<T, S>)
        ensures
            Self::from_parts(parts) == self,
            parts == ((self.fixed, self.instance),
                (((self.life, self.retired), (self.link_point, self.link_word)),
                    (self.successor, (self.consumer_start, self.link_handoff)))),
    {
        ((self.fixed, self.instance),
            (((self.life, self.retired), (self.link_point, self.link_word)),
                (self.successor, (self.consumer_start, self.link_handoff))))
    }

    pub(in crate::queues) proof fn unpack(tracked parts: GenEntryParts<T, S>) -> (tracked entry: Self)
        ensures entry == Self::from_parts(parts),
    {
        let tracked ((fixed, instance), (((life, retired), (link_point, link_word)), (successor, (consumer_start, link_handoff)))) = parts;
        Self { fixed, instance, life, retired, link_point, link_word, successor, consumer_start, link_handoff }
    }
}

/// Ghost snapshot for optional serial witnesses used in deterministic proof tests.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct LiveSnapshot<T, S: SlotStorage<T>> {
    pub tail: AtomicPointsTo<i64>,
    pub tails: MpTailHistory,
    pub epoch: AtomicPointsTo<i64>,
    pub epochs: MpEpochHistory,
    pub head: HeadRight,
    pub chunk: AtomicPointsTo<*mut Chunk<T, S>>,
    pub ledger: ChunkGenerations<T, S>,
    pub active_gen: nat,
    pub active_life: LiveSlots<T, S>,
}

pub(in crate::queues) type LiveWitness<T, S> = Option<GhostVar<LiveSnapshot<T, S>>>;
pub(in crate::queues) type LiveAuthority<T, S> = Option<GhostVarAuth<LiveSnapshot<T, S>>>;

/// Immutable protocol parameters for one live multi-producer queue.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) ghost struct LiveKey<T, S: SlotStorage<T>> {
    pub words: MpQueueWords,
    pub chunk_loc: CellId,
    pub slots: nat,
    pub first_gen: nat,
    pub first_tail_stamp: nat,
    pub first_epoch_stamp: nat,
    pub first_head_stamp: nat,
    pub first_pointer: *mut Chunk<T, S>,
    pub first_slots: Seq<S>,
    pub bounded_chunk: Option<AtomicPointsTo<*mut Chunk<T, S>>>,
    pub bounded_lease: Option<ChunkLease<T, S>>,
    pub base: ThreadView,
    pub tail_reads: TicketInstance,
    pub epoch_reads: TicketInstance,
    pub head_reads: TicketInstance,
    pub chunk_reads: TicketInstance,
    pub gen_log: TicketInstance,
    pub pub_log: TicketInstance,
    pub pub_slots: PubSlotsInstance,
    pub start_bounds: TicketInstance,
    pub head_bounds: TicketInstance,
    pub cycle: CycleInstance,
    pub ring: Option<RingInvariant<Chunk<T, S>>>,
    pub take_id: Option<Loc>,
    pub phase_id: Loc,
    pub consumer_id: Loc,
    pub cycle_floor_id: Loc,
    pub exchange_ns: int,
    pub observer: Option<Loc>,
    pub cursor_only: bool,
}

/// Shared objective state owned by `LiveShared<T, S>`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct LiveState<T, S: SlotStorage<T>> {
    pub tracked tail: AtomicPointsTo<i64>,
    pub tracked tails: Ghost<MpTailHistory>,
    pub tracked epoch: AtomicPointsTo<i64>,
    pub tracked epochs: Ghost<MpEpochHistory>,
    pub tracked head: HeadParts,
    pub tracked chunk_word: Option<AtomicPointsTo<*mut Chunk<T, S>>>,
    pub tracked ledger: Ghost<ChunkGenerations<T, S>>,
    pub tracked generations: Map<nat, GenEntryParts<T, S>>,
    pub tracked staged_next: Option<StagedNextParts<T, S>>,
    pub tracked pub_table: Ghost<Map<int, (nat, Loc, T, ThreadView)>>,
    pub tracked tail_reads_inst: TicketInstance,
    pub tracked tail_reads: ReadLog,
    pub tracked epoch_reads_inst: TicketInstance,
    pub tracked epoch_reads: ReadLog,
    pub tracked head_reads_inst: TicketInstance,
    pub tracked head_reads: ReadLog,
    pub tracked chunk_reads_inst: TicketInstance,
    pub tracked chunk_reads: ChunkReadLog<T, S>,
    pub tracked gen_log_inst: TicketInstance,
    pub tracked gen_log: GenLog<GenFixed<T, S>>,
    pub tracked pub_log_inst: TicketInstance,
    pub tracked pub_log: PubLog<T>,
    pub tracked pub_slots_inst: PubSlotsInstance,
    pub tracked pub_slots_map: PubSlotsMap,
    pub tracked published: CyclePublished,
    pub tracked start_bounds_inst: TicketInstance,
    pub tracked start_bounds: StartBoundLog,
    pub tracked head_bounds_inst: TicketInstance,
    pub tracked head_bounds: StartBoundLog,
    pub tracked cycle_inst: CycleInstance,
    pub tracked cycle_tail: CycleTail,
    pub tracked cycle_floor: CycleFloor,
    pub tracked cycle_next_id: CycleNextId,
    pub tracked cycle_active_seq: CycleActiveSeq,
    pub tracked cycle_retired_seq: CycleRetiredSeq,
    pub tracked take: Option<SideRight>,
    pub tracked phase_auth: GhostVarAuth<ResizePhase<T, S>>,
    pub tracked phase_var: Option<ResizePhaseTok<T, S>>,
    pub tracked consumer_auth: GhostVarAuth<ConsumerHeadState>,
    pub tracked cycle_floor_auth: GhostVarAuth<int>,
    pub tracked auth: LiveAuthority<T, S>,
}

/// Objective nested-pair representation of `LiveState` for `ObjectiveInvariant`.
pub(in crate::queues) type LiveStatePartsInner<T, S> = (
    (
        ((AtomicPointsTo<i64>, Ghost<MpTailHistory>), (AtomicPointsTo<i64>, Ghost<MpEpochHistory>)),
        (
            (HeadParts, Option<AtomicPointsTo<*mut Chunk<T, S>>>),
            (
                (Ghost<ChunkGenerations<T, S>>, Option<StagedNextParts<T, S>>),
                (Map<nat, GenEntryParts<T, S>>, Ghost<Map<int, (nat, Loc, T, ThreadView)>>),
            ),
        ),
    ),
    (
        (
            ((TicketInstance, ReadLog), (TicketInstance, ReadLog)),
            (
                ((TicketInstance, ReadLog), (TicketInstance, ChunkReadLog<T, S>)),
                (
                    ((TicketInstance, GenLog<GenFixed<T, S>>), (TicketInstance, PubLog<T>)),
                    ((PubSlotsInstance, (PubSlotsMap, CyclePublished)), ((TicketInstance, StartBoundLog), (TicketInstance, StartBoundLog))),
                ),
            ),
        ),
        (
            (
                ((CycleInstance, CycleTail), (CycleFloor, CycleNextId)),
                (CycleActiveSeq, CycleRetiredSeq),
            ),
            (
                (
                    Option<SideRight>,
                    (
                        (GhostVarAuth<ResizePhase<T, S>>, Option<ResizePhaseTok<T, S>>),
                        (GhostVarAuth<ConsumerHeadState>, GhostVarAuth<int>),
                    ),
                ),
                LiveAuthority<T, S>,
            ),
        ),
    ),
);

/// Optional objective state stored inside `LiveOptInv` (`Some` when active, `None` when inactive).
pub(in crate::queues) type LiveStateParts<T, S> = Option<LiveStatePartsInner<T, S>>;

impl<T, S: SlotStorage<T>> LiveState<T, S> {
    pub(in crate::queues) closed spec fn from_parts(parts: LiveStateParts<T, S>) -> Self {
        let (
            (((tail, tails), (epoch, epochs)), ((head, chunk_word), ((ledger, staged_next), (generations, pub_table)))),
            (
                (
                    ((tail_reads_inst, tail_reads), (epoch_reads_inst, epoch_reads)),
                    (
                        ((head_reads_inst, head_reads), (chunk_reads_inst, chunk_reads)),
                        (
                            ((gen_log_inst, gen_log), (pub_log_inst, pub_log)),
                            ((pub_slots_inst, (pub_slots_map, published)), ((start_bounds_inst, start_bounds), (head_bounds_inst, head_bounds))),
                        ),
                    ),
                ),
                (
                    (((cycle_inst, cycle_tail), (cycle_floor, cycle_next_id)), (cycle_active_seq, cycle_retired_seq)),
                    ((take, ((phase_auth, phase_var), (consumer_auth, cycle_floor_auth))), auth),
                ),
            ),
        ) = parts.unwrap();
        Self {
            tail, tails, epoch, epochs, head, chunk_word, ledger, generations, staged_next, pub_table,
            tail_reads_inst, tail_reads, epoch_reads_inst, epoch_reads, head_reads_inst, head_reads,
            chunk_reads_inst, chunk_reads, gen_log_inst, gen_log, pub_log_inst, pub_log,
            pub_slots_inst, pub_slots_map, published, start_bounds_inst, start_bounds, head_bounds_inst, head_bounds,
            cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq,
            take, phase_auth, phase_var, consumer_auth, cycle_floor_auth, auth,
        }
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: LiveStateParts<T, S>)
        ensures parts.is_some(), Self::from_parts(parts) == self,
    {
        Some((
            (((self.tail, self.tails), (self.epoch, self.epochs)),
                ((self.head, self.chunk_word), ((self.ledger, self.staged_next), (self.generations, self.pub_table)))),
            (
                (
                    ((self.tail_reads_inst, self.tail_reads), (self.epoch_reads_inst, self.epoch_reads)),
                    (
                        ((self.head_reads_inst, self.head_reads), (self.chunk_reads_inst, self.chunk_reads)),
                        (
                            ((self.gen_log_inst, self.gen_log), (self.pub_log_inst, self.pub_log)),
                            ((self.pub_slots_inst, (self.pub_slots_map, self.published)), ((self.start_bounds_inst, self.start_bounds), (self.head_bounds_inst, self.head_bounds))),
                        ),
                    ),
                ),
                (
                    (((self.cycle_inst, self.cycle_tail), (self.cycle_floor, self.cycle_next_id)),
                        (self.cycle_active_seq, self.cycle_retired_seq)),
                    ((self.take, ((self.phase_auth, self.phase_var), (self.consumer_auth, self.cycle_floor_auth))), self.auth),
                ),
            ),
        ))
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn unpack(tracked parts: LiveStateParts<T, S>) -> (tracked state: Self)
        requires parts.is_some(),
        ensures state == Self::from_parts(parts),
    {
        let tracked (
            (((tail, tails), (epoch, epochs)), ((head, chunk_word), ((ledger, staged_next), (generations, pub_table)))),
            (
                (
                    ((tail_reads_inst, tail_reads), (epoch_reads_inst, epoch_reads)),
                    (
                        ((head_reads_inst, head_reads), (chunk_reads_inst, chunk_reads)),
                        (
                            ((gen_log_inst, gen_log), (pub_log_inst, pub_log)),
                            ((pub_slots_inst, (pub_slots_map, published)), ((start_bounds_inst, start_bounds), (head_bounds_inst, head_bounds))),
                        ),
                    ),
                ),
                (
                    (((cycle_inst, cycle_tail), (cycle_floor, cycle_next_id)), (cycle_active_seq, cycle_retired_seq)),
                    ((take, ((phase_auth, phase_var), (consumer_auth, cycle_floor_auth))), auth),
                ),
            ),
        ) = parts.tracked_unwrap();
        Self {
            tail, tails, epoch, epochs, head, chunk_word, ledger, generations, staged_next, pub_table,
            tail_reads_inst, tail_reads, epoch_reads_inst, epoch_reads, head_reads_inst, head_reads,
            chunk_reads_inst, chunk_reads, gen_log_inst, gen_log, pub_log_inst, pub_log,
            pub_slots_inst, pub_slots_map, published, start_bounds_inst, start_bounds, head_bounds_inst, head_bounds,
            cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq,
            take, phase_auth, phase_var, consumer_auth, cycle_floor_auth, auth,
        }
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn extract_head(
        tracked self,
    ) -> (tracked out: (HeadParts, LiveStateNoHead<T, S>))
        ensures
            out.0 == self.head,
            out.1.matches(self),
    {
        let tracked Self {
            tail, tails, epoch, epochs, head, chunk_word, ledger, generations, staged_next, pub_table,
            tail_reads_inst, tail_reads, epoch_reads_inst, epoch_reads, head_reads_inst, head_reads,
            chunk_reads_inst, chunk_reads, gen_log_inst, gen_log, pub_log_inst, pub_log,
            pub_slots_inst, pub_slots_map, published, start_bounds_inst, start_bounds, head_bounds_inst, head_bounds,
            cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq,
            take, phase_auth, phase_var, consumer_auth, cycle_floor_auth, auth,
        } = self;
        let tracked rest = LiveStateNoHead {
            tail, tails, epoch, epochs, chunk_word, ledger, generations, staged_next, pub_table,
            tail_reads_inst, tail_reads, epoch_reads_inst, epoch_reads, head_reads_inst, head_reads,
            chunk_reads_inst, chunk_reads, gen_log_inst, gen_log, pub_log_inst, pub_log,
            pub_slots_inst, pub_slots_map, published, start_bounds_inst, start_bounds, head_bounds_inst, head_bounds,
            cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq,
            take, phase_auth, phase_var, consumer_auth, cycle_floor_auth, auth,
        };
        (head, rest)
    }

    #[verifier::spinoff_prover]
    pub(in crate::queues) proof fn restore_head(
        tracked head: HeadParts,
        tracked rest: LiveStateNoHead<T, S>,
        prior: Self,
    ) -> (tracked state: Self)
        requires rest.matches(prior),
        ensures state == (Self { head, ..prior }),
    {
        let tracked LiveStateNoHead {
            tail, tails, epoch, epochs, chunk_word, ledger, generations, staged_next, pub_table,
            tail_reads_inst, tail_reads, epoch_reads_inst, epoch_reads, head_reads_inst, head_reads,
            chunk_reads_inst, chunk_reads, gen_log_inst, gen_log, pub_log_inst, pub_log,
            pub_slots_inst, pub_slots_map, published, start_bounds_inst, start_bounds, head_bounds_inst, head_bounds,
            cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq,
            take, phase_auth, phase_var, consumer_auth, cycle_floor_auth, auth,
        } = rest;
        Self {
            tail, tails, epoch, epochs, head, chunk_word, ledger, generations, staged_next, pub_table,
            tail_reads_inst, tail_reads, epoch_reads_inst, epoch_reads, head_reads_inst, head_reads,
            chunk_reads_inst, chunk_reads, gen_log_inst, gen_log, pub_log_inst, pub_log,
            pub_slots_inst, pub_slots_map, published, start_bounds_inst, start_bounds, head_bounds_inst, head_bounds,
            cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq,
            take, phase_auth, phase_var, consumer_auth, cycle_floor_auth, auth,
        }
    }
}

/// Temporarily holds all fields of `LiveState` except `head` across an atomic head Release store.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct LiveStateNoHead<T, S: SlotStorage<T>> {
    pub tracked tail: AtomicPointsTo<i64>,
    pub tracked tails: Ghost<MpTailHistory>,
    pub tracked epoch: AtomicPointsTo<i64>,
    pub tracked epochs: Ghost<MpEpochHistory>,
    pub tracked chunk_word: Option<AtomicPointsTo<*mut Chunk<T, S>>>,
    pub tracked ledger: Ghost<ChunkGenerations<T, S>>,
    pub tracked generations: Map<nat, GenEntryParts<T, S>>,
    pub tracked staged_next: Option<StagedNextParts<T, S>>,
    pub tracked pub_table: Ghost<Map<int, (nat, Loc, T, ThreadView)>>,
    pub tracked tail_reads_inst: TicketInstance,
    pub tracked tail_reads: ReadLog,
    pub tracked epoch_reads_inst: TicketInstance,
    pub tracked epoch_reads: ReadLog,
    pub tracked head_reads_inst: TicketInstance,
    pub tracked head_reads: ReadLog,
    pub tracked chunk_reads_inst: TicketInstance,
    pub tracked chunk_reads: ChunkReadLog<T, S>,
    pub tracked gen_log_inst: TicketInstance,
    pub tracked gen_log: GenLog<GenFixed<T, S>>,
    pub tracked pub_log_inst: TicketInstance,
    pub tracked pub_log: PubLog<T>,
    pub tracked pub_slots_inst: PubSlotsInstance,
    pub tracked pub_slots_map: PubSlotsMap,
    pub tracked published: CyclePublished,
    pub tracked start_bounds_inst: TicketInstance,
    pub tracked start_bounds: StartBoundLog,
    pub tracked head_bounds_inst: TicketInstance,
    pub tracked head_bounds: StartBoundLog,
    pub tracked cycle_inst: CycleInstance,
    pub tracked cycle_tail: CycleTail,
    pub tracked cycle_floor: CycleFloor,
    pub tracked cycle_next_id: CycleNextId,
    pub tracked cycle_active_seq: CycleActiveSeq,
    pub tracked cycle_retired_seq: CycleRetiredSeq,
    pub tracked take: Option<SideRight>,
    pub tracked phase_auth: GhostVarAuth<ResizePhase<T, S>>,
    pub tracked phase_var: Option<ResizePhaseTok<T, S>>,
    pub tracked consumer_auth: GhostVarAuth<ConsumerHeadState>,
    pub tracked cycle_floor_auth: GhostVarAuth<int>,
    pub tracked auth: LiveAuthority<T, S>,
}

impl<T, S: SlotStorage<T>> LiveStateNoHead<T, S> {
    pub(in crate::queues) closed spec fn matches(self, state: LiveState<T, S>) -> bool {
        &&& self.tail == state.tail
        &&& self.tails == state.tails
        &&& self.epoch == state.epoch
        &&& self.epochs == state.epochs
        &&& self.chunk_word == state.chunk_word
        &&& self.ledger == state.ledger
        &&& self.generations == state.generations
        &&& self.staged_next == state.staged_next
        &&& self.pub_table == state.pub_table
        &&& self.tail_reads_inst == state.tail_reads_inst
        &&& self.tail_reads == state.tail_reads
        &&& self.epoch_reads_inst == state.epoch_reads_inst
        &&& self.epoch_reads == state.epoch_reads
        &&& self.head_reads_inst == state.head_reads_inst
        &&& self.head_reads == state.head_reads
        &&& self.chunk_reads_inst == state.chunk_reads_inst
        &&& self.chunk_reads == state.chunk_reads
        &&& self.gen_log_inst == state.gen_log_inst
        &&& self.gen_log == state.gen_log
        &&& self.pub_log_inst == state.pub_log_inst
        &&& self.pub_log == state.pub_log
        &&& self.pub_slots_inst == state.pub_slots_inst
        &&& self.pub_slots_map == state.pub_slots_map
        &&& self.published == state.published
        &&& self.start_bounds_inst == state.start_bounds_inst
        &&& self.start_bounds == state.start_bounds
        &&& self.head_bounds_inst == state.head_bounds_inst
        &&& self.head_bounds == state.head_bounds
        &&& self.cycle_inst == state.cycle_inst
        &&& self.cycle_tail == state.cycle_tail
        &&& self.cycle_floor == state.cycle_floor
        &&& self.cycle_next_id == state.cycle_next_id
        &&& self.cycle_active_seq == state.cycle_active_seq
        &&& self.cycle_retired_seq == state.cycle_retired_seq
        &&& self.take == state.take
        &&& self.phase_auth == state.phase_auth
        &&& self.phase_var == state.phase_var
        &&& self.consumer_auth == state.consumer_auth
        &&& self.cycle_floor_auth == state.cycle_floor_auth
        &&& self.auth == state.auth
    }
}

/// Exclusive custody held by the resizer between `mp_freeze_shared` and `mp_finish_shared`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct FreezeCustody<T, S: SlotStorage<T>> {
    pub tracked claim: ResizeClaim,
    pub tracked phase: ResizePhaseTok<T, S>,
    pub tracked take: SideRight,
    pub tracked share: Frac<LiveLease<T, S>>,
    pub tracked link_right: LinkRight,
    pub tracked cell: <S as crate::queues::chunk::sealed::Sealed>::LinkCell,
    pub tracked link_point: Ghost<AtomicPointsTo<Marker<S>>>,
    pub ghost vacant_stamp: nat,
    pub tracked successor: AtomicPointsTo<*mut Chunk<T, S>>,
    pub ghost successor_empty: nat,
    pub tracked head_read: HeadRead,
    pub tracked start_bound: StartBound,
    pub ghost old_gen: nat,
    pub ghost old_meta: GenFixed<T, S>,
}

/// State held temporarily outside `LiveState` while one slot publishes into generation `g`.
pub(in crate::queues) type LiveRest<T, S> = (
    LiveState<T, S>,
    Ghost<GenFixed<T, S>>,
    TicketInstance,
    Option<AtomicPointsTo<Marker<S>>>,
    Option<AtomicPointsTo<*mut Chunk<T, S>>>,
    Option<ViewAt<ConsumerGenStart<T, S>>>,
    Option<FrozenLinkHandoffParts<T, S>>,
);

/// Tracked payload carried into `Publisher::publish_mp_link` alongside `share`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpLinkPayload<T, S: SlotStorage<T>> {
    pub tracked phase: ResizePhaseTok<T, S>,
    pub tracked claim: ResizeClaim,
    pub tracked link_right: ViewAt<LinkRight>,
    pub tracked cell: ViewAt<<S as crate::queues::chunk::sealed::Sealed>::LinkCell>,
    pub tracked successor: AtomicPointsTo<*mut Chunk<T, S>>,
    pub tracked staged_link: StagedLink<Chunk<T, S>>,
    pub tracked life_new: LiveSlots<T, S>,
    pub tracked succ_new: AtomicPointsTo<*mut Chunk<T, S>>,
    pub tracked consumer_start_new: ViewAt<ConsumerGenStart<T, S>>,
    pub ghost old_gen: nat,
    pub ghost old_meta: GenFixed<T, S>,
    pub ghost new_gen: nat,
    pub ghost meta_new: GenFixed<T, S>,
    pub ghost vacant_stamp: nat,
    pub ghost succ_stamp: nat,
    pub ghost succ_stored_at: ThreadView,
    pub ghost staged_view: ThreadView,
    pub ghost link_point: AtomicPointsTo<Marker<S>>,
}

/// Intermediate state held across the atomic LINK Release store inside `publish_mp_link`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpLinkRest<T, S: SlotStorage<T>> {
    pub tracked state: LiveState<T, S>,
    pub tracked old_entry: GenEntry<T, S>,
    pub tracked phase: ResizePhaseTok<T, S>,
    pub tracked claim: ResizeClaim,
    pub tracked link_right: ViewAt<LinkRight>,
    pub tracked cell: ViewAt<<S as crate::queues::chunk::sealed::Sealed>::LinkCell>,
    pub tracked successor: AtomicPointsTo<*mut Chunk<T, S>>,
    pub tracked life_new: LiveSlots<T, S>,
    pub tracked succ_new: AtomicPointsTo<*mut Chunk<T, S>>,
    pub tracked consumer_start_new: ViewAt<ConsumerGenStart<T, S>>,
    pub ghost prior_state: LiveState<T, S>,
    pub ghost old_gen: nat,
    pub ghost old_meta: GenFixed<T, S>,
    pub ghost new_gen: nat,
    pub ghost meta_new: GenFixed<T, S>,
    pub ghost vacant_stamp: nat,
    pub ghost succ_stamp: nat,
    pub ghost succ_stored_at: ThreadView,
    pub ghost staged_view: ThreadView,
    pub ghost link_point: AtomicPointsTo<Marker<S>>,
}

/// Result returned out of `Publisher::publish_mp_link`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct MpLinkOut<T, S: SlotStorage<T>> {
    pub tracked phase: ResizePhaseTok<T, S>,
    pub tracked claim: ResizeClaim,
    pub ghost link_msg_view: ThreadView,
}

pub(in crate::queues) struct LiveMp;

pub(in crate::queues) struct LiveMpOpt;

pub(in crate::queues) type LiveOptInv<T, S> =
    ObjectiveInvariant<Option<LiveKey<T, S>>, LiveStateParts<T, S>, LiveMpOpt>;

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct LiveShared<T, S: SlotStorage<T>> {
    tracked inv: LiveOptInv<T, S>,
}

impl<T, S: SlotStorage<T>> LiveShared<T, S> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.inv.constant().is_some()
    }

    pub(in crate::queues) closed spec fn constant(&self) -> LiveKey<T, S> {
        self.inv.constant().unwrap()
    }

    pub(in crate::queues) closed spec fn namespace(&self) -> int {
        self.inv.namespace()
    }

    pub(in crate::queues) proof fn new(
        k: LiveKey<T, S>, tracked v: LiveStateParts<T, S>, ns: int,
    ) -> (tracked out: Self)
        requires LiveMp::inv(k, v),
        ensures out.constant() == k, out.namespace() == ns,
    {
        Self { inv: ObjectiveInvariant::new(Some(k), v, ns) }
    }

    /// An exclusive owner can end the invariant and recover all physical entries.
    /// Borrowed sessions cannot discharge this obligation.
    pub(in crate::queues) proof fn into_state(tracked self) -> (tracked state: LiveState<T, S>)
        ensures live_inv(self.constant(), state),
        opens_invariants [self.namespace()]
    {
        use_type_invariant(&self);
        let tracked parts = self.inv.into_inner();
        LiveState::unpack(parts)
    }

    pub(in crate::queues) proof fn objective(tracked &self)
        -> (tracked inv: &LiveOptInv<T, S>)
        ensures inv.constant() == Some(self.constant()), inv.namespace() == self.namespace(),
    {
        use_type_invariant(self);
        &self.inv
    }
}

pub(in crate::queues) proof fn inactive_live_inv<T, S: SlotStorage<T>>(ns: int)
    -> (tracked inv: LiveOptInv<T, S>)
    ensures
        inv.constant().is_none(),
        inv.namespace() == ns,
{
    ObjectiveInvariant::new(None, None, ns)
}

pub(in crate::queues) open spec fn witness_id<T, S: SlotStorage<T>>(w: LiveWitness<T, S>) -> Option<Loc> {
    if w.is_some() { Some(w.unwrap().id()) } else { None }
}

/// Every head write past a retired slot in `life` carries the view at which that slot was cleared.
pub(in crate::queues) open spec fn head_carries_vacated<T, S: SlotStorage<T>>(
    life: LiveSlots<T, S>, head: HeadRight,
) -> bool {
    forall |h: nat, i: usize|
        #![trigger head.positions()[h], life.vacated[i]]
        head.positions().contains_key(h) && i < life.key.slots()
        && life.key.first <= life.vacated[i].ticket
        && 2 * life.vacated[i].ticket < head.positions()[h]
        ==> head.word().hist().thread_view(h).contains(life.vacated[i].seen)
}

pub(in crate::queues) open spec fn gen_fixed_map<T, S: SlotStorage<T>>(
    gens: Map<nat, GenEntryParts<T, S>>,
) -> Map<nat, GenFixed<T, S>> {
    Map::new(gens.dom(), |g: nat| GenEntry::from_parts(gens[g]).fixed@)
}

pub(in crate::queues) open spec fn all_gen_fixed_map<T, S: SlotStorage<T>>(
    gens: Map<nat, GenEntryParts<T, S>>,
    staged: Option<StagedNextParts<T, S>>,
) -> Map<nat, GenFixed<T, S>> {
    match staged {
        None => gen_fixed_map(gens),
        Some(sn_parts) => {
            let sn = StagedNext::from_parts(sn_parts);
            gen_fixed_map(gens).insert(sn.generation, sn.fixed@)
        }
    }
}

pub(in crate::queues) open spec fn gen_frozen<T, S: SlotStorage<T>>(
    e: GenEntry<T, S>,
) -> Option<int> {
    match (e.life, e.retired) {
        (Some(lp), None) => Life::from_parts(lp).frozen,
        (None, Some(rp)) => Some(RetiredLife::from_parts(rp).frozen),
        _ => None,
    }
}

pub(in crate::queues) open spec fn gen_end<T, S: SlotStorage<T>>(
    e: GenEntry<T, S>,
) -> int {
    match (e.life, e.retired) {
        (Some(lp), None) => Life::from_parts(lp).end,
        (None, Some(rp)) => RetiredLife::from_parts(rp).frozen + 1,
        _ => 0,
    }
}

pub(in crate::queues) open spec fn mp_entry_right_valid<T, S: SlotStorage<T>>(
    entry: EntryRight,
    meta: GenFixed<T, S>,
    head_loc: CellId,
    view: ThreadView,
) -> bool {
    &&& entry.valid()
    &&& entry.word().loc() == meta.owner.1@.chunk_value().entry_location()
    &&& entry.initial_entered()
    &&& entry.entry().is_none()
    &&& (entry.owner() is None || entry.owner() == Some(head_loc))
    &&& view.contains(entry.reset_seen())
    &&& sees_latest(entry.word(), view, entry.latest())
}

pub(in crate::queues) proof fn mp_entry_right_monotonic<T, S: SlotStorage<T>>(
    entry: EntryRight,
    meta: GenFixed<T, S>,
    head_loc: CellId,
    earlier: ThreadView,
    later: ThreadView,
)
    requires
        mp_entry_right_valid(entry, meta, head_loc, earlier),
        later.contains(earlier),
    ensures
        mp_entry_right_valid(entry, meta, head_loc, later),
{
    ThreadView::contains_trans(later, earlier, entry.reset_seen());
    entry.word().get_timestamp_monotonic(later, earlier);
}

impl<T, S: SlotStorage<T>> LiveKey<T, S> {
    pub(in crate::queues) open spec fn valid(self) -> bool {
        &&& 2 <= self.slots <= MAX_SIZE
        &&& exists |shift: nat| shift <= 30 && self.slots == #[trigger] pow2(shift)
        &&& 0 < self.words.window() <= 2 * (self.slots as int - 1)
        &&& self.words.window() % 2 == 0
        &&& self.cycle.period() == TICKET_PERIOD
        &&& self.cycle.window() == self.words.window()
        &&& self.words.bounded() == self.ring.is_none()
        &&& self.words.bounded() == self.take_id.is_none()
        &&& self.words.bounded() == self.bounded_chunk.is_some()
        &&& self.words.bounded() == self.bounded_lease.is_some()
        &&& self.ring matches Some(r) ==> self.take_id == Some(r.constant().head_owner)
        &&& self.first_slots.len() == self.slots
        &&& self.bounded_chunk matches Some(bc) ==> {
            &&& bc.loc() == self.chunk_loc
            &&& bc.hist().is_singleton(self.first_gen, (self.first_pointer, bc.hist().thread_view(self.first_gen)))
        }
    }

    /// The chunk pointer has only its initial write. The lease owns the
    /// original slot array, including any padding beyond the requested size.
    pub(in crate::queues) open spec fn fixed_storage(self) -> bool {
        &&& self.words.bounded()
        &&& self.first_slots.len() == self.slots
        &&& self.bounded_chunk matches Some(word)
            && word.loc() == self.chunk_loc
            && word.hist().is_singleton(self.first_gen, (self.first_pointer, word.hist().thread_view(self.first_gen)))
        &&& self.bounded_lease matches Some(lease)
            && lease.binds(self.first_pointer)
            && lease.chunk_value().slot_values() == self.first_slots
    }

    pub(in crate::queues) open spec fn observer_ready(self, obs: CycleObserver, view: ThreadView) -> bool {
        &&& obs.token.instance_id() == self.cycle.id()
        &&& (0 as real) < obs_weight(obs.token) <= (1 as real)
        &&& view.contains(self.base)
        &&& match obs.anchor {
            None => obs_floor(obs.token) == 0,
            Some(hr) => {
                &&& observations::issued(hr, self.head_reads)
                &&& obs_floor(obs.token) <= hr.1@.1
                &&& view.contains(hr.1@.0.observation().seen)
            }
        }
    }

    pub(in crate::queues) open spec fn consumer_cursor_ready(
        self, cursor: ConsumerCursor<T, S>, view: ThreadView,
    ) -> bool {
        let c = cursor.head_tok@;
        let g = cursor.gen_receipt.1@.0;
        let meta = cursor.gen_receipt.1@.1;
        &&& cursor.head_tok.id() == self.consumer_id
        &&& observations::gen_issued(cursor.gen_receipt, self.gen_log)
        &&& g == c.gen_stamp
        &&& cursor.share matches Some(sh)
            && sh.valid(meta.share_id, remaining(self.slots))
            && sh.resource() == meta.owner
        &&& (self.words.bounded() ==> cursor.head_chunk.is_none() && cursor.entry.is_none() && cursor.give.is_none())
        &&& (!self.words.bounded() ==> {
            &&& cursor.head_chunk matches Some(hc) && *hc.value() == meta.pointer
            &&& cursor.entry matches Some(er) && mp_entry_right_valid(er, meta, self.words.head(), view)
            &&& cursor.give matches Some(gv)
                && self.ring matches Some(r)
                && gv.id() == r.constant().tail_owner
                && !gv@.pending
                && view.contains(gv@.view)
        })
        &&& cursor.reader.id() == meta.key.reader
        &&& cursor.reader@.consumed == c.gen_consumed
        &&& cursor.reader@.hold == Hold::Free
        &&& !c.word_loaned
        &&& c.word_loan_hist.is_none()
        &&& view.contains(cursor.reader@.floor)
        &&& view.contains(self.base)
        &&& view.contains(c.head_view)
        &&& view.contains(c.gen_cover_view)
        &&& view.contains(meta.owner.1@.initialized_at())
        &&& forall |i: usize| i < self.slots
            && #[trigger] c.gen_vacated.contains_key(i)
            ==> view.contains(c.gen_vacated[i].seen)
    }

    pub(in crate::queues) open spec fn consumer_cursor_borrowed(
        self, cursor: ConsumerCursor<T, S>, share: Frac<LiveLease<T, S>>, view: ThreadView,
    ) -> bool {
        let c = cursor.head_tok@;
        let g = cursor.gen_receipt.1@.0;
        let meta = cursor.gen_receipt.1@.1;
        &&& cursor.head_tok.id() == self.consumer_id
        &&& observations::gen_issued(cursor.gen_receipt, self.gen_log)
        &&& g == c.gen_stamp
        &&& cursor.share.is_none()
        &&& share.valid(meta.share_id, remaining(self.slots))
        &&& share.resource() == meta.owner
        &&& (self.words.bounded() ==> cursor.head_chunk.is_none() && cursor.entry.is_none() && cursor.give.is_none())
        &&& (!self.words.bounded() ==> {
            &&& cursor.head_chunk matches Some(hc) && *hc.value() == meta.pointer
            &&& cursor.entry matches Some(er) && mp_entry_right_valid(er, meta, self.words.head(), view)
            &&& cursor.give matches Some(gv)
                && self.ring matches Some(r)
                && gv.id() == r.constant().tail_owner
                && !gv@.pending
                && view.contains(gv@.view)
        })
        &&& cursor.reader.id() == meta.key.reader
        &&& cursor.reader@.consumed == c.gen_consumed
        &&& cursor.reader@.hold == Hold::Free
        &&& !c.word_loaned
        &&& c.word_loan_hist.is_none()
        &&& view.contains(cursor.reader@.floor)
        &&& view.contains(self.base)
        &&& view.contains(c.head_view)
        &&& view.contains(c.gen_cover_view)
        &&& view.contains(meta.owner.1@.initialized_at())
        &&& forall |i: usize| i < self.slots
            && #[trigger] c.gen_vacated.contains_key(i)
            ==> view.contains(c.gen_vacated[i].seen)
    }

    pub(in crate::queues) open spec fn tail_read_ok(self, read: TailRead, obs: CycleObserver) -> bool {
        let (ev, pos) = read.1@;
        &&& observations::issued(read, self.tail_reads)
        &&& ev.observation().word == self.words.tail()
        &&& ev.observation().seen.contains(self.base)
        &&& ev.observation().seen.contains(ev.observation().message)
        &&& obs_floor(obs.token) <= pos
        &&& represents(ev.observation().ticket, pos)
        &&& ev.observation().ticket & RESIZING == 0 ==> pos % 2 == 0
    }

    pub(in crate::queues) open spec fn epoch_read_ok(self, read: EpochRead, obs: CycleObserver) -> bool {
        let (ev, pos) = read.1@;
        &&& observations::issued(read, self.epoch_reads)
        &&& ev.observation().word == self.words.epoch()
        &&& ev.observation().seen.contains(self.base)
        &&& ev.observation().seen.contains(ev.observation().message)
        &&& obs_floor(obs.token) <= pos
        &&& represents(ev.observation().ticket, pos)
        &&& pos % 2 == 0
    }

    pub(in crate::queues) open spec fn head_read_ok(self, read: HeadRead, obs: CycleObserver) -> bool {
        let (ev, pos) = read.1@;
        &&& observations::issued(read, self.head_reads)
        &&& ev.observation().word == self.words.head()
        &&& ev.observation().seen.contains(self.base)
        &&& ev.observation().seen.contains(ev.observation().message)
        &&& obs_floor(obs.token) <= pos
        &&& represents(ev.observation().ticket, pos)
        &&& pos % 2 == 0
    }

    pub(in crate::queues) open spec fn sample_ready(
        self, sample: LiveSample<T, S>, obs: CycleObserver, seen: ThreadView,
    ) -> bool {
        let (tail_ev, tail_pos) = sample.tail.1@;
        let (epoch_ev, epoch_pos) = sample.epoch.1@;
        let (_chunk_stamp, _ptr, chunk_before) = sample.chunk.1@;
        &&& self.tail_read_ok(sample.tail, obs)
        &&& self.epoch_read_ok(sample.epoch, obs)
        &&& observations::chunk_issued(sample.chunk, self.chunk_reads)
        &&& tail_ev.observation().ticket & RESIZING == 0
        &&& tail_pos <= epoch_pos
        &&& epoch_ev.observation().seen.contains(tail_ev.observation().seen)
        &&& chunk_before.contains(tail_ev.observation().seen)
        &&& seen.contains(epoch_ev.observation().seen)
        &&& seen.contains(chunk_before)
    }

    pub(in crate::queues) open spec fn grant_ok(
        self, winner: TailReservation, generation: nat, meta: GenFixed<T, S>,
        index: int, granted: LiveGrant<T, S>, seen: ThreadView,
    ) -> bool {
        let (grant, cell, receipt) = granted;
        let slot = meta.key.index(index);
        &&& grant.issued_for(winner, generation)
        &&& grant.right().ticket.instance_id() == meta.key.registry
        &&& grant.right().position == index
        &&& grant.right().mark@.granted == seen
        &&& seen.contains(grant.right().mark@.seen)
        &&& grant.share().resource() == meta.owner
        &&& grant.share().valid(meta.share_id, remaining((slot + 1) as nat))
        &&& (meta.key.vacant)(slot, cell, grant.right().mark@.seen)
        &&& observations::gen_issued(receipt, self.gen_log)
        &&& receipt.1@ == (generation, meta)
    }

    pub(in crate::queues) open spec fn batch_ok(
        self, batch: LiveBatch<T, S>, pointer: *mut Chunk<T, S>, start_pos: int, count: int, seen: ThreadView,
    ) -> bool {
        let (winner, generation, meta, instance, grants) = batch;
        let meta = meta@;
        &&& instance == meta.instance
        &&& winner.interval() == (self.words.tail(), winner.interval().1, start_pos, start_pos + count)
        &&& start_pos % 2 == 0 && count % 2 == 0 && 0 < count
        &&& meta.pointer == pointer
        &&& meta.owner.1@.binds(pointer)
        &&& meta.owner.1@.chunk_value().slot_values().len() == self.slots
        &&& (self.words.bounded() ==> meta.owner.0.is_none() && self.bounded_lease == Some(meta.owner.1@))
        &&& (!self.words.bounded() ==> meta.owner.0 == Some(meta.owner.1@))
        &&& S::accepts(meta.key, meta.owner.1@.chunk_value().slot_values())
        &&& meta.key.slots() == self.slots
        &&& meta.instance.id() == meta.key.registry
        &&& seen.contains(meta.owner.1@.initialized_at())
        &&& forall |p: int| #[trigger] grants.contains_key(p) <==> start_pos <= 2 * p < start_pos + count
        &&& forall |p: int| #[trigger] grants.contains_key(p) ==> self.grant_ok(winner, generation@, meta, p, grants[p], seen)
    }
}

impl<T, S: SlotStorage<T>> LiveState<T, S> {
    pub(in crate::queues) open spec fn chunk_pt(self, key: LiveKey<T, S>) -> AtomicPointsTo<*mut Chunk<T, S>> {
        if key.words.bounded() { key.bounded_chunk.unwrap() } else { self.chunk_word.unwrap() }
    }

    pub(in crate::queues) open spec fn snapshot(self, key: LiveKey<T, S>) -> LiveSnapshot<T, S> {
        let g = self.ledger@.generation_at(self.tails@.tip());
        LiveSnapshot {
            tail: self.tail,
            tails: self.tails@,
            epoch: self.epoch,
            epochs: self.epochs@,
            head: HeadRight::from_parts(self.head),
            chunk: self.chunk_pt(key),
            ledger: self.ledger@,
            active_gen: g,
            active_life: match GenEntry::from_parts(self.generations[g]).life {
                Some(lp) => Life::from_parts(lp),
                None => arbitrary(),
            },
        }
    }
}

#[verifier::opaque]
pub(in crate::queues) open spec fn tail_views_monotone(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>,
) -> bool {
    forall |s1: nat, s2: nat|
        #[trigger] tails.positions().contains_key(s1)
        && #[trigger] tails.positions().contains_key(s2)
        && s1 <= s2
        ==> tail.hist().thread_view(s2).contains(tail.hist().thread_view(s1))
}

pub(in crate::queues) proof fn tail_views_monotone_at(
    tails: MpTailHistory, tail: AtomicPointsTo<i64>, s1: nat, s2: nat,
)
    requires
        tail_views_monotone(tails, tail),
        tails.positions().contains_key(s1),
        tails.positions().contains_key(s2),
        s1 <= s2,
    ensures
        tail.hist().thread_view(s2).contains(tail.hist().thread_view(s1)),
{
    reveal(tail_views_monotone);
}

pub(in crate::queues) open spec fn words_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    let head = HeadRight::from_parts(state.head);
    let chunk = state.chunk_pt(key);
    let tails = state.tails@;
    let epochs = state.epochs@;
    let ledger = state.ledger@;
    &&& state.tail.loc() == key.words.tail()
    &&& state.epoch.loc() == key.words.epoch()
    &&& head.valid() && head.word().loc() == key.words.head()
    &&& tails.valid(state.tail)
    &&& epochs.valid(state.epoch)
    &&& coherent(tails, state.tail, epochs, state.epoch, key.words.window() as int)
    &&& head_covered_live(tails, state.tail, epochs, state.epoch, key.words.window() as int, head)
    &&& (key.words.bounded() ==> state.chunk_word.is_none())
    &&& (!key.words.bounded() ==> state.chunk_word.is_some() && state.chunk_word.unwrap().loc() == key.chunk_loc)
    &&& ledger.valid(chunk, state.tail)
    &&& ledger.tail() == key.words.tail() && ledger.chunk() == key.chunk_loc
    &&& ledger.slots() == key.slots
    &&& ledger.tip() == tails.tip()
    &&& key.base.contains(ledger.base())
    &&& tails.positions().contains_key(key.first_tail_stamp)
    &&& tails.positions()[key.first_tail_stamp] == 0
    &&& forall |s: nat| #[trigger] tails.positions().contains_key(s) ==>
        (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f)
    &&& tail_views_monotone(tails, state.tail)
    &&& epochs.positions().contains_key(key.first_epoch_stamp)
    &&& epochs.positions()[key.first_epoch_stamp] == key.words.window()
    &&& forall |e: nat| #[trigger] epochs.positions().contains_key(e) ==> key.words.window() <= epochs.positions()[e]
    &&& head.positions().contains_key(key.first_head_stamp)
    &&& head.positions()[key.first_head_stamp] == 0
    &&& state.tail.get_timestamp(key.base) matches Some(f) && key.first_tail_stamp <= f
    &&& state.epoch.get_timestamp(key.base) matches Some(f) && key.first_epoch_stamp <= f
    &&& head.word().get_timestamp(key.base) matches Some(f) && key.first_head_stamp <= f
    &&& chunk.get_timestamp(key.base) matches Some(f) && key.first_gen <= f
    &&& ledger.has_tail(key.first_tail_stamp)
    &&& ledger.generation_at(key.first_tail_stamp) == key.first_gen
    &&& ledger.knows(key.first_gen)
    &&& ledger.identity(key.first_gen).binds(key.first_pointer)
    &&& ledger.identity(key.first_gen).chunk_value().slot_values() == key.first_slots
    &&& (key.bounded_lease matches Some(bl) ==> ledger.identity(key.first_gen) == bl)
    &&& (key.words.bounded() ==> {
        &&& state.tail.hist().value(tails.tip()) & RESIZING == 0
        &&& ledger.staged().is_none()
        &&& ledger.generation_at(tails.tip()) == key.first_gen
    })
}

pub(in crate::queues) open spec fn phase_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    let tails = state.tails@;
    let epochs = state.epochs@;
    let ledger = state.ledger@;
    let phase = state.phase_auth@;
    let tip = tails.tip();
    let tip_val = state.tail.hist().value(tip);
    let tip_pos = tails.positions()[tip];
    let frozen = tip_val & RESIZING != 0;
    let active_gen = ledger.generation_at(tip);
    &&& state.phase_auth.id() == key.phase_id
    &&& phase.frozen_at.is_some() == frozen
    &&& state.generations.contains_key(active_gen)
    &&& if !frozen {
        &&& tip_pos % 2 == 0
        &&& state.phase_var matches Some(pv) && pv.id() == key.phase_id && pv@ == phase
        &&& phase.freeze_stamp.is_none()
        &&& phase.freeze_ticket.is_none()
        &&& phase.freeze_view.is_none()
        &&& phase.freeze_epoch_stamp.is_none()
        &&& phase.freeze_link_point.is_none()
        &&& phase.freeze_successor_loc.is_none()
        &&& phase.freeze_meta.is_none()
        &&& phase.installed_epoch.is_none()
        &&& phase.staged_gen.is_none()
        &&& phase.staged_lease.is_none()
        &&& phase.staged_view.is_none()
        &&& phase.staged_meta.is_none()
        &&& phase.link_published.is_none()
        &&& state.staged_next.is_none()
        &&& ledger.staged().is_none()
        &&& phase.epoch_reuse_floor == 2 * GenEntry::from_parts(state.generations[active_gen]).fixed@.key.first
        &&& if key.words.bounded() {
            state.take.is_none()
        } else {
            &&& state.take.is_some()
            &&& state.take.unwrap().id() == key.take_id.unwrap()
            &&& !state.take.unwrap()@.pending
            &&& (key.base.contains(state.take.unwrap()@.view)
                || state.tail.hist().thread_view(tip).contains(state.take.unwrap()@.view))
        }
    } else {
        let l = phase.frozen_at.unwrap();
        let e_old = GenEntry::from_parts(state.generations[active_gen]);
        &&& !key.words.bounded()
        &&& state.phase_var.is_none()
        &&& state.take.is_none()
        &&& l % 2 == 0 && tip_pos == l + RESIZING
        &&& 1 <= tip && tails.positions().contains_key((tip - 1) as nat)
        &&& tails.positions()[(tip - 1) as nat] == l
        &&& state.tail.hist().value((tip - 1) as nat) & RESIZING == 0
        &&& state.tail.hist().thread_view(tip).contains(state.tail.hist().thread_view((tip - 1) as nat))
        &&& phase.freeze_stamp == Some(tip)
        &&& phase.freeze_ticket matches Some(ft) && tip_val == ft | RESIZING && ft & RESIZING == 0 && represents(ft, l)
        &&& phase.freeze_view == Some(state.tail.hist().thread_view(tip))
        &&& phase.freeze_epoch_stamp matches Some(es)
            && epochs.positions().contains_key(es)
            && epochs.positions()[es] == l
            && state.epoch.hist().get_value(es) == phase.freeze_ticket
            && (state.epoch.get_timestamp(state.tail.hist().thread_view(tip)) matches Some(ef) && es <= ef)
        &&& phase.freeze_link_point == e_old.link_point@
        &&& phase.freeze_successor_loc == Some(e_old.fixed@.owner.1@.chunk_value().successor_location())
        &&& phase.freeze_meta == Some(e_old.fixed@)
        &&& 2 * e_old.fixed@.key.first < l
        &&& ledger.staged() == phase.staged_gen
        &&& match phase.staged_gen {
            Some(sg) => {
                &&& active_gen < sg
                &&& ledger.knows(sg)
                &&& phase.staged_lease == Some(ledger.identity(sg))
                &&& phase.staged_view matches Some(sv)
                &&& state.chunk_word.unwrap().get_timestamp(sv) matches Some(sf) && sg <= sf
            },
            None => phase.staged_lease.is_none() && phase.staged_view.is_none(),
        }
        &&& match phase.installed_epoch {
            Some((e_inst, iv)) => {
                &&& e_inst == epochs.installed()
                &&& epochs.positions().contains_key(e_inst)
                &&& epochs.positions()[e_inst] == l + key.words.window()
                &&& state.epoch.get_timestamp(iv) matches Some(ef) && e_inst <= ef
                &&& phase.epoch_reuse_floor == l
            },
            None => {
                &&& phase.epoch_reuse_floor == 2 * e_old.fixed@.key.first
                &&& epochs.sees_install(state.epoch, state.tail.hist().thread_view(tip))
            },
        }
        &&& phase.link_published.is_some() == state.staged_next.is_some()
        &&& phase.staged_meta.is_some() == phase.link_published.is_some()
        &&& match phase.link_published {
            None => {
                &&& e_old.life.is_some()
                &&& e_old.retired.is_none()
                &&& e_old.link_word == e_old.link_point@
                &&& e_old.link_handoff.is_none()
            },
            Some(lmv) => {
                &&& phase.staged_gen matches Some(sg)
                &&& phase.installed_epoch matches Some((e_inst, iv))
                &&& state.staged_next matches Some(sn_parts) && {
                    let sn = StagedNext::from_parts(sn_parts);
                    let f = sn.fixed@;
                    let life = Life::from_parts(sn.life);
                    &&& sn.generation == sg
                    &&& phase.staged_meta == Some(f)
                    &&& !state.generations.contains_key(sg)
                    &&& sn.link_msg_view == lmv
                    &&& lmv.contains(key.base)
                    &&& lmv.contains(phase.freeze_view.unwrap())
                    &&& lmv.contains(state.tail.hist().thread_view((tip - 1) as nat))
                    &&& lmv.contains(iv)
                    &&& lmv.contains(phase.staged_view.unwrap())
                    &&& lmv.contains(f.key.initial)
                    &&& lmv.contains(f.owner.1@.initialized_at())
                    &&& (sn.successor.get_timestamp(lmv) matches Some(sf) && f.successor_empty <= sf)
                    &&& sn.instance == f.instance && life.instance == f.instance
                    &&& f.instance.id() == f.key.registry && f.instance.first() == f.key.first
                    &&& life.key == guarded_key(f.key, f.owner, f.share_id)
                    &&& life.valid() && life.loaned_word.is_none()
                    &&& life.consumed == l / 2 && life.end == l / 2 && life.frozen.is_none()
                    &&& life.floor == f.key.initial
                    &&& f.key.first == l / 2 && f.key.slots() == key.slots
                    &&& f.owner.0 == Some(f.owner.1@) && f.owner.1@ == ledger.identity(sg)
                    &&& f.owner.1@.binds(f.pointer)
                    &&& f.owner.1@.chunk_value().slot_values().len() == key.slots
                    &&& f.owner.1@.chunk_value().terminal_empty()
                    &&& f.owner.1@.chunk_value().recycle_view().is_none()
                    &&& S::accepts(f.key, f.owner.1@.chunk_value().slot_values())
                    &&& (forall |i: int| 0 <= i < key.slots ==>
                        #[trigger] f.key.cells[i] == S::physical_cell(f.owner.1@.chunk_value().slot_values()[i]))
                    &&& f.key.empty == S::link_vacancy() && S::is_link(f.key.link)
                    &&& f.born_tail_stamp == tip + 1
                    &&& f.born_epoch_stamp == e_inst
                    &&& sn.successor.loc() == f.owner.1@.chunk_value().successor_location()
                    &&& sn.successor.hist().is_max_timestamp(f.successor_empty)
                    &&& sn.successor.hist().get_value(f.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>())
                    &&& (sn.consumer_start.is_some() <==> state.consumer_auth@.gen_stamp < sg)
                    &&& (sn.consumer_start matches Some(cs) ==> {
                        &&& lmv.contains(cs.thread_view())
                        &&& cs.value().0.valid(f.share_id, remaining(key.slots))
                        &&& cs.value().0.resource() == f.owner
                        &&& cs.value().1.id() == f.key.reader
                        &&& cs.value().1@ == (Reader {
                            consumed: f.key.first, floor: f.key.initial,
                            hold: Hold::Free, taken: None, lent: None,
                        })
                        &&& mp_entry_right_valid(cs.value().2, f, key.words.head(), cs.thread_view())
                    })
                }
                &&& if state.consumer_auth@.gen_stamp <= active_gen {
                    &&& e_old.life.is_some()
                    &&& e_old.retired.is_none()
                    &&& e_old.link_handoff matches Some(lh_parts) && {
                        let lh = FrozenLinkHandoff::from_parts(lh_parts);
                        &&& lh.next_gen == sg
                        &&& lh.publication@.receipt().message_view == lmv
                    }
                    &&& e_old.link_word.is_some()
                } else {
                    &&& state.consumer_auth@.gen_stamp == sg
                    &&& e_old.life.is_none()
                    &&& e_old.retired.is_some()
                }
            },
        }
    }
}

pub(in crate::queues) open spec fn consumer_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    let head = HeadRight::from_parts(state.head);
    let g = state.ledger@.generation_at(state.tails@.tip());
    let c = state.consumer_auth@;
    &&& state.consumer_auth.id() == key.consumer_id
    &&& c.head_tip == head.tip()
    &&& c.head_pos == head.positions()[head.tip()]
    &&& sees_latest(head.word(), c.head_view, head.tip())
    &&& c.head_view.contains(key.base)
    &&& c.head_view.contains(head.word().hist().thread_view(head.tip()))
    &&& 2 * c.gen_consumed <= state.tails@.positions()[c.gen_cover_stamp]
    &&& view_covers_tail(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
        c.gen_cover_view, c.gen_cover_stamp,
    )
    &&& if state.generations.contains_key(c.gen_stamp) {
        let cg = GenEntry::from_parts(state.generations[c.gen_stamp]);
        &&& c.gen_stamp <= g
        &&& cg.life matches Some(cg_lp) && {
            let cg_life = Life::from_parts(cg_lp);
            &&& c.gen_consumed == cg_life.consumed
            &&& c.gen_vacated == cg_life.vacated
            &&& c.word_loaned == cg_life.loaned_word.is_some()
            &&& match cg_life.loaned_word {
                None => c.word_loan_hist.is_none(),
                Some((_, pt)) => c.word_loan_hist == Some((S::spsc_claim_history())(pt)),
            }
        }
        &&& cg.retired.is_none()
        &&& (c.gen_stamp < g ==> {
            &&& c.gen_consumed <= GenEntry::from_parts(state.generations[g]).fixed@.key.first
            &&& cg.link_handoff.is_some()
            &&& cg.link_word.is_some()
        })
    } else {
        &&& state.staged_next matches Some(sn_parts) && {
            let sn = StagedNext::from_parts(sn_parts);
            let sn_life = Life::from_parts(sn.life);
            &&& c.gen_stamp == sn.generation
            &&& g < sn.generation
            &&& sn.consumer_start.is_none()
            &&& c.gen_consumed == sn_life.consumed
            &&& c.gen_vacated == sn_life.vacated
            &&& !c.word_loaned
            &&& c.word_loan_hist.is_none()
        }
    }
    &&& forall |gx: nat| #[trigger] state.generations.contains_key(gx) && c.gen_stamp < gx ==>
        GenEntry::from_parts(state.generations[gx]).consumer_start.is_some()
}

#[verifier::opaque]
pub(in crate::queues) open spec fn gen_entry_valid_fields<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tail: AtomicPointsTo<i64>,
    tails: MpTailHistory,
    epoch: AtomicPointsTo<i64>,
    epochs: MpEpochHistory,
    ledger: ChunkGenerations<T, S>,
    generations: Map<nat, GenEntryParts<T, S>>,
    staged_next: Option<StagedNextParts<T, S>>,
    consumer_gen: nat,
    g: nat,
) -> bool {
    let e = GenEntry::from_parts(generations[g]);
    let f = e.fixed@;
    &&& g <= ledger.generation_at(tails.tip())
    &&& 0 <= f.key.first
    &&& e.instance == f.instance
    &&& f.instance.id() == f.key.registry && f.instance.first() == f.key.first
    &&& (e.life.is_some() <==> consumer_gen <= g)
    &&& (e.retired.is_some() <==> g < consumer_gen)
    &&& (e.consumer_start.is_some() <==> consumer_gen < g)
    &&& ledger.knows(g) && ledger.identity(g) == f.owner.1@
    &&& f.owner.1@.binds(f.pointer)
    &&& f.owner.1@.chunk_value().slot_values().len() == key.slots
    &&& (key.words.bounded() ==> f.owner.0.is_none())
    &&& (!key.words.bounded() ==> {
        &&& f.owner.0 == Some(f.owner.1@)
        &&& f.owner.1@.chunk_value().terminal_empty()
        &&& f.owner.1@.chunk_value().recycle_view().is_none()
    })
    &&& S::accepts(f.key, f.owner.1@.chunk_value().slot_values())
    &&& f.key.slots() == key.slots
    &&& forall |i: int| 0 <= i < key.slots ==>
        #[trigger] f.key.cells[i] == S::physical_cell(f.owner.1@.chunk_value().slot_values()[i])
    &&& f.key.empty == S::link_vacancy()
    &&& S::is_link(f.key.link)
    &&& (e.life matches Some(lp) ==> {
        let life = Life::from_parts(lp);
        &&& life.instance == f.instance
        &&& life.key == guarded_key(f.key, f.owner, f.share_id)
        &&& life.valid_with_link(e.link_point@)
        &&& (life.loaned_word.is_some() ==> g == consumer_gen)
        &&& (consumer_gen < g ==> life.consumed == f.key.first)
        &&& forall |p: int| #[trigger] life.marks.contains_key(p) && Some(p) != life.frozen ==> {
            &&& life.marks[p]@.granted.contains(f.key.initial)
            &&& exists |t: nat| #[trigger] tails.positions().contains_key(t)
                && 2 * (p + 1) <= tails.positions()[t]
                && view_covers_tail(
                    tails, tail, epochs, epoch, key.words.window() as int,
                    life.marks[p]@.granted, t,
                )
        }
    })
    &&& (e.retired matches Some(rp) ==> {
        let ret = RetiredLife::from_parts(rp);
        &&& ret.valid(f.key.registry, f.key.first)
        &&& f.key.first < ret.frozen
        &&& e.link_point@.is_some()
        &&& e.link_word.is_none()
        &&& e.link_handoff.is_none()
        &&& e.successor.is_none()
    })
    &&& tails.positions().contains_key(f.born_tail_stamp)
    &&& ledger.has_tail(f.born_tail_stamp)
    &&& ledger.generation_at(f.born_tail_stamp) == g
    &&& (g == key.first_gen ==> f.born_tail_stamp == key.first_tail_stamp && f.key.first == 0 && key.base.contains(f.key.initial))
    &&& (g != key.first_gen ==> {
        &&& tail.hist().value(f.born_tail_stamp) & RESIZING == 0
        &&& tails.positions()[f.born_tail_stamp] == 2 * f.key.first + INCREMENT
        &&& tail.hist().thread_view(f.born_tail_stamp).contains(f.key.initial)
        &&& tail.hist().thread_view(f.born_tail_stamp).contains(f.owner.1@.initialized_at())
    })
    &&& e.successor matches Some(succ) ==> {
        &&& succ.loc() == f.owner.1@.chunk_value().successor_location()
        &&& succ.hist().is_max_timestamp(f.successor_empty)
        &&& succ.hist().get_value(f.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>())
        &&& (g == key.first_gen ==> (succ.get_timestamp(key.base) matches Some(s) && f.successor_empty <= s))
        &&& (g != key.first_gen ==>
            (succ.get_timestamp(tail.hist().thread_view(f.born_tail_stamp)) matches Some(s) && f.successor_empty <= s))
    }
    &&& e.consumer_start matches Some(cs) ==> {
        &&& g != key.first_gen
        &&& tail.hist().thread_view(f.born_tail_stamp).contains(cs.thread_view())
        &&& cs.value().0.valid(f.share_id, remaining(key.slots))
        &&& cs.value().0.resource() == f.owner
        &&& cs.value().1.id() == f.key.reader
        &&& cs.value().1@ == (Reader { consumed: f.key.first, floor: f.key.initial, hold: Hold::Free, taken: None, lent: None })
        &&& mp_entry_right_valid(cs.value().2, f, key.words.head(), cs.thread_view())
    }
    &&& (e.link_point@.is_none() ==> e.link_word.is_none() && e.link_handoff.is_none())
    &&& (e.link_point@.is_some() ==> e.successor.is_none())
    &&& (e.link_handoff.is_some() ==> e.life.is_some() && e.link_point@.is_some() && e.link_word.is_some())
    &&& (e.life.is_some() && e.link_point@.is_some() ==> e.link_word.is_some())
    &&& (e.life.is_some() && e.link_point@.is_some() && e.link_handoff.is_none() ==> e.link_word == e.link_point@)
    &&& (g < ledger.generation_at(tails.tip()) && consumer_gen <= g ==> e.link_handoff.is_some())
    &&& e.link_handoff matches Some(lh_parts) ==> {
        let lh = FrozenLinkHandoff::from_parts(lh_parts);
        let lw = e.link_word.unwrap();
        let life = Life::from_parts(e.life.unwrap());
        let pub_msg = lh.publication@.receipt().message_view;
        &&& life.frozen matches Some(fr) && {
            let link_slot = f.key.index(fr);
            &&& e.link_point@.is_some()
            &&& g < lh.next_gen
            &&& lh.link_right.value().position == fr
            &&& pub_msg.contains(lh.link_right.thread_view())
            &&& loan::valid(lh.link_share)
            &&& loan::value(lh.link_share).valid(f.share_id, remaining((link_slot + 1) as nat))
            &&& loan::value(lh.link_share).resource() == f.owner
            &&& pub_msg.contains(lh.link_share.0.thread_view())
            &&& S::link_cell_vacant(f.owner.1@.chunk_value().slot_values(), link_slot, lh.cell.value())
            &&& pub_msg.contains(lh.cell.thread_view())
            &&& lh.successor.loc() == f.owner.1@.chunk_value().successor_location()
            &&& lh.successor.hist().is_max_timestamp(lh.succ_stamp)
            &&& (lh.successor.get_timestamp(lh.succ_stored_at) matches Some(sf) && lh.succ_stamp <= sf)
            &&& pub_msg.contains(lh.succ_stored_at)
            &&& tails.positions().contains_key(lh.freeze_stamp)
            &&& tails.positions()[lh.freeze_stamp] == 2 * fr + RESIZING
            &&& tail.hist().value(lh.freeze_stamp) & RESIZING != 0
            &&& 1 <= lh.freeze_stamp && tails.positions().contains_key((lh.freeze_stamp - 1) as nat)
            &&& tails.positions()[(lh.freeze_stamp - 1) as nat] == 2 * fr
            &&& tail.hist().value((lh.freeze_stamp - 1) as nat) & RESIZING == 0
            &&& pub_msg.contains(tail.hist().thread_view((lh.freeze_stamp - 1) as nat))
            &&& pub_msg.contains(tail.hist().thread_view(lh.freeze_stamp))
            &&& lw.loc() == f.key.cells[link_slot as int]
            &&& lh.publication@.recorded_by(lw)
            &&& S::is_link(lh.publication@.marker())
            &&& lw.hist().is_max_timestamp(lh.publication@.receipt().timestamp)
            &&& lw.writer_view(lh.publication@.receipt().timestamp) == pub_msg
            &&& (lw.get_timestamp(pub_msg) matches Some(lf) && lh.publication@.receipt().timestamp <= lf)
            &&& store_insert_history(
                e.link_point@.unwrap(), lw, lh.publication@.marker(),
                lh.publication@.receipt().timestamp, pub_msg,
            )
            &&& if generations.contains_key(lh.next_gen) {
                let next_e = GenEntry::from_parts(generations[lh.next_gen]);
                let next_f = next_e.fixed@;
                &&& next_f.key.first == fr
                &&& next_f.born_tail_stamp == lh.freeze_stamp + 1
                &&& lh.successor.hist().get_value(lh.succ_stamp) == Some(next_f.pointer)
                &&& pub_msg.contains(next_f.key.initial)
                &&& pub_msg.contains(next_f.owner.1@.initialized_at())
                &&& (next_e.consumer_start matches Some(cs) ==> pub_msg.contains(cs.thread_view()))
                &&& next_e.life matches Some(lp) && {
                    let next_life = Life::from_parts(lp);
                    &&& next_life.marks.contains_key(fr)
                    &&& next_life.marks[fr]@.granted.contains(pub_msg)
                }
                &&& tail.hist().thread_view(next_f.born_tail_stamp).contains(pub_msg)
                &&& (lw.get_timestamp(tail.hist().thread_view(next_f.born_tail_stamp)) matches Some(lf)
                    && lh.publication@.receipt().timestamp <= lf)
            } else {
                staged_next matches Some(sn_parts) && {
                    let sn = StagedNext::from_parts(sn_parts);
                    let next_f = sn.fixed@;
                    &&& sn.generation == lh.next_gen
                    &&& sn.link_msg_view == pub_msg
                    &&& next_f.key.first == fr
                    &&& next_f.born_tail_stamp == lh.freeze_stamp + 1
                    &&& lh.successor.hist().get_value(lh.succ_stamp) == Some(next_f.pointer)
                }
            }
        }
    }
}

pub(in crate::queues) open spec fn gen_entry_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat,
) -> bool {
    gen_entry_valid_fields(
        key, state.tail, state.tails@, state.epoch, state.epochs@,
        state.ledger@, state.generations, state.staged_next, state.consumer_auth@.gen_stamp, g,
    )
}

#[verifier::opaque]
pub(in crate::queues) open spec fn gen_intervals_valid<T, S: SlotStorage<T>>(
    generations: Map<nat, GenEntryParts<T, S>>,
) -> bool {
    forall |g1: nat, g2: nat|
        #[trigger] generations.contains_key(g1)
        && #[trigger] generations.contains_key(g2)
        && g1 < g2 ==> {
        let e1 = GenEntry::from_parts(generations[g1]);
        let f1 = e1.fixed@;
        let f2 = GenEntry::from_parts(generations[g2]).fixed@;
        &&& gen_frozen(e1) matches Some(fr)
        &&& f1.key.first < fr <= f2.key.first
        &&& gen_end(e1) == fr + 1
        &&& (e1.link_handoff matches Some(lh) ==> FrozenLinkHandoff::from_parts(lh).next_gen <= g2)
    }
}

/// A stored publication is covered by either the original writer or
/// the consumer that restored it after a refused transfer.
#[verifier::opaque]
pub(in crate::queues) open spec fn pub_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    generations: Map<nat, GenEntryParts<T, S>>,
    pub_table: Map<int, (nat, Loc, T, ThreadView)>,
    pub_slots_map: Map<int, (nat, Loc)>,
) -> bool {
    &&& pub_slots_map.dom() =~= pub_table.dom()
    &&& forall |p: int| #[trigger] pub_table.contains_key(p) ==> {
        let (g, mark_id, item, pub_view) = pub_table[p];
        &&& 0 <= p
        &&& pub_slots_map.contains_key(p)
        &&& pub_slots_map[p] == (g, mark_id)
        &&& generations.contains_key(g)
        &&& ({
            let eg = GenEntry::from_parts(generations[g]);
            let slot = eg.fixed@.key.index(p);
            match (eg.life, eg.retired) {
                (Some(lp), None) => {
                    let life = Life::from_parts(lp);
                    &&& eg.fixed@.key.first <= p < life.end
                    &&& (life.frozen matches Some(fr) ==> p < fr)
                    &&& life.marks.contains_key(p)
                    &&& life.marks[p].id() == mark_id
                    &&& pub_view.contains(life.marks[p]@.granted)
                    &&& !(life.state(p) is Claimed)
                    &&& (life.records.contains_key(p) ==> S::item(life.records[p].0) == item)
                    &&& (p == life.consumed ==> (life.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == item))
                    &&& (life.state(p) is Loaned ==> (life.messages[slot] matches Some(msg) && msg.message.contains(pub_view)))
                    &&& (life.state(p) is Published ==> {
                        let full = life.with_link_word(eg.link_point@);
                        &&& full.messages[slot] matches Some(msg)
                        &&& msg.message.contains(pub_view)
                        &&& (pub_view.contains(msg.message)
                            || (p == life.consumed && life.floor.contains(msg.message)))
                        &&& (
                            (full.all_points()[slot].get_timestamp(pub_view) matches Some(f) && msg.stamp <= f)
                            || (p == life.consumed
                                && (full.all_points()[slot].get_timestamp(life.floor) matches Some(f)
                                    && msg.stamp <= f))
                        )
                    })
                },
                (None, Some(rp)) => {
                    let ret = RetiredLife::from_parts(rp);
                    &&& eg.fixed@.key.first <= p < ret.frozen
                    &&& ret.marks.contains_key(p)
                    &&& ret.marks[p].id() == mark_id
                    &&& pub_view.contains(ret.marks[p]@.granted)
                },
                _ => false,
            }
        })
    }
    &&& forall |g: nat| #[trigger] generations.contains_key(g) ==> {
        let eg = GenEntry::from_parts(generations[g]);
        eg.life matches Some(lp) ==> {
            let life = Life::from_parts(lp);
            forall |p: int| #[trigger] life.marks.contains_key(p)
                && !(life.state(p) is Claimed)
                && Some(p) != life.frozen
                ==> pub_table.contains_key(p)
        }
    }
}

pub(in crate::queues) open spec fn active_gen_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    let tails = state.tails@;
    let ledger = state.ledger@;
    let tip = tails.tip();
    let frozen = state.tail.hist().value(tip) & RESIZING != 0;
    let g = ledger.generation_at(tip);
    let e = GenEntry::from_parts(state.generations[g]);
    let head = HeadRight::from_parts(state.head);
    &&& state.generations.contains_key(g)
    &&& if !frozen {
        &&& e.life matches Some(lp) && {
            let life = Life::from_parts(lp);
            &&& e.retired.is_none()
            &&& e.link_point@.is_none()
            &&& life.frozen.is_none()
            &&& 2 * life.end == tails.positions()[tip]
            &&& (!key.words.bounded() ==> e.successor.is_some())
            &&& head.positions()[head.tip()] <= 2 * life.consumed
            &&& head_carries_vacated(life, head)
        }
    } else {
        let l = state.phase_auth@.frozen_at.unwrap();
        &&& e.link_point@.is_some()
        &&& gen_frozen(e) == Some(l / 2)
        &&& gen_end(e) == l / 2 + 1
        &&& e.successor.is_none()
    }
}

#[verifier::opaque]
pub(in crate::queues) open spec fn tail_views_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tail: AtomicPointsTo<i64>,
    tails: MpTailHistory,
    ledger: ChunkGenerations<T, S>,
    generations: Map<nat, GenEntryParts<T, S>>,
) -> bool {
    forall |s: nat| #[trigger] tails.positions().contains_key(s)
        && tail.hist().value(s) & RESIZING == 0 ==> {
        let g = ledger.generation_at(s);
        let eg = GenEntry::from_parts(generations[g]);
        &&& ledger.has_tail(s)
        &&& generations.contains_key(g)
        &&& (g == key.first_gen || tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
        &&& (g == key.first_gen || eg.successor.is_none()
            || (eg.successor.unwrap().get_timestamp(tail.hist().thread_view(s)) matches Some(f)
                && eg.fixed@.successor_empty <= f))
    }
}

/// The bounded ring can have padding. Its initial epoch grants only the requested window.
#[verifier::opaque]
pub(in crate::queues) open spec fn initial_epoch_limit<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, first: int,
) -> int {
    let padded = first + 2 * (key.slots as int - 1);
    if key.words.bounded() && key.words.window() < padded {
        key.words.window() as int
    } else {
        first + 2 * (key.slots as int - 1)
    }
}

pub(in crate::queues) open spec fn epoch_reuse_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    let epochs = state.epochs@;
    let head = HeadRight::from_parts(state.head);
    forall |e: nat| #[trigger] epochs.positions().contains_key(e) ==> {
        epochs.positions()[e] <= initial_epoch_limit(key, state.phase_auth@.epoch_reuse_floor)
        || exists |h: nat| #[trigger] head.positions().contains_key(h)
            && epochs.positions()[e] <= head.positions()[h] + key.words.window()
            && state.epoch.hist().thread_view(e).contains(head.word().hist().thread_view(h))
            && seen_by(head.word(), state.epoch.hist().thread_view(e), h)
    }
}

/// A bounded epoch carries the release of the head used to extend it.
/// An acquire of that epoch makes that head, or a later one, a lower
/// bound for the producer's following head load.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn bounded_epoch_head_credit<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>, tracked epoch: &EpochRead,
    before: ThreadView, stamp: nat,
)
    requires
        live_inv(key, *state), key.words.bounded(),
        observations::issued(*epoch, key.epoch_reads),
        before.contains(epoch.1@.0.observation().seen),
        HeadRight::from_parts(state.head).positions().contains_key(stamp),
        0 <= HeadRight::from_parts(state.head).positions()[stamp],
        HeadRight::from_parts(state.head).word().get_timestamp(before) matches Some(f) && f <= stamp,
    ensures
        epoch.1@.1 <= HeadRight::from_parts(state.head).positions()[stamp] + key.words.window(),
{
    open_live_words(key, *state);
    observations::authenticate_word(
        &state.epoch_reads, &state.epoch_reads_inst, epoch, state.epoch, state.epochs@.positions(), before,
    );
    reveal(live_inv);
    reveal(initial_epoch_limit);
    let head = HeadRight::from_parts(state.head);
    let e = epoch.1@.0.observation().stamp;
    assert(epoch_reuse_valid(key, *state));
    if epoch.1@.1 > key.words.window() {
        let message = state.epoch.hist().thread_view(e);
        let h = choose |h: nat| #[trigger] head.positions().contains_key(h)
            && epoch.1@.1 <= head.positions()[h] + key.words.window()
            && message.contains(head.word().hist().thread_view(h))
            && seen_by(head.word(), message, h);
        assert(message == epoch.1@.0.observation().message);
        ThreadView::contains_trans(before, epoch.1@.0.observation().seen, message);
        head.word().get_timestamp_monotonic(before, message);
        assert(h <= stamp);
        assert(head.positions()[h] <= head.positions()[stamp]);
    }
}

#[verifier::opaque]
pub(in crate::queues) open spec fn head_bounds_valid(
    head_bounds_key: TicketInstance,
    head_bounds: StartBoundLog,
    head_bounds_inst: TicketInstance,
    head_word: AtomicPointsTo<i64>,
    head_positions: Map<nat, int>,
) -> bool {
    &&& head_bounds_inst == head_bounds_key
    &&& observations::start_bound_recorded(head_bounds, head_bounds_key, head_word, head_positions)
}

pub(in crate::queues) open spec fn logs_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    let head = HeadRight::from_parts(state.head);
    let chunk = state.chunk_pt(key);
    &&& state.tail_reads_inst == key.tail_reads
    &&& observations::recorded_map(state.tail_reads, key.tail_reads, state.tail, state.tails@.positions())
    &&& state.epoch_reads_inst == key.epoch_reads
    &&& observations::recorded_map(state.epoch_reads, key.epoch_reads, state.epoch, state.epochs@.positions())
    &&& state.head_reads_inst == key.head_reads
    &&& observations::recorded_map(state.head_reads, key.head_reads, head.word(), head.positions())
    &&& state.chunk_reads_inst == key.chunk_reads
    &&& observations::chunk_recorded(state.chunk_reads, key.chunk_reads, chunk)
    &&& state.gen_log_inst == key.gen_log
    &&& observations::gen_recorded(
        state.gen_log, key.gen_log, all_gen_fixed_map(state.generations, state.staged_next),
    )
    &&& state.pub_log_inst == key.pub_log
    &&& observations::pub_recorded(state.pub_log, key.pub_log, state.pub_table@)
    &&& state.pub_slots_inst == key.pub_slots
    &&& state.pub_slots_map.instance_id() == key.pub_slots.id()
    &&& state.published.instance_id() == key.cycle.id()
    &&& state.published.value() == state.pub_slots_map.value().dom()
    &&& state.start_bounds_inst == key.start_bounds
    &&& observations::start_bound_recorded(state.start_bounds, key.start_bounds, state.tail, state.tails@.positions())
    &&& head_bounds_valid(key.head_bounds, state.head_bounds, state.head_bounds_inst, head.word(), head.positions())
}

pub(in crate::queues) open spec fn cycle_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    &&& state.cycle_inst == key.cycle
    &&& state.cycle_tail.instance_id() == key.cycle.id()
    &&& state.cycle_tail.value() == state.tails@.positions()[state.tails@.tip()]
    &&& state.cycle_floor.instance_id() == key.cycle.id()
    &&& state.cycle_floor_auth.id() == key.cycle_floor_id
    &&& state.cycle_floor_auth@ == state.cycle_floor.value()
    &&& state.cycle_next_id.instance_id() == key.cycle.id()
    &&& state.cycle_active_seq.instance_id() == key.cycle.id()
    &&& state.cycle_retired_seq.instance_id() == key.cycle.id()
}

pub(in crate::queues) open spec fn observer_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    &&& state.auth.is_some() == key.observer.is_some()
    &&& state.auth matches Some(a) ==> a.id() == key.observer.unwrap()
        && (!key.cursor_only ==> a@ == state.snapshot(key))
        && (key.cursor_only ==> {
            let s = state.snapshot(key);
            &&& a@.tail == s.tail && a@.tails == s.tails
            &&& a@.epoch == s.epoch && a@.epochs == s.epochs
            &&& a@.head == s.head && a@.chunk == s.chunk && a@.ledger == s.ledger
            &&& a@.active_gen == s.active_gen
        })
}

#[verifier::opaque]
pub(in crate::queues) open spec fn live_inv<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    &&& key.valid()
    &&& words_valid(key, state)
    &&& phase_valid(key, state)
    &&& consumer_valid(key, state)
    &&& forall |g: nat| #[trigger] state.generations.contains_key(g) ==> gen_entry_valid(key, state, g)
    &&& gen_intervals_valid(state.generations)
    &&& super::fifo::complete(state.pub_table@, state.consumer_auth@.gen_consumed)
    &&& pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())
    &&& active_gen_valid(key, state)
    &&& tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)
    &&& epoch_reuse_valid(key, state)
    &&& logs_valid(key, state)
    &&& cycle_valid(key, state)
    &&& observer_valid(key, state)
}

impl<T, S: SlotStorage<T>> InvariantPredicate<LiveKey<T, S>, LiveStateParts<T, S>> for LiveMp {
    closed spec fn inv(key: LiveKey<T, S>, parts: LiveStateParts<T, S>) -> bool {
        parts.is_some() && live_inv(key, LiveState::from_parts(parts))
    }
}

impl<T, S: SlotStorage<T>> InvariantPredicate<Option<LiveKey<T, S>>, LiveStateParts<T, S>>
    for LiveMpOpt
{
    open spec fn inv(key: Option<LiveKey<T, S>>, parts: LiveStateParts<T, S>) -> bool {
        match key {
            Some(k) => LiveMp::inv(k, parts),
            None => parts.is_none(),
        }
    }
}

pub(in crate::queues) broadcast proof fn live_mp_inv_iff<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, parts: LiveStateParts<T, S>,
)
    ensures
        #[trigger] LiveMp::inv(key, parts)
            == (parts.is_some() && live_inv(key, LiveState::from_parts(parts))),
{}

/// Projects the leaf word, log, observer, phase, and consumer facts from an opaque `live_inv`
/// without exposing generation quantifiers to leaf atomic wrappers.
pub(in crate::queues) proof fn open_live_words<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    state: LiveState<T, S>,
)
    requires live_inv(key, state),
    ensures
        0 < key.words.window() <= 2 * (key.slots as int - 1),
        key.words.window() % 2 == 0,
        2 <= key.slots <= MAX_SIZE,
        state.tail.loc() == key.words.tail(),
        state.epoch.loc() == key.words.epoch(),
        HeadRight::from_parts(state.head).valid(),
        HeadRight::from_parts(state.head).word().loc() == key.words.head(),
        state.tails@.valid(state.tail),
        state.tail.hist().is_max_timestamp(state.tails@.tip()),
        state.tails@.positions().contains_key(state.tails@.tip()),
        state.epochs@.valid(state.epoch),
        state.epoch.hist().is_max_timestamp(state.epochs@.tip()),
        state.epochs@.positions().contains_key(state.epochs@.tip()),
        coherent(state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int),
        head_covered_live(state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, HeadRight::from_parts(state.head)),
        key.words.bounded() ==> state.chunk_word.is_none() && key.bounded_chunk.is_some(),
        !key.words.bounded() ==> state.chunk_word.is_some() && state.chunk_word.unwrap().loc() == key.chunk_loc,
        state.chunk_pt(key).loc() == key.chunk_loc,
        state.ledger@.valid(state.chunk_pt(key), state.tail),
        state.ledger@.tail() == key.words.tail() && state.ledger@.chunk() == key.chunk_loc,
        state.ledger@.slots() == key.slots && state.ledger@.tip() == state.tails@.tip(),
        key.base.contains(state.ledger@.base()),
        state.tail_reads_inst == key.tail_reads,
        observations::recorded_map(state.tail_reads, key.tail_reads, state.tail, state.tails@.positions()),
        state.epoch_reads_inst == key.epoch_reads,
        observations::recorded_map(state.epoch_reads, key.epoch_reads, state.epoch, state.epochs@.positions()),
        state.head_reads_inst == key.head_reads,
        observations::recorded_map(state.head_reads, key.head_reads, HeadRight::from_parts(state.head).word(), HeadRight::from_parts(state.head).positions()),
        state.chunk_reads_inst == key.chunk_reads,
        observations::chunk_recorded(state.chunk_reads, key.chunk_reads, state.chunk_pt(key)),
        state.start_bounds_inst == key.start_bounds,
        observations::start_bound_recorded(state.start_bounds, key.start_bounds, state.tail, state.tails@.positions()),
        state.head_bounds_inst == key.head_bounds,
        observations::start_bound_recorded(state.head_bounds, key.head_bounds, HeadRight::from_parts(state.head).word(), HeadRight::from_parts(state.head).positions()),
        state.phase_auth.id() == key.phase_id,
        state.consumer_auth.id() == key.consumer_id,
        state.cycle_floor_auth.id() == key.cycle_floor_id,
        state.cycle_floor_auth@ == state.cycle_floor.value(),
        state.auth.is_some() == key.observer.is_some(),
        state.auth matches Some(a) ==> a.id() == key.observer.unwrap()
            && (!key.cursor_only ==> a@ == state.snapshot(key))
            && (key.cursor_only ==> {
                let s = state.snapshot(key);
                &&& a@.tail == s.tail && a@.tails == s.tails
                &&& a@.epoch == s.epoch && a@.epochs == s.epochs
                &&& a@.head == s.head && a@.chunk == s.chunk && a@.ledger == s.ledger
                &&& a@.active_gen == s.active_gen
            }),
        state.phase_auth@.frozen_at.is_some() == (state.tail.hist().value(state.tails@.tip()) & RESIZING != 0),
        state.phase_auth@.frozen_at.is_some() ==> {
            let tip = state.tails@.tip();
            let l = state.phase_auth@.frozen_at.unwrap();
            &&& !key.words.bounded()
            &&& state.phase_auth@.freeze_stamp == Some(tip)
            &&& state.phase_auth@.freeze_view == Some(state.tail.hist().thread_view(tip))
            &&& l % 2 == 0 && state.tails@.positions()[tip] == l + RESIZING
            &&& 1 <= tip && state.tails@.positions().contains_key((tip - 1) as nat)
            &&& state.tails@.positions()[(tip - 1) as nat] == l
            &&& state.tail.hist().value((tip - 1) as nat) & RESIZING == 0
            &&& state.tail.hist().thread_view(tip).contains(state.tail.hist().thread_view((tip - 1) as nat))
            &&& (state.tail.get_timestamp(state.tail.hist().thread_view(tip)) matches Some(f) && tip <= f)
            &&& (state.phase_auth@.freeze_ticket matches Some(ft)
                && state.tail.hist().get(tip) == Some((ft | RESIZING, state.tail.hist().thread_view(tip)))
                && ft & RESIZING == 0 && represents(ft, l))
            &&& (state.phase_auth@.staged_gen matches Some(sg) ==> {
                &&& state.phase_auth@.staged_view matches Some(sv)
                &&& state.chunk_word.unwrap().get_timestamp(sv) matches Some(sf) && sg <= sf
            })
            &&& (state.phase_auth@.installed_epoch.is_none() ==>
                state.epochs@.sees_install(state.epoch, state.tail.hist().thread_view(tip)))
            &&& (state.phase_auth@.freeze_epoch_stamp matches Some(es)
                && state.epochs@.positions().contains_key(es)
                && state.epochs@.positions()[es] == l
                && state.epoch.hist().get_value(es) == state.phase_auth@.freeze_ticket
                && (state.epoch.get_timestamp(state.tail.hist().thread_view(tip)) matches Some(ef) && es <= ef))
        },
        state.consumer_auth@.head_tip == HeadRight::from_parts(state.head).tip(),
        state.consumer_auth@.head_pos == HeadRight::from_parts(state.head).positions()[HeadRight::from_parts(state.head).tip()],
        sees_latest(HeadRight::from_parts(state.head).word(), state.consumer_auth@.head_view, HeadRight::from_parts(state.head).tip()),
        state.consumer_auth@.head_view.contains(key.base),
        state.consumer_auth@.head_view.contains(HeadRight::from_parts(state.head).word().hist().thread_view(HeadRight::from_parts(state.head).tip())),
        2 * state.consumer_auth@.gen_consumed <= state.tails@.positions()[state.consumer_auth@.gen_cover_stamp],
        view_covers_tail(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            state.consumer_auth@.gen_cover_view, state.consumer_auth@.gen_cover_stamp,
        ),
        seen_by(state.tail, state.consumer_auth@.gen_cover_view, state.consumer_auth@.gen_cover_stamp),
        state.tail.get_timestamp(key.base) matches Some(f) && key.first_tail_stamp <= f,
        state.epoch.get_timestamp(key.base) matches Some(f) && key.first_epoch_stamp <= f,
        HeadRight::from_parts(state.head).word().get_timestamp(key.base) matches Some(f) && key.first_head_stamp <= f,
        state.chunk_pt(key).get_timestamp(key.base) matches Some(f) && key.first_gen <= f,
        forall |s: nat| #[trigger] state.tails@.positions().contains_key(s) ==>
            (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f),
{
    reveal(live_inv);
    reveal(head_bounds_valid);
    state.tails@.positions_cover(state.tail);
    state.epochs@.positions_cover(state.epoch);
    head_cover::view_covers_tail_seen(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
        state.consumer_auth@.gen_cover_view, state.consumer_auth@.gen_cover_stamp,
    );
}

/// Registers a tail read in `state.tail_reads` while preserving the opaque `live_inv`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn register_tail_read<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    evidence: crate::queues::sp_access::verus::TicketEvidence,
) -> (tracked out: TailRead)
    requires
        live_inv(key, *old(state)),
        evidence.recorded(old(state).tail, evidence.observation().seen),
        old(state).tails@.positions().contains_key(evidence.observation().stamp),
    ensures
        live_inv(key, *final(state)),
        observations::issued(out, key.tail_reads),
        out.1@ == (evidence, old(state).tails@.positions()[evidence.observation().stamp]),
{
    reveal(live_inv);
    observations::register_word(
        &mut state.tail_reads, &state.tail_reads_inst, state.tail, state.tails@.positions(), evidence,
    )
}

/// Registers an epoch read in `state.epoch_reads` while preserving the opaque `live_inv`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn register_epoch_read<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    evidence: crate::queues::sp_access::verus::TicketEvidence,
) -> (tracked out: EpochRead)
    requires
        live_inv(key, *old(state)),
        evidence.recorded(old(state).epoch, evidence.observation().seen),
        old(state).epochs@.positions().contains_key(evidence.observation().stamp),
    ensures
        live_inv(key, *final(state)),
        observations::issued(out, key.epoch_reads),
        out.1@ == (evidence, old(state).epochs@.positions()[evidence.observation().stamp]),
{
    reveal(live_inv);
    observations::register_word(
        &mut state.epoch_reads, &state.epoch_reads_inst, state.epoch, state.epochs@.positions(), evidence,
    )
}

/// Registers a head start bound `(start_view, load_ts, pos)` in `state.head_bounds` while preserving `live_inv`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn register_head_bound<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    start_view: ThreadView,
    load_ts: nat,
    pos: int,
) -> (tracked out: StartBound)
    requires
        live_inv(key, *old(state)),
        HeadRight::from_parts(old(state).head).word().get_timestamp(start_view) matches Some(floor)
            && floor <= load_ts,
        HeadRight::from_parts(old(state).head).word().hist().contains_timestamp(load_ts),
        HeadRight::from_parts(old(state).head).positions().contains_key(load_ts),
        HeadRight::from_parts(old(state).head).positions()[load_ts] == pos,
        HeadRight::from_parts(old(state).head).word().hist().value(load_ts) & RESIZING == 0,
    ensures
        live_inv(key, *final(state)),
        observations::start_bound_issued(out, key.head_bounds),
        out.1@ == (start_view, load_ts, pos),
{
    reveal(live_inv);
    reveal(head_bounds_valid);
    let ghost head = HeadRight::from_parts(state.head);
    observations::register_start_bound(
        &mut state.head_bounds, &state.head_bounds_inst, head.word(), head.positions(),
        start_view, load_ts, pos,
    )
}

/// Registers a head read in `state.head_reads` while preserving the opaque `live_inv`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn register_head_read<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    evidence: crate::queues::sp_access::verus::TicketEvidence,
) -> (tracked out: HeadRead)
    requires
        live_inv(key, *old(state)),
        evidence.recorded(HeadRight::from_parts(old(state).head).word(), evidence.observation().seen),
        HeadRight::from_parts(old(state).head).positions().contains_key(evidence.observation().stamp),
    ensures
        live_inv(key, *final(state)),
        observations::issued(out, key.head_reads),
        out.1@ == (evidence, HeadRight::from_parts(old(state).head).positions()[evidence.observation().stamp]),
{
    reveal(live_inv);
    let ghost head = HeadRight::from_parts(state.head);
    observations::register_word(
        &mut state.head_reads, &state.head_reads_inst, head.word(), head.positions(), evidence,
    )
}

/// Registers a relaxed chunk pointer read in `state.chunk_reads` while preserving `live_inv`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn register_chunk_read<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    pointer: *mut Chunk<T, S>,
    read: euhedral_weak_memory::atomic_weak::LoadData,
    before: ThreadView,
) -> (tracked out: ChunkRead<T, S>)
    requires
        live_inv(key, *old(state)),
        old(state).chunk_pt(key).hist().get_value(read.timestamp) == Some(pointer),
        old(state).chunk_pt(key).get_timestamp(before) matches Some(floor) && floor <= read.timestamp,
    ensures
        live_inv(key, *final(state)),
        observations::chunk_issued(out, key.chunk_reads),
        out.1@ == (read.timestamp, pointer, before),
{
    reveal(live_inv);
    let ghost cp = state.chunk_pt(key);
    observations::register_chunk(
        &mut state.chunk_reads, &state.chunk_reads_inst, cp, read.timestamp, pointer, before,
    )
}

/// Starts a live growing multi-producer invariant from `Core::start_mp` + `begin_vacant_life`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn start_live_growing<T, S: SlotStorage<T>>(
    words: MpQueueWords,
    chunk_loc: CellId,
    slots: nat,
    first_gen: nat,
    first_pointer: *mut Chunk<T, S>,
    first_slots: Seq<S>,
    ring: RingInvariant<Chunk<T, S>>,
    exchange_ns: int,
    ns: int,
    serial: bool,
    cursor_only: bool,
    tracked tail: AtomicPointsTo<i64>,
    tracked tails: MpTailHistory,
    tracked epoch: AtomicPointsTo<i64>,
    tracked epochs: MpEpochHistory,
    tracked head: HeadRight,
    tracked chunk: AtomicPointsTo<*mut Chunk<T, S>>,
    tracked ledger: ChunkGenerations<T, S>,
    tracked take: SideRight,
    tracked successor: AtomicPointsTo<*mut Chunk<T, S>>,
    successor_empty: nat,
    key0: Key<S>,
    owner0: LiveLease<T, S>,
    share_id0: Loc,
    tracked life0: LiveSlots<T, S>,
    tracked base_seen: ViewSeen,
) -> (tracked out: (LiveShared<T, S>, CycleGrant, CycleObserver, CycleFloorTok, ConsumerHeadTok, LiveGenReceipt<T, S>, LiveWitness<T, S>))
    requires
        2 <= slots <= MAX_SIZE,
        exists |shift: nat| shift <= 30 && slots == #[trigger] pow2(shift),
        0 < words.window() <= 2 * (slots as int - 1),
        words.window() % 2 == 0,
        !words.bounded(),
        tail.loc() == words.tail(), epoch.loc() == words.epoch(),
        head.valid(), head.word().loc() == words.head(),
        tails.valid(tail), epochs.valid(epoch),
        tails.positions() == Map::empty().insert(tails.tip(), 0int),
        epochs.installed() == epochs.tip(),
        epochs.positions() == Map::empty().insert(epochs.tip(), words.window() as int),
        head.positions().contains_key(head.tip()),
        head.positions()[head.tip()] == 0,
        tail.hist().value(tails.tip()) & RESIZING == 0,
        tail.get_timestamp(tail.hist().thread_view(tails.tip())) matches Some(f) && tails.tip() <= f,
        coherent(tails, tail, epochs, epoch, words.window() as int),
        head_covered(tails, tail, head),
        chunk.loc() == chunk_loc,
        ledger.valid(chunk, tail),
        ledger.tail() == words.tail(), ledger.chunk() == chunk_loc,
        ledger.slots() == slots, ledger.tip() == tails.tip(), ledger.staged().is_none(),
        ledger.generation_at(tails.tip()) == first_gen,
        ledger.knows(first_gen), ledger.identity(first_gen) == owner0.1@,
        owner0.0 == Some(owner0.1@),
        owner0.1@.binds(first_pointer),
        owner0.1@.chunk_value().slot_values() == first_slots,
        owner0.1@.chunk_value().terminal_empty(),
        owner0.1@.chunk_value().recycle_view().is_none(),
        first_slots.len() == slots,
        base_seen@.contains(ledger.base()),
        base_seen@.contains(key0.initial),
        base_seen@.contains(owner0.1@.initialized_at()),
        sees_latest(tail, base_seen@, tails.tip()),
        sees_latest(epoch, base_seen@, epochs.tip()),
        sees_latest(head.word(), base_seen@, head.tip()),
        base_seen@.contains(tail.hist().thread_view(tails.tip())),
        base_seen@.contains(head.word().hist().thread_view(head.tip())),
        sees_latest(chunk, base_seen@, first_gen),
        take.id() == ring.constant().head_owner, !take@.pending,
        base_seen@.contains(take@.view),
        successor.loc() == owner0.1@.chunk_value().successor_location(),
        successor.hist().is_max_timestamp(successor_empty),
        successor.hist().get_value(successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>()),
        sees_latest(successor, base_seen@, successor_empty),
        S::accepts(key0, first_slots),
        key0.first == 0, key0.slots() == slots,
        forall |i: int| 0 <= i < slots ==> #[trigger] key0.cells[i] == S::physical_cell(first_slots[i]),
        key0.empty == S::link_vacancy(), S::is_link(key0.link),
        life0.valid(), life0.key == guarded_key(key0, owner0, share_id0),
        life0.consumed == 0, life0.end == 0, life0.frozen.is_none(),
        life0.floor == key0.initial,
    ensures
        out.0.namespace() == ns,
        out.0.constant().exchange_ns == exchange_ns,
        out.0.constant().words == words,
        out.0.constant().chunk_loc == chunk_loc,
        out.0.constant().slots == slots,
        out.0.constant().first_gen == first_gen,
        out.0.constant().first_tail_stamp == tails.tip(),
        out.0.constant().first_epoch_stamp == epochs.tip(),
        out.0.constant().first_head_stamp == head.tip(),
        out.0.constant().first_pointer == first_pointer,
        out.0.constant().first_slots == first_slots,
        out.0.constant().base == base_seen@,
        out.0.constant().ring == Some(ring),
        out.0.constant().take_id == Some(ring.constant().head_owner),
        out.0.constant().observer == witness_id(out.6),
        out.0.constant().cursor_only == cursor_only,
        granted(out.1, out.0.constant().cycle.id(), TICKET_PERIOD - 1 - words.window()),
        out.0.constant().observer_ready(out.2, base_seen@),
        obs_id(out.2.token) == 0,
        obs_floor(out.2.token) == 0,
        obs_weight(out.2.token) == (1 as real),
        out.2.anchor.is_none(),
        out.3.id() == out.0.constant().cycle_floor_id,
        out.3@ == 0,
        out.4.id() == out.0.constant().consumer_id,
        out.4@ == (ConsumerHeadState {
            head_tip: head.tip(), head_pos: 0, head_view: base_seen@,
            gen_stamp: first_gen, gen_consumed: 0, gen_vacated: life0.vacated,
            gen_cover_stamp: tails.tip(), gen_cover_view: base_seen@, word_loaned: false,
            word_loan_hist: None,
        }),
        observations::gen_issued(out.5, out.0.constant().gen_log),
        out.5.1@.0 == first_gen,
        out.5.1@.1 == (GenFixed {
            key: key0, owner: owner0, share_id: share_id0, instance: life0.instance,
            pointer: first_pointer, born_tail_stamp: tails.tip(), born_epoch_stamp: epochs.tip(),
            successor_empty,
        }),
        out.6.is_some() == serial,
        serial ==> out.6.unwrap()@ == (LiveSnapshot {
            tail, tails, epoch, epochs, head, chunk, ledger,
            active_gen: first_gen, active_life: life0,
        }),
{
    reveal(initial_epoch_limit);
    let tracked (tail_reads_inst, tail_reads_next) = empty_tickets(0);
    let tracked (epoch_reads_inst, epoch_reads_next) = empty_tickets(0);
    let tracked (head_reads_inst, head_reads_next) = empty_tickets(0);
    let tracked (chunk_reads_inst, chunk_reads_next) = empty_tickets(0);
    let tracked (gen_log_inst, gen_log_next) = empty_tickets(0);
    let tracked (pub_log_inst, pub_log_next) = empty_tickets(0);
    let tracked (pub_slots_inst, pub_slots_map) = start_pub_slots();
    let tracked (start_bounds_inst, start_bounds_next) = empty_tickets(0);
    let tracked (head_bounds_inst, head_bounds_next) = empty_tickets(0);
    let tracked (cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq, budget, published) =
        start_cycle_budget(words.window() as int, 0);
    let ghost init_phase = ResizePhase::<T, S> {
        frozen_at: None, freeze_stamp: None, freeze_ticket: None, freeze_view: None,
        freeze_epoch_stamp: None, freeze_link_point: None, freeze_successor_loc: None, freeze_meta: None,
        installed_epoch: None, staged_gen: None, staged_lease: None, staged_view: None,
        staged_meta: None, link_published: None, epoch_reuse_floor: 0,
    };
    let tracked (phase_auth, phase_var) = GhostVarAuth::new(init_phase);
    let tracked (consumer_auth, consumer_tok) = GhostVarAuth::new(ConsumerHeadState {
        head_tip: head.tip(), head_pos: 0, head_view: base_seen@,
        gen_stamp: first_gen, gen_consumed: 0, gen_vacated: life0.vacated,
        gen_cover_stamp: tails.tip(), gen_cover_view: base_seen@, word_loaned: false,
        word_loan_hist: None,
    });
    let tracked (cycle_floor_auth, cycle_floor_tok) = GhostVarAuth::new(0int);
    let ghost fixed0 = GenFixed {
        key: key0, owner: owner0, share_id: share_id0, instance: life0.instance,
        pointer: first_pointer, born_tail_stamp: tails.tip(), born_epoch_stamp: epochs.tip(),
        successor_empty,
    };
    let tracked life_inst = life0.instance.clone();
    let tracked life_parts = life0.pack();
    let tracked mut generations = Map::<nat, GenEntryParts<T, S>>::tracked_empty();
    let tracked entry0 = GenEntry {
        fixed: Ghost(fixed0), instance: life_inst, life: Some(life_parts), retired: None,
        link_point: Ghost(None), link_word: None, successor: Some(successor),
        consumer_start: None, link_handoff: None,
    };
    generations.tracked_insert(first_gen, entry0.pack());
    let ghost snap = LiveSnapshot {
        tail, tails, epoch, epochs, head, chunk, ledger,
        active_gen: first_gen, active_life: life0,
    };
    let tracked (auth, witness) = if serial {
        let tracked (a, w) = GhostVarAuth::new(snap);
        (Some(a), Some(w))
    } else { (None, None) };
    let ghost key = LiveKey {
        words, chunk_loc, slots, first_gen,
        first_tail_stamp: tails.tip(), first_epoch_stamp: epochs.tip(), first_head_stamp: head.tip(),
        first_pointer, first_slots, bounded_chunk: None, bounded_lease: None, base: base_seen@,
        tail_reads: tail_reads_inst, epoch_reads: epoch_reads_inst,
        head_reads: head_reads_inst, chunk_reads: chunk_reads_inst,
        gen_log: gen_log_inst, pub_log: pub_log_inst, pub_slots: pub_slots_inst,
        start_bounds: start_bounds_inst, head_bounds: head_bounds_inst, cycle: cycle_inst, ring: Some(ring),
        take_id: Some(ring.constant().head_owner), phase_id: phase_auth.id(),
        consumer_id: consumer_auth.id(), cycle_floor_id: cycle_floor_auth.id(), exchange_ns,
        observer: witness_id(witness), cursor_only,
    };
    let tracked mut gen_log: GenLog<GenFixed<T, S>> = (gen_log_next, Map::tracked_empty());
    let ghost gmap = gen_fixed_map(generations);
    let tracked first_gen_receipt = observations::register_gen(&mut gen_log, &gen_log_inst, gmap, first_gen, fixed0);
    let tracked mut state = LiveState {
        tail, tails: Ghost(tails), epoch, epochs: Ghost(epochs), head: head.pack(),
        chunk_word: Some(chunk), ledger: Ghost(ledger), generations, staged_next: None,
        pub_table: Ghost(Map::empty()),
        tail_reads_inst, tail_reads: (tail_reads_next, Map::tracked_empty()),
        epoch_reads_inst, epoch_reads: (epoch_reads_next, Map::tracked_empty()),
        head_reads_inst, head_reads: (head_reads_next, Map::tracked_empty()),
        chunk_reads_inst, chunk_reads: (chunk_reads_next, Map::tracked_empty()),
        gen_log_inst, gen_log,
        pub_log_inst, pub_log: (pub_log_next, Map::tracked_empty()),
        pub_slots_inst, pub_slots_map, published,
        start_bounds_inst, start_bounds: (start_bounds_next, Map::tracked_empty()),
        head_bounds_inst, head_bounds: (head_bounds_next, Map::tracked_empty()),
        cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq,
        take: Some(take), phase_auth, phase_var: Some(phase_var), consumer_auth, cycle_floor_auth, auth,
    };
    let tracked init_tok = state.cycle_inst.enter_initial(
        0, &state.cycle_floor, &mut state.cycle_next_id, &mut state.cycle_active_seq,
    );
    let tracked obs = CycleObserver { token: init_tok, anchor: None };
    assert(key.valid());
    ledger.tip_has_tail(chunk, tail);
    assert(words_valid(key, state)) by {
        reveal(tail_views_monotone);
        assert(HeadRight::from_parts(state.head) == head);
        assert(state.chunk_pt(key) == chunk);
        assert forall |s: nat| #[trigger] tails.positions().contains_key(s) implies
            (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f) by {
            assert(s == tails.tip());
        };
        head_covered_live_from_covered(tails, state.tail, epochs, state.epoch, words.window() as int, head);
    };
    assert(phase_valid(key, state));
    assert(consumer_valid(key, state)) by {
        view_covers_tail_from_message(tails, state.tail, epochs, state.epoch, words.window() as int, base_seen@, tails.tip());
    };
    assert(gen_entry_valid(key, state, first_gen)) by { reveal(gen_entry_valid_fields); };
    assert(gen_intervals_valid(state.generations)) by { reveal(gen_intervals_valid); };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by { reveal(pub_valid); };
    super::fifo::start::<T>();
    assert(head_carries_vacated(life0, head)) by {
        assert forall |h: nat, i: usize|
            #![trigger head.positions()[h], life0.vacated[i]]
            head.positions().contains_key(h) && i < life0.key.slots()
            && life0.key.first <= life0.vacated[i].ticket
            && 2 * life0.vacated[i].ticket < head.positions()[h]
            implies head.word().hist().thread_view(h).contains(life0.vacated[i].seen) by {
            assert(head.word().hist().contains_timestamp(h));
            assert(h <= head.tip());
            if h < head.tip() {
                assert(head.positions()[h] <= head.positions()[head.tip()]);
            }
            assert(head.positions()[h] <= 0);
        };
    };
    assert(active_gen_valid(key, state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by { reveal(tail_views_valid); };
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state)) by { reveal(head_bounds_valid); };
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
    reveal(live_inv);
    assert(live_inv(key, state));
    (LiveShared::new(key, state.pack(), ns), budget, obs, cycle_floor_tok, consumer_tok, first_gen_receipt, witness)
}

/// Starts a live bounded stationary multi-producer invariant from `Core::start_bounded_mp`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn start_live_bounded<T, S: SlotStorage<T>>(
    words: MpQueueWords,
    chunk_loc: CellId,
    slots: nat,
    first_gen: nat,
    first_pointer: *mut Chunk<T, S>,
    first_slots: Seq<S>,
    bounded_chunk: AtomicPointsTo<*mut Chunk<T, S>>,
    exchange_ns: int,
    ns: int,
    serial: bool,
    cursor_only: bool,
    tracked tail: AtomicPointsTo<i64>,
    tracked tails: MpTailHistory,
    tracked epoch: AtomicPointsTo<i64>,
    tracked epochs: MpEpochHistory,
    tracked head: HeadRight,
    tracked ledger: ChunkGenerations<T, S>,
    key0: Key<S>,
    owner0: LiveLease<T, S>,
    share_id0: Loc,
    tracked life0: LiveSlots<T, S>,
    tracked base_seen: ViewSeen,
) -> (tracked out: (LiveShared<T, S>, CycleGrant, CycleObserver, CycleFloorTok, ConsumerHeadTok, LiveGenReceipt<T, S>, LiveWitness<T, S>))
    requires
        2 <= slots <= MAX_SIZE,
        exists |shift: nat| shift <= 30 && slots == #[trigger] pow2(shift),
        0 < words.window() <= 2 * (slots as int - 1),
        words.window() % 2 == 0,
        words.bounded(),
        tail.loc() == words.tail(), epoch.loc() == words.epoch(),
        head.valid(), head.word().loc() == words.head(),
        tails.valid(tail), epochs.valid(epoch),
        tails.positions() == Map::empty().insert(tails.tip(), 0int),
        epochs.installed() == epochs.tip(),
        epochs.positions() == Map::empty().insert(epochs.tip(), words.window() as int),
        head.positions().contains_key(head.tip()),
        head.positions()[head.tip()] == 0,
        tail.hist().value(tails.tip()) & RESIZING == 0,
        tail.get_timestamp(tail.hist().thread_view(tails.tip())) matches Some(f) && tails.tip() <= f,
        coherent(tails, tail, epochs, epoch, words.window() as int),
        head_covered(tails, tail, head),
        bounded_chunk.loc() == chunk_loc,
        bounded_chunk.hist().is_singleton(first_gen, (first_pointer, bounded_chunk.hist().thread_view(first_gen))),
        ledger.valid(bounded_chunk, tail),
        ledger.tail() == words.tail(), ledger.chunk() == chunk_loc,
        ledger.slots() == slots, ledger.tip() == tails.tip(), ledger.staged().is_none(),
        ledger.generation_at(tails.tip()) == first_gen,
        ledger.knows(first_gen), ledger.identity(first_gen) == owner0.1@,
        owner0.0.is_none(),
        owner0.1@.binds(first_pointer),
        owner0.1@.chunk_value().slot_values() == first_slots,
        first_slots.len() == slots,
        base_seen@.contains(ledger.base()),
        base_seen@.contains(key0.initial),
        base_seen@.contains(owner0.1@.initialized_at()),
        sees_latest(tail, base_seen@, tails.tip()),
        sees_latest(epoch, base_seen@, epochs.tip()),
        sees_latest(head.word(), base_seen@, head.tip()),
        base_seen@.contains(tail.hist().thread_view(tails.tip())),
        base_seen@.contains(head.word().hist().thread_view(head.tip())),
        sees_latest(bounded_chunk, base_seen@, first_gen),
        S::accepts(key0, first_slots),
        key0.first == 0, key0.slots() == slots,
        forall |i: int| 0 <= i < slots ==> #[trigger] key0.cells[i] == S::physical_cell(first_slots[i]),
        key0.empty == S::link_vacancy(), S::is_link(key0.link),
        life0.valid(), life0.key == guarded_key(key0, owner0, share_id0),
        life0.consumed == 0, life0.end == 0, life0.frozen.is_none(),
        life0.floor == key0.initial,
    ensures
        out.0.namespace() == ns,
        out.0.constant().exchange_ns == exchange_ns,
        out.0.constant().words == words,
        out.0.constant().chunk_loc == chunk_loc,
        out.0.constant().slots == slots,
        out.0.constant().first_gen == first_gen,
        out.0.constant().first_tail_stamp == tails.tip(),
        out.0.constant().first_epoch_stamp == epochs.tip(),
        out.0.constant().first_head_stamp == head.tip(),
        out.0.constant().first_pointer == first_pointer,
        out.0.constant().first_slots == first_slots,
        out.0.constant().bounded_chunk == Some(bounded_chunk),
        out.0.constant().bounded_lease == Some(owner0.1@),
        out.0.constant().base == base_seen@,
        out.0.constant().ring.is_none(),
        out.0.constant().take_id.is_none(),
        out.0.constant().observer == witness_id(out.6),
        out.0.constant().cursor_only == cursor_only,
        granted(out.1, out.0.constant().cycle.id(), TICKET_PERIOD - 1 - words.window()),
        out.0.constant().observer_ready(out.2, base_seen@),
        obs_id(out.2.token) == 0,
        obs_floor(out.2.token) == 0,
        obs_weight(out.2.token) == (1 as real),
        out.2.anchor.is_none(),
        out.3.id() == out.0.constant().cycle_floor_id,
        out.3@ == 0,
        out.4.id() == out.0.constant().consumer_id,
        out.4@ == (ConsumerHeadState {
            head_tip: head.tip(), head_pos: 0, head_view: base_seen@,
            gen_stamp: first_gen, gen_consumed: 0, gen_vacated: life0.vacated,
            gen_cover_stamp: tails.tip(), gen_cover_view: base_seen@, word_loaned: false,
            word_loan_hist: None,
        }),
        observations::gen_issued(out.5, out.0.constant().gen_log),
        out.5.1@.0 == first_gen,
        out.5.1@.1 == (GenFixed {
            key: key0, owner: owner0, share_id: share_id0, instance: life0.instance,
            pointer: first_pointer, born_tail_stamp: tails.tip(), born_epoch_stamp: epochs.tip(),
            successor_empty: 0,
        }),
        out.6.is_some() == serial,
        serial ==> out.6.unwrap()@ == (LiveSnapshot {
            tail, tails, epoch, epochs, head, chunk: bounded_chunk, ledger,
            active_gen: first_gen, active_life: life0,
        }),
{
    reveal(initial_epoch_limit);
    let tracked (tail_reads_inst, tail_reads_next) = empty_tickets(0);
    let tracked (epoch_reads_inst, epoch_reads_next) = empty_tickets(0);
    let tracked (head_reads_inst, head_reads_next) = empty_tickets(0);
    let tracked (chunk_reads_inst, chunk_reads_next) = empty_tickets(0);
    let tracked (gen_log_inst, gen_log_next) = empty_tickets(0);
    let tracked (pub_log_inst, pub_log_next) = empty_tickets(0);
    let tracked (pub_slots_inst, pub_slots_map) = start_pub_slots();
    let tracked (start_bounds_inst, start_bounds_next) = empty_tickets(0);
    let tracked (head_bounds_inst, head_bounds_next) = empty_tickets(0);
    let tracked (cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq, budget, published) =
        start_cycle_budget(words.window() as int, 0);
    let ghost init_phase = ResizePhase::<T, S> {
        frozen_at: None, freeze_stamp: None, freeze_ticket: None, freeze_view: None,
        freeze_epoch_stamp: None, freeze_link_point: None, freeze_successor_loc: None, freeze_meta: None,
        installed_epoch: None, staged_gen: None, staged_lease: None, staged_view: None,
        staged_meta: None, link_published: None, epoch_reuse_floor: 0,
    };
    let tracked (phase_auth, phase_var) = GhostVarAuth::new(init_phase);
    let tracked (consumer_auth, consumer_tok) = GhostVarAuth::new(ConsumerHeadState {
        head_tip: head.tip(), head_pos: 0, head_view: base_seen@,
        gen_stamp: first_gen, gen_consumed: 0, gen_vacated: life0.vacated,
        gen_cover_stamp: tails.tip(), gen_cover_view: base_seen@, word_loaned: false,
        word_loan_hist: None,
    });
    let tracked (cycle_floor_auth, cycle_floor_tok) = GhostVarAuth::new(0int);
    let ghost fixed0 = GenFixed {
        key: key0, owner: owner0, share_id: share_id0, instance: life0.instance,
        pointer: first_pointer, born_tail_stamp: tails.tip(), born_epoch_stamp: epochs.tip(),
        successor_empty: 0,
    };
    let tracked life_inst = life0.instance.clone();
    let tracked life_parts = life0.pack();
    let tracked mut generations = Map::<nat, GenEntryParts<T, S>>::tracked_empty();
    let tracked entry0 = GenEntry {
        fixed: Ghost(fixed0), instance: life_inst, life: Some(life_parts), retired: None,
        link_point: Ghost(None), link_word: None, successor: None,
        consumer_start: None, link_handoff: None,
    };
    generations.tracked_insert(first_gen, entry0.pack());
    let ghost snap = LiveSnapshot {
        tail, tails, epoch, epochs, head, chunk: bounded_chunk, ledger,
        active_gen: first_gen, active_life: life0,
    };
    let tracked (auth, witness) = if serial {
        let tracked (a, w) = GhostVarAuth::new(snap);
        (Some(a), Some(w))
    } else { (None, None) };
    let ghost key = LiveKey {
        words, chunk_loc, slots, first_gen,
        first_tail_stamp: tails.tip(), first_epoch_stamp: epochs.tip(), first_head_stamp: head.tip(),
        first_pointer, first_slots, bounded_chunk: Some(bounded_chunk), bounded_lease: Some(owner0.1@), base: base_seen@,
        tail_reads: tail_reads_inst, epoch_reads: epoch_reads_inst,
        head_reads: head_reads_inst, chunk_reads: chunk_reads_inst,
        gen_log: gen_log_inst, pub_log: pub_log_inst, pub_slots: pub_slots_inst,
        start_bounds: start_bounds_inst, head_bounds: head_bounds_inst, cycle: cycle_inst, ring: None,
        take_id: None, phase_id: phase_auth.id(), consumer_id: consumer_auth.id(),
        cycle_floor_id: cycle_floor_auth.id(), exchange_ns,
        observer: witness_id(witness), cursor_only,
    };
    let tracked mut gen_log: GenLog<GenFixed<T, S>> = (gen_log_next, Map::tracked_empty());
    let ghost gmap = gen_fixed_map(generations);
    let tracked first_gen_receipt = observations::register_gen(&mut gen_log, &gen_log_inst, gmap, first_gen, fixed0);
    let tracked mut state = LiveState {
        tail, tails: Ghost(tails), epoch, epochs: Ghost(epochs), head: head.pack(),
        chunk_word: None, ledger: Ghost(ledger), generations, staged_next: None,
        pub_table: Ghost(Map::empty()),
        tail_reads_inst, tail_reads: (tail_reads_next, Map::tracked_empty()),
        epoch_reads_inst, epoch_reads: (epoch_reads_next, Map::tracked_empty()),
        head_reads_inst, head_reads: (head_reads_next, Map::tracked_empty()),
        chunk_reads_inst, chunk_reads: (chunk_reads_next, Map::tracked_empty()),
        gen_log_inst, gen_log,
        pub_log_inst, pub_log: (pub_log_next, Map::tracked_empty()),
        pub_slots_inst, pub_slots_map, published,
        start_bounds_inst, start_bounds: (start_bounds_next, Map::tracked_empty()),
        head_bounds_inst, head_bounds: (head_bounds_next, Map::tracked_empty()),
        cycle_inst, cycle_tail, cycle_floor, cycle_next_id, cycle_active_seq, cycle_retired_seq,
        take: None, phase_auth, phase_var: Some(phase_var), consumer_auth, cycle_floor_auth, auth,
    };
    let tracked init_tok = state.cycle_inst.enter_initial(
        0, &state.cycle_floor, &mut state.cycle_next_id, &mut state.cycle_active_seq,
    );
    let tracked obs = CycleObserver { token: init_tok, anchor: None };
    assert(key.valid());
    ledger.tip_has_tail(bounded_chunk, tail);
    assert(words_valid(key, state)) by {
        reveal(tail_views_monotone);
        assert(HeadRight::from_parts(state.head) == head);
        assert(state.chunk_pt(key) == bounded_chunk);
        assert forall |s: nat| #[trigger] tails.positions().contains_key(s) implies
            (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f) by {
            assert(s == tails.tip());
        };
        head_covered_live_from_covered(tails, state.tail, epochs, state.epoch, words.window() as int, head);
    };
    assert(phase_valid(key, state));
    assert(consumer_valid(key, state)) by {
        view_covers_tail_from_message(tails, state.tail, epochs, state.epoch, words.window() as int, base_seen@, tails.tip());
    };
    assert(gen_entry_valid(key, state, first_gen)) by { reveal(gen_entry_valid_fields); };
    assert(gen_intervals_valid(state.generations)) by { reveal(gen_intervals_valid); };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by { reveal(pub_valid); };
    super::fifo::start::<T>();
    assert(head_carries_vacated(life0, head)) by {
        assert forall |h: nat, i: usize|
            #![trigger head.positions()[h], life0.vacated[i]]
            head.positions().contains_key(h) && i < life0.key.slots()
            && life0.key.first <= life0.vacated[i].ticket
            && 2 * life0.vacated[i].ticket < head.positions()[h]
            implies head.word().hist().thread_view(h).contains(life0.vacated[i].seen) by {
            assert(head.word().hist().contains_timestamp(h));
            assert(h <= head.tip());
            if h < head.tip() {
                assert(head.positions()[h] <= head.positions()[head.tip()]);
            }
            assert(head.positions()[h] <= 0);
        };
    };
    assert(active_gen_valid(key, state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by { reveal(tail_views_valid); };
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state)) by { reveal(head_bounds_valid); };
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
    reveal(live_inv);
    assert(live_inv(key, state));
    (LiveShared::new(key, state.pack(), ns), budget, obs, cycle_floor_tok, consumer_tok, first_gen_receipt, witness)
}

/// Authenticate an observer's floor and derive view-visibility lower bounds on tail, epoch, and head.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn authenticate_observer<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &LiveState<T, S>,
    tracked obs: &CycleObserver,
    view: ThreadView,
)
    requires
        live_inv(key, *state),
        key.observer_ready(*obs, view),
    ensures
        0 <= obs_floor(obs.token),
        state.cycle_floor.value() <= obs_floor(obs.token),
        0 <= state.cycle_floor.value() ==>
            (state.tails@.positions()[state.tails@.tip()] + key.words.window()) - obs_floor(obs.token) < TICKET_PERIOD,
        exists |ts: nat| #[trigger] state.tails@.positions().contains_key(ts)
            && obs_floor(obs.token) <= state.tails@.positions()[ts]
            && (state.tail.get_timestamp(view) matches Some(f) && ts <= f),
        exists |es: nat| #[trigger] state.epochs@.positions().contains_key(es)
            && obs_floor(obs.token) <= state.epochs@.positions()[es]
            && (state.epoch.get_timestamp(view) matches Some(f) && es <= f),
        exists |hs: nat| #[trigger] HeadRight::from_parts(state.head).positions().contains_key(hs)
            && obs_floor(obs.token) <= HeadRight::from_parts(state.head).positions()[hs]
            && (HeadRight::from_parts(state.head).word().get_timestamp(view) matches Some(f) && hs <= f),
{
    reveal(live_inv);
    let ghost head = HeadRight::from_parts(state.head);
    let ghost id = obs_id(obs.token);
    let ghost floor = obs_floor(obs.token);
    let ghost w = obs_weight(obs.token);
    state.cycle_inst.observer_above_floor(id, floor, w, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &obs.token);
    if obs.anchor.is_none() {
        assert(floor == 0);
        state.tail.get_timestamp_monotonic(view, key.base);
        state.epoch.get_timestamp_monotonic(view, key.base);
        head.word().get_timestamp_monotonic(view, key.base);
        assert(state.tails@.positions().contains_key(key.first_tail_stamp));
        assert(state.epochs@.positions().contains_key(key.first_epoch_stamp));
        assert(head.positions().contains_key(key.first_head_stamp));
    } else {
        let tracked hr = obs.anchor.tracked_borrow();
        observations::authenticate_word(
            &state.head_reads, &state.head_reads_inst, hr,
            head.word(), head.positions(), view,
        );
        let ghost hs = hr.1@.0.observation().stamp;
        let ghost h_pos = hr.1@.1;
        assert(head.positions().contains_key(hs) && head.positions()[hs] == h_pos);
        assert(floor <= h_pos);
        let ghost covering = covering_live_in_view(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            head, view, hr.1@.0,
        );
        head_cover::view_covers_tail_seen(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            view, covering,
        );
        state.tails@.positions_cover(state.tail);
        assert(state.tails@.positions().contains_key(covering));
        assert(state.tail.get_timestamp(view) matches Some(f) && covering <= f);
        let credit = head_cover::view_covers_tail_credit(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            view, covering,
        );
        assert(state.epochs@.positions().contains_key(credit));
    }
}

/// Derive all five counter-period bounds from an authenticated observer floor.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn observer_period_bounds<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &LiveState<T, S>,
    tracked obs: &CycleObserver,
    stamp: nat,
)
    requires
        live_inv(key, *state),
        obs.token.instance_id() == key.cycle.id(),
        0 <= state.cycle_floor.value(),
    ensures
        state.cycle_floor.value() <= obs_floor(obs.token),
        (state.tails@.positions()[state.tails@.tip()] + key.words.window()) - obs_floor(obs.token) < TICKET_PERIOD,
        state.tails@.positions().contains_key(stamp) && obs_floor(obs.token) <= state.tails@.positions()[stamp]
            ==> state.tails@.before_recurrence(stamp),
        state.epochs@.positions().contains_key(stamp) && obs_floor(obs.token) <= state.epochs@.positions()[stamp]
            ==> state.epochs@.before_recurrence(stamp),
        HeadRight::from_parts(state.head).positions().contains_key(stamp)
            && obs_floor(obs.token) <= HeadRight::from_parts(state.head).positions()[stamp]
            ==> state.epochs@.positions()[state.epochs@.tip()]
                - HeadRight::from_parts(state.head).positions()[stamp] < TICKET_PERIOD,
{
    reveal(live_inv);
    let ghost head = HeadRight::from_parts(state.head);
    let ghost id = obs_id(obs.token);
    let ghost floor = obs_floor(obs.token);
    let ghost w = obs_weight(obs.token);
    state.cycle_inst.observer_above_floor(id, floor, w, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &obs.token);
    state.tails@.positions_cover(state.tail);
    state.epochs@.positions_cover(state.epoch);
    assert(state.epochs@.positions().contains_key(state.epochs@.tip()));
    coherent_epoch_bounds(state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, state.epochs@.tip());
    if state.tails@.positions().contains_key(stamp) && floor <= state.tails@.positions()[stamp] {
        assert(state.tails@.positions()[state.tails@.tip()] - state.tails@.positions()[stamp] < TICKET_PERIOD);
    }
    if state.epochs@.positions().contains_key(stamp) && floor <= state.epochs@.positions()[stamp] {
        assert(state.epochs@.positions()[state.epochs@.tip()] - state.epochs@.positions()[stamp] < TICKET_PERIOD);
    }
    if head.positions().contains_key(stamp) && floor <= head.positions()[stamp] {
        assert(state.epochs@.positions()[state.epochs@.tip()] - head.positions()[stamp] < TICKET_PERIOD);
    }
}

/// Every recorded head is covered by a winning producer position.
proof fn head_at_most_tail<T, S: SlotStorage<T>>(key: LiveKey<T, S>, state: LiveState<T, S>, head_stamp: nat)
    requires
        live_inv(key, state),
        HeadRight::from_parts(state.head).positions().contains_key(head_stamp),
    ensures
        HeadRight::from_parts(state.head).positions()[head_stamp] <= state.tails@.positions()[state.tails@.tip()],
{
    reveal(live_inv);
    let ghost head = HeadRight::from_parts(state.head);
    state.tails@.positions_cover(state.tail);
    head_covered_live_at(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, head, head_stamp,
    );
    let covering = choose |t: nat| #![trigger state.tails@.positions()[t]]
        head.positions()[head_stamp] <= state.tails@.positions()[t]
        && view_covers_tail(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            head.word().hist().thread_view(head_stamp), t,
        );
    head_cover::view_covers_tail_seen(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
        head.word().hist().thread_view(head_stamp), covering,
    );
    assert(state.tail.hist().contains_timestamp(covering));
    assert(covering <= state.tails@.tip());
    if covering < state.tails@.tip() {
        assert(state.tails@.positions()[covering] < state.tails@.positions()[state.tails@.tip()]);
    }
    assert(head.positions()[head_stamp] <= state.tails@.positions()[state.tails@.tip()]);
}

/// Bounded refusal backward distance: `head_pos - tail_pos < TICKET_PERIOD - window`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn observer_bounded_refusal_bound<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &LiveState<T, S>,
    tracked obs: &CycleObserver,
    tail_stamp: nat,
    head_stamp: nat,
)
    requires
        live_inv(key, *state),
        obs.token.instance_id() == key.cycle.id(),
        0 <= state.cycle_floor.value(),
        state.tails@.positions().contains_key(tail_stamp),
        obs_floor(obs.token) <= state.tails@.positions()[tail_stamp],
        HeadRight::from_parts(state.head).positions().contains_key(head_stamp),
    ensures
        HeadRight::from_parts(state.head).positions()[head_stamp]
            - state.tails@.positions()[tail_stamp] < TICKET_PERIOD - key.words.window(),
{
    reveal(live_inv);
    let ghost head = HeadRight::from_parts(state.head);
    let ghost id = obs_id(obs.token);
    let ghost floor = obs_floor(obs.token);
    let ghost w = obs_weight(obs.token);
    state.cycle_inst.observer_above_floor(id, floor, w, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &obs.token);
    head_at_most_tail(key, *state, head_stamp);
}

/// Spawn a peer observer from any active observer (at any `floor >= 0`, including post-slide `floor > 0`),
/// splitting its quorum share in half and re-issuing its head anchor if present.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn enter_peer_observer<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked existing: CycleObserver,
    view: ThreadView,
) -> (tracked out: (CycleObserver, CycleObserver))
    requires
        shared.constant().observer_ready(existing, view),
    ensures
        shared.constant().observer_ready(out.0, view),
        shared.constant().observer_ready(out.1, view),
        obs_id(out.0.token) == obs_id(existing.token),
        obs_floor(out.0.token) == obs_floor(existing.token),
        obs_weight(out.0.token) == obs_weight(existing.token) / (2 as real),
        out.0.anchor == existing.anchor,
        obs_id(out.1.token) != obs_id(out.0.token),
        obs_floor(out.1.token) == obs_floor(existing.token),
        obs_weight(out.1.token) == obs_weight(existing.token) / (2 as real),
        out.1.anchor.is_some() == existing.anchor.is_some(),
        existing.anchor matches Some(hr) ==> out.1.anchor.unwrap().1@ == hr.1@,
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let ghost pid = obs_id(existing.token);
    let ghost pfloor = obs_floor(existing.token);
    let ghost pw = obs_weight(existing.token);
    let tracked CycleObserver { token: ptok, anchor: panchor } = existing;
    let tracked new_ptok;
    let tracked child_tok;
    let tracked mut peer_anchor: Option<HeadRead> = None;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.observer_above_floor(
            pid, pfloor, pw, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &ptok,
        );
        let ghost idx = choose |i: int| 0 <= i < state.cycle_active_seq.value().len()
            && #[trigger] state.cycle_active_seq.value()[i] == (pid, pfloor, pw);
        let tracked (Tracked(nt), Tracked(ct)) = state.cycle_inst.split_observer(
            idx, pid, pfloor, pw, pfloor, &state.cycle_floor, &mut state.cycle_next_id,
            &mut state.cycle_active_seq, ptok,
        );
        new_ptok = nt;
        child_tok = ct;
        if panchor.is_some() {
            let tracked hr = panchor.tracked_borrow();
            let ghost head = HeadRight::from_parts(state.head);
            observations::authenticate_word(
                &state.head_reads, &state.head_reads_inst, hr,
                head.word(), head.positions(), hr.1@.0.observation().seen,
            );
            let tracked hr_copy = observations::register_word(
                &mut state.head_reads, &state.head_reads_inst,
                head.word(), head.positions(), hr.1@.0,
            );
            peer_anchor = Some(hr_copy);
        }
        assert(cycle_valid(key, state));
        assert(logs_valid(key, state));
        parts = state.pack();
    });
    (
        CycleObserver { token: new_ptok, anchor: panchor },
        CycleObserver { token: child_tok, anchor: peer_anchor },
    )
}

/// Spawn a peer observer from an active observer directly anchored at a freshly observed `head_read`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn enter_peer_observer_at_head<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked existing: CycleObserver,
    tracked head_read: HeadRead,
    view: ThreadView,
) -> (tracked out: (CycleObserver, CycleObserver))
    requires
        shared.constant().observer_ready(existing, view),
        shared.constant().head_read_ok(head_read, existing),
        view.contains(head_read.1@.0.observation().seen),
    ensures
        shared.constant().observer_ready(out.0, view),
        shared.constant().observer_ready(out.1, view),
        obs_id(out.0.token) == obs_id(existing.token),
        obs_floor(out.0.token) == obs_floor(existing.token),
        obs_weight(out.0.token) == obs_weight(existing.token) / (2 as real),
        out.0.anchor == existing.anchor,
        obs_id(out.1.token) != obs_id(out.0.token),
        obs_floor(out.1.token) == head_read.1@.1,
        obs_weight(out.1.token) == obs_weight(existing.token) / (2 as real),
        out.1.anchor == Some(head_read),
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let ghost pid = obs_id(existing.token);
    let ghost pfloor = obs_floor(existing.token);
    let ghost pw = obs_weight(existing.token);
    let ghost child_floor = head_read.1@.1;
    let tracked CycleObserver { token: ptok, anchor: panchor } = existing;
    let tracked new_ptok;
    let tracked child_tok;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.observer_above_floor(
            pid, pfloor, pw, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &ptok,
        );
        let ghost idx = choose |i: int| 0 <= i < state.cycle_active_seq.value().len()
            && #[trigger] state.cycle_active_seq.value()[i] == (pid, pfloor, pw);
        let tracked (Tracked(nt), Tracked(ct)) = state.cycle_inst.split_observer(
            idx, pid, pfloor, pw, child_floor, &state.cycle_floor, &mut state.cycle_next_id,
            &mut state.cycle_active_seq, ptok,
        );
        new_ptok = nt;
        child_tok = ct;
        assert(cycle_valid(key, state));
        parts = state.pack();
    });
    (
        CycleObserver { token: new_ptok, anchor: panchor },
        CycleObserver { token: child_tok, anchor: Some(head_read) },
    )
}

/// Advance an existing observer to a freshly observed head position so the shared floor can slide forward.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn advance_observer_with_head<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked obs: CycleObserver,
    tracked head_read: HeadRead,
    view: ThreadView,
) -> (tracked next: CycleObserver)
    requires
        shared.constant().observer_ready(obs, view),
        shared.constant().head_read_ok(head_read, obs),
        view.contains(head_read.1@.0.observation().seen),
    ensures
        shared.constant().observer_ready(next, view),
        obs_id(next.token) == obs_id(obs.token),
        obs_floor(next.token) == head_read.1@.1,
        obs_weight(next.token) == obs_weight(obs.token),
        next.anchor == Some(head_read),
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let ghost id = obs_id(obs.token);
    let ghost old_floor = obs_floor(obs.token);
    let ghost w = obs_weight(obs.token);
    let ghost new_floor = head_read.1@.1;
    let tracked CycleObserver { token: old_tok, anchor: _ } = obs;
    let tracked new_tok;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.observer_above_floor(
            id, old_floor, w, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &old_tok,
        );
        let ghost idx = choose |i: int| 0 <= i < state.cycle_active_seq.value().len()
            && #[trigger] state.cycle_active_seq.value()[i] == (id, old_floor, w);
        new_tok = state.cycle_inst.advance_observer(
            idx, id, old_floor, new_floor, w, &state.cycle_floor, &mut state.cycle_active_seq, old_tok,
        );
        assert(cycle_valid(key, state));
        parts = state.pack();
    });
    CycleObserver { token: new_tok, anchor: Some(head_read) }
}

/// Retire an observer token and return its quorum share for reclamation into any active observer.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn leave_observer<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked obs: CycleObserver,
) -> (tracked retired: ObserverShare)
    requires
        obs.token.instance_id() == shared.constant().cycle.id(),
    ensures
        retired.token.instance_id() == shared.constant().cycle.id(),
        retired_weight(retired.token) == obs_weight(obs.token),
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let ghost id = obs_id(obs.token);
    let ghost floor = obs_floor(obs.token);
    let ghost w = obs_weight(obs.token);
    let tracked CycleObserver { token, anchor: _ } = obs;
    let tracked ret_tok;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.observer_above_floor(
            id, floor, w, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &token,
        );
        let ghost idx = choose |i: int| 0 <= i < state.cycle_active_seq.value().len()
            && #[trigger] state.cycle_active_seq.value()[i] == (id, floor, w);
        ret_tok = state.cycle_inst.leave_observer(
            idx, id, floor, w, &mut state.cycle_active_seq, &mut state.cycle_retired_seq, token,
        );
        assert(cycle_valid(key, state));
        parts = state.pack();
    });
    ObserverShare { token: ret_tok }
}

/// Reclaim a retired observer's quorum share into an active observer.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn reclaim_observer_share<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked obs: CycleObserver,
    tracked retired: ObserverShare,
    view: ThreadView,
) -> (tracked next: CycleObserver)
    requires
        shared.constant().observer_ready(obs, view),
        retired.token.instance_id() == shared.constant().cycle.id(),
    ensures
        shared.constant().observer_ready(next, view),
        obs_id(next.token) == obs_id(obs.token),
        obs_floor(next.token) == obs_floor(obs.token),
        obs_weight(next.token) == obs_weight(obs.token) + retired_weight(retired.token),
        next.anchor == obs.anchor,
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let ghost id = obs_id(obs.token);
    let ghost floor = obs_floor(obs.token);
    let ghost w = obs_weight(obs.token);
    let ghost r_id = retired_id(retired.token);
    let ghost extra = retired_weight(retired.token);
    let tracked CycleObserver { token: old_tok, anchor } = obs;
    let tracked ObserverShare { token: ret_tok } = retired;
    let tracked new_tok;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.observer_above_floor(
            id, floor, w, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &old_tok,
        );
        state.cycle_inst.retired_in_seq(r_id, extra, &state.cycle_retired_seq, &ret_tok);
        let ghost a_idx = choose |i: int| 0 <= i < state.cycle_active_seq.value().len()
            && #[trigger] state.cycle_active_seq.value()[i] == (id, floor, w);
        let ghost r_idx = choose |i: int| 0 <= i < state.cycle_retired_seq.value().len()
            && #[trigger] state.cycle_retired_seq.value()[i] == (r_id, extra);
        new_tok = state.cycle_inst.reclaim_share(
            a_idx, id, floor, w, r_idx, r_id, extra,
            &mut state.cycle_active_seq, &mut state.cycle_retired_seq, old_tok, ret_tok,
        );
        state.cycle_inst.observer_above_floor(
            id, floor, w + extra, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &new_tok,
        );
        assert(cycle_valid(key, state));
        parts = state.pack();
    });
    CycleObserver { token: new_tok, anchor }
}

/// Mint an authenticated `HeadRead` at the consumer's latest published head position.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn observe_head_from_consumer<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked consumer_tok: &ConsumerHeadTok,
    tracked obs: &CycleObserver,
) -> (tracked hr: HeadRead)
    requires
        consumer_tok.id() == shared.constant().consumer_id,
        obs.token.instance_id() == shared.constant().cycle.id(),
        obs.anchor matches None ==> obs_floor(obs.token) == 0,
        obs.anchor matches Some(old_hr) ==> {
            &&& observations::issued(old_hr, shared.constant().head_reads)
            &&& obs_floor(obs.token) <= old_hr.1@.1
        },
    ensures
        shared.constant().head_read_ok(hr, *obs),
        hr.1@.1 == consumer_tok@.head_pos,
        hr.1@.0.observation().seen == consumer_tok@.head_view,
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let tracked out;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.consumer_auth.agree(consumer_tok);
        let ghost head = HeadRight::from_parts(state.head);
        let ghost tip = head.tip();
        if obs.anchor.is_some() {
            let tracked old_hr = obs.anchor.tracked_borrow();
            observations::authenticate_word(
                &state.head_reads, &state.head_reads_inst, old_hr,
                head.word(), head.positions(), old_hr.1@.0.observation().seen,
            );
            let ghost old_h = old_hr.1@.0.observation().stamp;
            assert(head.word().hist().contains_timestamp(old_h));
            assert(old_h <= tip);
            if old_h < tip {
                assert(head.positions()[old_h] <= head.positions()[tip]);
            }
            assert(obs_floor(obs.token) <= head.positions()[tip]);
        } else {
            assert(head.word().hist().contains_timestamp(key.first_head_stamp));
            assert(key.first_head_stamp <= tip);
            if key.first_head_stamp < tip {
                assert(head.positions()[key.first_head_stamp] <= head.positions()[tip]);
            }
            assert(0 <= head.positions()[tip]);
        }
        let ghost head_val = head.word().hist().value(tip);
        let ghost head_msg = head.word().hist().thread_view(tip);
        let ghost ev = TicketEvidence { observation: TicketObservation {
            word: key.words.head(), ticket: head_val, stamp: tip,
            message: head_msg, seen: consumer_tok@.head_view,
        } };
        assert(head.word().hist().get(tip) == Some((head_val, head_msg)));
        assert(ev.recorded(head.word(), consumer_tok@.head_view));
        out = observations::register_word(
            &mut state.head_reads, &state.head_reads_inst, head.word(), head.positions(), ev,
        );
        assert(logs_valid(key, state));
        parts = state.pack();
    });
    out
}

/// Clones an authenticated `HeadRead` for any observer whose floor is at or below the observed head.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn clone_head_read<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked head_read: &HeadRead,
    tracked obs: &CycleObserver,
) -> (tracked copy: HeadRead)
    requires
        observations::issued(*head_read, shared.constant().head_reads),
        obs.token.instance_id() == shared.constant().cycle.id(),
        obs_floor(obs.token) <= head_read.1@.1,
        head_read.1@.0.observation().word == shared.constant().words.head(),
        head_read.1@.0.observation().seen.contains(shared.constant().base),
        head_read.1@.0.observation().seen.contains(head_read.1@.0.observation().message),
        represents(head_read.1@.0.observation().ticket, head_read.1@.1),
        head_read.1@.1 % 2 == 0,
    ensures
        shared.constant().head_read_ok(copy, *obs),
        copy.1@ == head_read.1@,
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let tracked out;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        let ghost head = HeadRight::from_parts(state.head);
        observations::authenticate_word(
            &state.head_reads, &state.head_reads_inst, head_read,
            head.word(), head.positions(), head_read.1@.0.observation().seen,
        );
        out = observations::register_word(
            &mut state.head_reads, &state.head_reads_inst,
            head.word(), head.positions(), head_read.1@.0,
        );
        assert(logs_valid(key, state));
        parts = state.pack();
    });
    out
}

proof fn observer_floor_le_cycle_tail<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &LiveState<T, S>,
    tracked obs: &CycleObserver,
    view: ThreadView,
)
    requires
        live_inv(key, *state),
        key.observer_ready(*obs, view),
    ensures
        obs_floor(obs.token) <= state.cycle_tail.value(),
{
    reveal(live_inv);
    let ghost head = HeadRight::from_parts(state.head);
    state.tails@.positions_cover(state.tail);
    if obs.anchor.is_none() {
        assert(obs_floor(obs.token) == 0);
        assert(state.tail.hist().contains_timestamp(key.first_tail_stamp));
        assert(key.first_tail_stamp <= state.tails@.tip());
        if key.first_tail_stamp < state.tails@.tip() {
            assert(state.tails@.positions()[key.first_tail_stamp] < state.tails@.positions()[state.tails@.tip()]);
        }
    } else {
        let tracked hr = obs.anchor.tracked_borrow();
        observations::authenticate_word(
            &state.head_reads, &state.head_reads_inst, hr,
            head.word(), head.positions(), view,
        );
        let ghost hs = hr.1@.0.observation().stamp;
        head_covered_live_at(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, head, hs,
        );
        let cov = choose |t: nat| #![trigger state.tails@.positions()[t]]
            head.positions()[hs] <= state.tails@.positions()[t]
            && view_covers_tail(
                state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                head.word().hist().thread_view(hs), t,
            );
        head_cover::view_covers_tail_seen(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            head.word().hist().thread_view(hs), cov,
        );
        assert(state.tail.hist().contains_timestamp(cov));
        assert(cov <= state.tails@.tip());
        if cov < state.tails@.tip() {
            assert(state.tails@.positions()[cov] < state.tails@.positions()[state.tails@.tip()]);
        }
    }
}

/// Exchange the entire initial budget for an exclusive issuance authority.
pub(in crate::queues) proof fn start_meter<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>, tracked credit: OpenInvariantCredit,
    tracked floor: &mut CycleFloorTok, tracked budget: CycleGrant,
) -> (tracked meter: CycleMeter)
    requires
        old(floor).id() == shared.constant().cycle_floor_id,
        old(floor)@ == 0,
        granted(budget, shared.constant().cycle.id(), TICKET_PERIOD - 1 - shared.constant().words.window()),
    ensures
        final(floor).id() == old(floor).id(),
        final(floor)@ == METER_START,
        meter.instance_id() == shared.constant().cycle.id(),
        meter.value() == (0nat, 0nat),
    opens_invariants [shared.namespace()]
{
    let tracked meter;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        let tracked mut state = LiveState::unpack(parts);
        reveal(live_inv);
        state.cycle_floor_auth.agree(floor);
        meter = state.cycle_inst.start_meter(&mut state.cycle_floor, budget.0, budget.1);
        state.cycle_floor_auth.update(floor, METER_START);
        assert(cycle_valid(shared.constant(), state));
        parts = state.pack();
    });
    meter
}

/// Issue the two tail units needed by one offer, including a resize.
pub(in crate::queues) proof fn issue_pair<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>, tracked credit: OpenInvariantCredit,
    tracked floor: &mut CycleFloorTok,
) -> (tracked units: CycleBudgetTok)
    requires
        old(floor).id() == shared.constant().cycle_floor_id,
        old(floor)@ <= METER_START,
    ensures
        final(floor).id() == old(floor).id(),
        final(floor)@ == old(floor)@ - 2,
        units.instance_id() == shared.constant().cycle.id(),
        units.count() == 2,
    opens_invariants [shared.namespace()]
{
    let tracked units;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        let tracked mut state = LiveState::unpack(parts);
        reveal(live_inv);
        state.cycle_floor_auth.agree(floor);
        units = state.cycle_inst.issue_pair(&mut state.cycle_floor);
        state.cycle_floor_auth.update(floor, state.cycle_floor.value());
        assert(cycle_valid(shared.constant(), state));
        parts = state.pack();
    });
    units
}

/// The slot release precedes a consumer observation even if the offer has yet to return.
pub(in crate::queues) proof fn metered_publication<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>, tracked credit: OpenInvariantCredit,
    tracked floor: &CycleFloorTok, tracked publication: &PubReceipt<T>,
)
    requires
        floor.id() == shared.constant().cycle_floor_id,
        floor@ <= METER_START,
        observations::pub_issued(*publication, shared.constant().pub_log),
    ensures
        2 * (publication.1@.0 + 1) <= METER_START - floor@,
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked state = LiveState::unpack(parts);
        state.cycle_floor_auth.agree(floor);
        state.cycle_inst.metered_tail(&state.cycle_tail, &state.cycle_floor);
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, publication, state.pub_table@);
        publication_before_tail(shared.constant(), state, publication.1@.0);
        parts = state.pack();
    });
}

pub(in crate::queues) proof fn pay_offer<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>, tracked credit: OpenInvariantCredit, tracked meter: CycleMeter,
) -> (tracked out: (CycleMeter, CyclePermits))
    requires meter.instance_id() == shared.constant().cycle.id(),
    ensures
        out.0.instance_id() == meter.instance_id(),
        out.0.value() == (meter.value().0 + 1, meter.value().1),
        out.1.instance_id() == meter.instance_id(), out.1.count() == 2,
    opens_invariants [shared.namespace()]
{
    let tracked result;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked state = LiveState::unpack(parts);
        let tracked (Tracked(permits), Tracked(updated)) =
            state.cycle_inst.pay_pair(meter.value().0, meter.value().1, meter);
        result = (updated, permits);
        parts = state.pack();
    });
    result
}

pub(in crate::queues) proof fn redeem_publication<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>, tracked credit: OpenInvariantCredit,
    tracked meter: CycleMeter, tracked publication: &PubReceipt<T>,
) -> (tracked updated: CycleMeter)
    requires
        meter.instance_id() == shared.constant().cycle.id(),
        publication.1@.0 == meter.value().1,
        observations::pub_issued(*publication, shared.constant().pub_log),
    ensures
        updated.instance_id() == shared.constant().cycle.id(),
        updated.value() == (meter.value().0, meter.value().1 + 1),
        meter.value().1 < meter.value().0,
    opens_invariants [shared.namespace()]
{
    let tracked updated;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        reveal(pub_valid);
        let tracked state = LiveState::unpack(parts);
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, publication, state.pub_table@);
        updated = state.cycle_inst.redeem(meter.value().0, meter.value().1, &state.published, meter);
        parts = state.pack();
    });
    updated
}

/// Give up the aggregate ceiling once. The same exclusive token that can
/// establish an idle tail or slide the floor is needed to make this switch.
pub(in crate::queues) proof fn retire_cycle_ceiling<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked floor: &mut CycleFloorTok,
)
    requires
        old(floor).id() == shared.constant().cycle_floor_id,
        0 <= old(floor)@,
    ensures
        final(floor).id() == shared.constant().cycle_floor_id,
        final(floor)@ == PER_RESERVATION,
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        let tracked mut state = LiveState::unpack(parts);
        reveal(live_inv);
        state.cycle_floor_auth.agree(floor);
        state.cycle_inst.retire_ceiling(&mut state.cycle_floor);
        state.cycle_floor_auth.update(floor, PER_RESERVATION);
        assert(cycle_valid(shared.constant(), state));
        parts = state.pack();
    });
}

/// Only the next request receives these units. No ordering or distance
/// property follows from this operation, even for the newest observer.
pub(in crate::queues) proof fn prepare_reservation<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked floor: &CycleFloorTok,
    wanted: nat,
) -> (tracked units: CycleGrant)
    requires
        floor.id() == shared.constant().cycle_floor_id,
        floor@ == PER_RESERVATION,
        0 < wanted < TICKET_PERIOD,
    ensures
        granted(units, shared.constant().cycle.id(), wanted as int),
    opens_invariants [shared.namespace()]
{
    let tracked units;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        let tracked state = LiveState::unpack(parts);
        reveal(live_inv);
        state.cycle_floor_auth.agree(floor);
        let tracked (Tracked(raw), Tracked(permits)) = state.cycle_inst.prepare_reservation(wanted, &state.cycle_floor);
        units = (raw, permits);
        parts = state.pack();
    });
    units
}

/// Slide the shared cycle floor up to `new_floor` when a single observer holds the full quorum share (`1`),
/// yielding exact replenishment `(new_floor - old_floor) as nat`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn slide_cycle_floor_sole<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked obs: &mut CycleObserver,
    tracked floor_tok: &mut CycleFloorTok,
    new_floor: int,
    view: ThreadView,
) -> (tracked replenished: CycleGrant)
    requires
        shared.constant().observer_ready(*old(obs), view),
        obs_weight(old(obs).token) == (1 as real),
        old(floor_tok).id() == shared.constant().cycle_floor_id,
        0 <= old(floor_tok)@,
        old(floor_tok)@ <= new_floor <= obs_floor(old(obs).token),
    ensures
        final(obs).token == old(obs).token,
        final(obs).anchor == old(obs).anchor,
        final(floor_tok).id() == shared.constant().cycle_floor_id,
        final(floor_tok)@ == new_floor,
        granted(replenished, shared.constant().cycle.id(), new_floor - old(floor_tok)@),
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let ghost id = obs_id(obs.token);
    let ghost floor = obs_floor(obs.token);
    let ghost w = obs_weight(obs.token);
    let tracked out;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        let tracked mut state = LiveState::unpack(parts);
        observer_floor_le_cycle_tail(key, &state, obs, view);
        reveal(live_inv);
        state.cycle_floor_auth.agree(floor_tok);
        state.cycle_inst.observer_above_floor(
            id, floor, w, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &obs.token,
        );
        let ghost idx = choose |i: int| 0 <= i < state.cycle_active_seq.value().len()
            && #[trigger] state.cycle_active_seq.value()[i] == (id, floor, 1 as real);
        assert(new_floor <= state.cycle_tail.value());
        let tracked (Tracked(units), Tracked(permits)) = state.cycle_inst.slide_floor_sole(
            idx, id, floor, new_floor, &state.cycle_tail, &mut state.cycle_floor,
            &state.cycle_active_seq, &obs.token,
        );
        out = (units, permits);
        state.cycle_floor_auth.update(floor_tok, new_floor);
        assert(cycle_valid(key, state));
        parts = state.pack();
    });
    out
}

/// Slide the shared cycle floor up to `new_floor` when two distinct observers hold shares summing to `1`,
/// yielding exact replenishment `(new_floor - old_floor) as nat`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn slide_cycle_floor_pair<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked obs1: CycleObserver,
    tracked obs2: CycleObserver,
    tracked floor_tok: &mut CycleFloorTok,
    new_floor: int,
    view: ThreadView,
) -> (tracked out: (CycleObserver, CycleObserver, CycleGrant))
    requires
        shared.constant().observer_ready(obs1, view),
        obs2.token.instance_id() == shared.constant().cycle.id(),
        obs_weight(obs1.token) + obs_weight(obs2.token) == (1 as real),
        old(floor_tok).id() == shared.constant().cycle_floor_id,
        0 <= old(floor_tok)@,
        old(floor_tok)@ <= new_floor <= obs_floor(obs1.token),
        new_floor <= obs_floor(obs2.token),
    ensures
        out.0.token.instance_id() == shared.constant().cycle.id(),
        obs_id(out.0.token) == obs_id(obs1.token),
        obs_floor(out.0.token) == obs_floor(obs1.token),
        obs_weight(out.0.token) == obs_weight(obs1.token),
        out.0.anchor == obs1.anchor,
        out.1.token == obs2.token,
        out.1.anchor == obs2.anchor,
        final(floor_tok).id() == shared.constant().cycle_floor_id,
        final(floor_tok)@ == new_floor,
        granted(out.2, shared.constant().cycle.id(), new_floor - old(floor_tok)@),
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    let ghost id1 = obs_id(obs1.token);
    let ghost f1 = obs_floor(obs1.token);
    let ghost w1 = obs_weight(obs1.token);
    let ghost id2 = obs_id(obs2.token);
    let ghost f2 = obs_floor(obs2.token);
    let ghost w2 = obs_weight(obs2.token);
    let tracked tok1_out;
    let tracked replenished;
    let tracked obs1_in = obs1;
    let tracked CycleObserver { token: tok2, anchor: anchor2 } = obs2;
    let tracked anchor1;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        let tracked mut state = LiveState::unpack(parts);
        observer_floor_le_cycle_tail(key, &state, &obs1_in, view);
        let tracked CycleObserver { token: tok1, anchor: a1 } = obs1_in;
        anchor1 = a1;
        reveal(live_inv);
        state.cycle_floor_auth.agree(floor_tok);
        state.cycle_inst.observer_above_floor(
            id1, f1, w1, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &tok1,
        );
        state.cycle_inst.observer_above_floor(
            id2, f2, w2, &state.cycle_tail, &state.cycle_floor, &state.cycle_active_seq, &tok2,
        );
        tok1_out = state.cycle_inst.check_distinct(id1, f1, w1, id2, f2, w2, tok1, &tok2);
        assert(id1 != id2);
        let ghost i1 = choose |i: int| 0 <= i < state.cycle_active_seq.value().len()
            && #[trigger] state.cycle_active_seq.value()[i] == (id1, f1, w1);
        let ghost i2 = choose |i: int| 0 <= i < state.cycle_active_seq.value().len()
            && #[trigger] state.cycle_active_seq.value()[i] == (id2, f2, w2);
        assert(state.cycle_active_seq.value()[i1] == (id1, f1, w1));
        assert(state.cycle_active_seq.value()[i2] == (id2, f2, w2));
        assert(state.cycle_floor.value() <= new_floor <= state.cycle_tail.value());
        let tracked (Tracked(units), Tracked(permits)) = state.cycle_inst.slide_floor_pair(
            i1, id1, f1, w1, i2, id2, f2, w2, new_floor,
            &state.cycle_tail, &mut state.cycle_floor, &state.cycle_active_seq,
            &tok1_out, &tok2,
        );
        replenished = (units, permits);
        state.cycle_floor_auth.update(floor_tok, new_floor);
        assert(cycle_valid(key, state));
        parts = state.pack();
    });
    (
        CycleObserver { token: tok1_out, anchor: anchor1 },
        CycleObserver { token: tok2, anchor: anchor2 },
        replenished,
    )
}

/// Multi-round slot reuse lemma: an epoch write `credit` at or above `2 * life.end` guarantees
/// both ring vacancy (`life.end - life.consumed < slots`) and visibility of `life.next_seen()`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn epoch_authorizes_next_claim<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    state: LiveState<T, S>,
    life: LiveSlots<T, S>,
    credit: nat,
    producer_view: ThreadView,
)
    requires
        live_inv(key, state),
        state.tail.hist().value(state.tails@.tip()) & RESIZING == 0,
        ({
            let g = state.ledger@.generation_at(state.tails@.tip());
            let eg = GenEntry::from_parts(state.generations[g]);
            let f = eg.fixed@;
            let active = Life::from_parts(eg.life.unwrap());
            &&& life.valid()
            &&& life.key == active.key
            &&& life.consumed == active.consumed
            &&& life.vacated == active.vacated
            &&& life.points == active.points
            &&& life.loaned_word == active.loaned_word
            &&& life.empties == active.empties
            &&& life.floor == active.floor
            &&& life.frozen.is_none()
            &&& active.end <= life.end
            &&& state.epochs@.positions().contains_key(credit)
            &&& 2 * life.end <= state.epochs@.positions()[credit]
            &&& producer_view.contains(state.epoch.hist().thread_view(credit))
            &&& producer_view.contains(f.key.initial)
        }),
    ensures
        life.end - life.consumed < key.slots,
        producer_view.contains(life.next_seen()),
{
    reveal(initial_epoch_limit);
    reveal(live_inv);
    let g = state.ledger@.generation_at(state.tails@.tip());
    let eg = GenEntry::from_parts(state.generations[g]);
    let f = eg.fixed@;
    let active = Life::from_parts(eg.life.unwrap());
    let head = HeadRight::from_parts(state.head);
    let slots = key.slots as int;
    let first = f.key.first;
    assert(active.key == guarded_key(f.key, f.owner, f.share_id) && f.key.slots() == key.slots) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, state, g));
    };
    assert(state.phase_auth@.epoch_reuse_floor == 2 * first);
    if life.end < first + slots {
        assert(first <= life.consumed);
        assert(life.end - life.consumed < slots);
        life.first_round_seen();
        assert(life.next_seen() == f.key.initial);
    } else {
        assert(2 * life.end >= 2 * (first + slots));
        assert(state.epochs@.positions()[credit] > 2 * first + 2 * (slots - 1));
        assert(epoch_reuse_valid(key, state));
        let h = choose |h: nat| #[trigger] head.positions().contains_key(h)
            && state.epochs@.positions()[credit] <= head.positions()[h] + key.words.window()
            && state.epoch.hist().thread_view(credit).contains(head.word().hist().thread_view(h));
        assert(head.word().hist().contains_timestamp(h));
        assert(h <= head.tip());
        if h < head.tip() {
            assert(head.positions()[h] <= head.positions()[head.tip()]);
        }
        assert(head.positions()[h] <= 2 * active.consumed);
        assert(key.words.window() <= 2 * (slots - 1));
        assert(2 * (life.end - slots) <= head.positions()[h] - 2);
        assert(2 * (life.end - slots) < head.positions()[h]);
        assert(life.end - slots < life.consumed);
        assert(life.end - life.consumed < slots);
        life.next_slot_is_vacant();
        let slot = life.key.index(life.end);
        life.key.index_is_mod(life.end);
        assert(slot < slots);
        assert(life.vacated[slot].ticket == life.end - slots);
        assert(first <= life.vacated[slot].ticket);
        assert(active.vacated[slot] == life.vacated[slot]);
        assert(head_carries_vacated(active, head));
        assert(head.word().hist().thread_view(h).contains(active.vacated[slot].seen));
        ThreadView::contains_trans(producer_view, state.epoch.hist().thread_view(credit), head.word().hist().thread_view(h));
        ThreadView::contains_trans(producer_view, head.word().hist().thread_view(h), life.vacated[slot].seen);
    }
}

/// Rest predicate relating an extracted generation's `Life` to the remaining `LiveState`.
pub(in crate::queues) closed spec fn rest_matches_gen<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    generation: nat,
    life: LiveSlots<T, S>,
    link_point: Option<AtomicPointsTo<Marker<S>>>,
    rest: LiveRest<T, S>,
) -> bool {
    let (state, fixed, instance, link_word, successor, consumer_start, link_handoff) = rest;
    let entry: GenEntryParts<T, S> = (
        (fixed, instance),
        (((Some(life.spec_pack()), None), (Ghost(link_point), link_word)), (successor, (consumer_start, link_handoff))),
    );
    &&& !state.generations.contains_key(generation)
    &&& live_inv(key, LiveState { generations: state.generations.insert(generation, entry), ..state })
}

/// Different generations have disjoint data positions. Within the
/// matching generation a published position cannot still be claimed.
#[verifier::spinoff_prover]
proof fn claimed_position_is_unpublished<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, p: int,
)
    requires
        gen_intervals_valid(state.generations),
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
        state.generations.contains_key(g),
        ({
            let entry = GenEntry::from_parts(state.generations[g]);
            &&& entry.fixed@.key.first <= p
            &&& entry.retired.is_none()
            &&& entry.life matches Some(lp) && Life::from_parts(lp).state(p) is Claimed
            &&& gen_frozen(entry) matches Some(fr) ==> p < fr
        }),
    ensures !state.pub_table@.contains_key(p),
{
    let entry = GenEntry::from_parts(state.generations[g]);
    if state.pub_table@.contains_key(p) {
        reveal(pub_valid);
        reveal(gen_intervals_valid);
        let ghost published = state.pub_table@[p].0;
        assert(state.generations.contains_key(published));
        let ghost other = GenEntry::from_parts(state.generations[published]);
        assert(other.fixed@.key.first <= p);
        if g < published {
            assert(gen_frozen(entry).unwrap() <= other.fixed@.key.first);
            assert(false);
        } else if published < g {
            assert(gen_frozen(other).unwrap() <= entry.fixed@.key.first);
            assert(false);
        }
        assert(false);
    }
}

/// A winning reservation still owns the mark of an unpublished slot.
/// The position can occur in at most one generation, including after resize.
#[verifier::spinoff_prover]
proof fn pending_excludes_publication<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>,
    tracked granted: &LiveGrant<T, S>,
)
    requires
        live_inv(key, *state),
        observations::gen_issued(granted.2, key.gen_log),
        granted.0.right().ticket.instance_id() == granted.2.1@.1.key.registry,
    ensures
        0 <= granted.0.right().position,
        !state.pub_table@.contains_key(granted.0.right().position),
        state.consumer_auth@.gen_stamp <= granted.2.1@.0,
        GenEntry::from_parts(state.generations[granted.2.1@.0]).fixed@.key.first <= granted.0.right().position,
        granted.0.right().position < gen_end(GenEntry::from_parts(state.generations[granted.2.1@.0])),
        GenEntry::from_parts(state.generations[granted.2.1@.0]).life matches Some(lp) && {
            let life = Life::from_parts(lp);
            let p = granted.0.right().position;
            &&& life.consumed <= p < life.end
            &&& (life.frozen matches Some(fr) ==> p < fr)
        },
        state.generations.contains_key(granted.2.1@.0),
        gen_frozen(GenEntry::from_parts(state.generations[granted.2.1@.0])) matches Some(fr)
            ==> granted.0.right().position < fr,
        2 * (granted.0.right().position + 1) <= state.tails@.positions()[state.tails@.tip()],
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, &granted.2,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    let tracked right = granted.0.slot();
    use_type_invariant(right);
    let ghost p = right.position;
    let ghost g = granted.2.1@.0;
    if !state.generations.contains_key(g) {
        let tracked staged = state.staged_next.tracked_borrow();
        let ghost sn = StagedNext::from_parts(*staged);
        assert(sn.generation == g && sn.fixed@ == granted.2.1@.1);
        assert(phase_valid(key, *state));
        assert(Life::from_parts(sn.life).valid());
        assert(right.ticket.instance_id() == sn.instance.id());
        Life::pending_in_parts(&staged.1.0, &staged.0.1.1, right, None);
        assert(false);
    }
    let tracked parts = state.generations.tracked_borrow(g);
    let tracked inst = &parts.0.1;
    let ghost entry = GenEntry::from_parts(*parts);
    assert(gen_entry_valid(key, *state, g));
    assert(entry.fixed@ == granted.2.1@.1);
    assert(inst.id() == right.ticket.instance_id());
    if entry.retired.is_some() {
        let tracked ret = parts.1.0.0.1.tracked_borrow();
        inst.in_range(right.ticket.element(), &ret.0.1, &right.ticket);
        let ghost prior = RetiredLife::from_parts(*ret);
        assert(prior.valid(inst.id(), inst.first()));
        assert(prior.tickets.contains_key(p));
        let tracked ticket = ret.1.0.tracked_borrow(p);
        inst.agrees(right.ticket.element(), ticket.element(), &right.ticket, ticket);
        ret.1.1.tracked_borrow(p).agree(&right.mark);
        assert(false);
    }
    let tracked lp = parts.1.0.0.0.tracked_borrow();
    let ghost life = Life::from_parts(*lp);
    assert(life.valid_with_link(entry.link_point@));
    Life::pending_in_parts(lp, inst, right, entry.link_point@);
    assert(life.state(p) is Claimed);
    assert(entry.fixed@.key.first <= p < life.end);
    assert(life.with_link_word(entry.link_point@).valid());
    assert(life.consumed <= p);
    if life.frozen.is_some() {
        assert(p < life.frozen.unwrap());
    }
    live_mark_before_tail(key, *state, g, p);
    claimed_position_is_unpublished(key, *state, g, p);
}

/// A live slot and its publication must come from the same chunk. Reuse can
/// repeat a slot index or address, but never a logical position.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn retiring_publication<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, life: LiveSlots<T, S>,
)
    requires
        live_inv(key, state),
        state.consumer_auth@.gen_stamp == g,
        state.generations.contains_key(g),
        GenEntry::from_parts(state.generations[g]).life matches Some(lp) && life == Life::from_parts(lp),
        life.marks.contains_key(life.consumed),
        !(life.state(life.consumed) is Claimed),
        Some(life.consumed) != life.frozen,
    ensures
        state.consumer_auth@.gen_consumed == life.consumed,
        state.pub_table@.contains_key(life.consumed),
        state.pub_table@[life.consumed].0 == g,
        state.pub_table@[life.consumed].1 == life.marks[life.consumed].id(),
        life.reader@.lent matches Some(record) ==> state.pub_table@[life.consumed].2 == S::item(record.0),
{
    reveal(live_inv);
    reveal(pub_valid);
    reveal(gen_entry_valid_fields);
    reveal(gen_intervals_valid);
    let p = life.consumed;
    let entry = GenEntry::from_parts(state.generations[g]);
    assert(gen_entry_valid(key, state, g));
    assert(life.valid_with_link(entry.link_point@));
    assert(entry.fixed@.key.first <= p);
    if life.frozen.is_some() {
        assert(p < life.frozen.unwrap());
    }
    assert(state.pub_table@.contains_key(p));
    let published = state.pub_table@[p].0;
    assert(state.generations.contains_key(published));
    let other = GenEntry::from_parts(state.generations[published]);
    assert(other.fixed@.key.first <= p);
    if g < published {
        assert(gen_frozen(entry).unwrap() <= other.fixed@.key.first);
        assert(false);
    } else if published < g {
        assert(gen_frozen(other).unwrap() <= entry.fixed@.key.first);
        assert(p < gen_frozen(other).unwrap());
        assert(false);
    }
}

/// A chunk can accommodate at most one data window starting at its
/// first unconsumed ticket. This also holds while a link is being installed
/// and when the consumer has crossed it before the tail is unfrozen.
#[verifier::spinoff_prover]
proof fn live_data_window<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, q: int,
)
    requires
        live_inv(key, state),
        !key.words.bounded(),
        key.words.window() == 2 * (key.slots as int - 1),
        state.consumer_auth@.gen_stamp <= g,
        state.generations.contains_key(g),
        q < gen_end(GenEntry::from_parts(state.generations[g])),
        gen_frozen(GenEntry::from_parts(state.generations[g])) matches Some(fr) ==> q < fr,
    ensures
        2 * (q + 1) <= 2 * state.consumer_auth@.gen_consumed + key.words.window()
            || 2 * (q + 1) <= 2 * GenEntry::from_parts(state.generations[g]).fixed@.key.first + key.words.window(),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);

    let entry = GenEntry::from_parts(state.generations[g]);
    let life = Life::from_parts(entry.life.unwrap());
    assert(gen_entry_valid(key, state, g));
    assert(entry.life.is_some() && entry.retired.is_none());
    assert(life.with_link_word(entry.link_point@).valid());
    assert(life.consumed == state.consumer_auth@.gen_consumed || life.consumed == entry.fixed@.key.first);
    assert(q < life.end);
    if life.frozen.is_some() {
        // The last physical slot belongs to LINK.
        assert(q < life.frozen.unwrap());
        assert(life.end == life.frozen.unwrap() + 1);
        assert(life.end - life.consumed <= key.slots);
    } else {
        let tip = state.tails@.tip();
        let active = state.ledger@.generation_at(tip);
        assert(state.generations.contains_key(active));
        if g < active {
            reveal(gen_intervals_valid);
            assert(gen_frozen(entry).is_some());
            assert(false);
        }
        assert(g == active);
        assert(active_gen_valid(key, state));
        assert(state.tail.hist().value(tip) & RESIZING == 0);
        assert(state.consumer_auth@.head_pos <= 2 * life.consumed);
        assert(state.phase_auth@.epoch_reuse_floor == 2 * entry.fixed@.key.first);
        state.tails@.positions_cover(state.tail);
        coherence::unfrozen_below_epoch_tip(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, tip,
        );
        active_credit_limit(key, state);
    }
}

/// A later ticket outside the current data window must be in a later
/// generation. Either ticket can still be waiting for its producer.
#[verifier::spinoff_prover]
proof fn later_chunk<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, p: int, h: nat, q: int,
)
    requires
        live_inv(key, state),
        !key.words.bounded(),
        key.words.window() == 2 * (key.slots as int - 1),
        state.consumer_auth@.gen_consumed <= p < q,
        state.generations.contains_key(g),
        GenEntry::from_parts(state.generations[g]).fixed@.key.first <= p,
        state.generations.contains_key(h),
        q < gen_end(GenEntry::from_parts(state.generations[h])),
        gen_frozen(GenEntry::from_parts(state.generations[h])) matches Some(fr) ==> q < fr,
        2 * (q + 1) <= state.tails@.positions()[state.tails@.tip()],
        2 * p + key.words.window() < 2 * (q + 1),
    ensures g < h,
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    reveal(gen_intervals_valid);
    let later = GenEntry::from_parts(state.generations[h]);
    let c = state.consumer_auth@;
    if h < g {
        assert(gen_frozen(later).unwrap() <= GenEntry::from_parts(state.generations[g]).fixed@.key.first);
        assert(false);
    }
    if h == g {
        if h < c.gen_stamp {
            if state.generations.contains_key(c.gen_stamp) {
                let cur = GenEntry::from_parts(state.generations[c.gen_stamp]);
                assert(gen_entry_valid(key, state, c.gen_stamp));
                assert(gen_frozen(later).unwrap() <= cur.fixed@.key.first);
                assert(cur.fixed@.key.first <= c.gen_consumed);
            } else {
                // The successor is staged. No data past the boundary has been reserved yet.
                assert(RESIZING == 1) by (compute);
                assert(state.staged_next.is_some());
                assert(state.tails@.positions()[state.tails@.tip()] == 2 * c.gen_consumed + 1);
            }
            assert(false);
        }
        live_data_window(key, state, h, q);
        assert(false);
    }
}

/// Publication receipts cannot name the still-pending ticket.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn pending_position<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>, tracked credit: OpenInvariantCredit,
    tracked granted: &LiveGrant<T, S>, tracked receipt: Option<&PubReceipt<T>>,
)
    requires
        observations::gen_issued(granted.2, shared.constant().gen_log),
        granted.0.right().ticket.instance_id() == granted.2.1@.1.key.registry,
        receipt matches Some(r) ==> observations::pub_issued(*r, shared.constant().pub_log),
    ensures
        0 <= granted.0.right().position,
        receipt matches Some(r) ==> r.1@.0 != granted.0.right().position,
        receipt matches Some(r) ==> (
            !shared.constant().words.bounded()
            && shared.constant().words.window() == 2 * (shared.constant().slots as int - 1)
            && granted.0.right().position < r.1@.0
            && 2 * granted.0.right().position + shared.constant().words.window() < 2 * (r.1@.0 + 1)
            ==> granted.2.1@.0 < r.1@.1
        ),
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked state = LiveState::unpack(parts);
        pending_excludes_publication(shared.constant(), &state, granted);
        super::fifo::pending(state.pub_table@, state.consumer_auth@.gen_consumed, granted.0.right().position);
        if let Some(r) = receipt {
            observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, r, state.pub_table@);
            if !shared.constant().words.bounded()
                && shared.constant().words.window() == 2 * (shared.constant().slots as int - 1)
                && granted.0.right().position < r.1@.0
                && 2 * granted.0.right().position + shared.constant().words.window() < 2 * (r.1@.0 + 1)
            {
                publication_before_tail(shared.constant(), state, r.1@.0);
                later_chunk(
                    shared.constant(), state, granted.2.1@.0, granted.0.right().position,
                    r.1@.1, r.1@.0,
                );
            }
        }
        parts = state.pack();
    });
}

/// Opens generation `generation` (active or older/frozen) for one slot publication.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn open_generation<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked mut state: LiveState<T, S>,
    generation: nat,
    life_key: LifeKey<LiveRecord<T, S>, LiveVacancy<T, S>, Marker<S>>,
    tracked instance: TicketInstance,
    tracked receipt: &LiveGenReceipt<T, S>,
    tracked right: &SlotRight,
) -> (tracked out: (LiveSlots<T, S>, Ghost<Option<AtomicPointsTo<Marker<S>>>>, LiveRest<T, S>))
    requires
        live_inv(key, state),
        observations::gen_issued(*receipt, key.gen_log),
        receipt.1@.0 == generation,
        life_key == guarded_key(receipt.1@.1.key, receipt.1@.1.owner, receipt.1@.1.share_id),
        instance == receipt.1@.1.instance,
        right.ticket.instance_id() == life_key.registry,
    ensures
        out.0.valid_with_link(out.1@),
        out.0.key == life_key,
        out.0.instance == instance,
        rest_matches_gen(key, generation, out.0, out.1@, out.2),
{
    reveal(live_inv);
    let ghost orig = state;
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, receipt,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    if !state.generations.contains_key(generation) {
        let tracked sn = StagedNext::unpack(state.staged_next.tracked_take());
        assert(sn.generation == generation && sn.fixed@ == receipt.1@.1);
        assert(phase_valid(key, orig));
        use_type_invariant(right);
        let tracked sn_life = Life::unpack(sn.life, sn.instance);
        sn_life.instance.in_range(right.ticket.element(), &sn_life.next, &right.ticket);
        assert(false);
    }
    assert(state.generations.contains_key(generation));
    let tracked entry_parts = state.generations.tracked_remove(generation);
    let tracked GenEntry { fixed, instance: entry_inst, life: opt_life, retired: opt_retired, link_point, link_word, successor, consumer_start, link_handoff } =
        GenEntry::unpack(entry_parts);
    assert(gen_entry_valid(key, orig, generation));
    if opt_retired.is_some() {
        reveal(gen_entry_valid_fields);
        let tracked ret = RetiredLife::unpack(opt_retired.tracked_unwrap());
        ret.contradict_claimed(&entry_inst, right);
        assert(false);
    }
    assert(opt_life.is_some()) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, orig, generation));
    };
    let tracked parts = opt_life.tracked_unwrap();
    assert(entry_inst == receipt.1@.1.instance
        && Life::from_parts(parts).instance == receipt.1@.1.instance
        && Life::from_parts(parts).key == life_key
        && Life::from_parts(parts).valid_with_link(link_point@)
    ) by {
        reveal(gen_entry_valid_fields);
    };
    let tracked life = Life::unpack(parts, instance);
    let ghost rebuilt_entry: GenEntryParts<T, S> = (
        (fixed, entry_inst),
        (((Some(life.spec_pack()), None), (link_point, link_word)), (successor, (consumer_start, link_handoff))),
    );
    assert(life == Life::from_parts(parts));
    life.from_parts_spec_pack();
    let ghost re_ge = GenEntry::from_parts(rebuilt_entry);
    let ghost orig_ge = GenEntry::from_parts(entry_parts);
    assert(re_ge.fixed == orig_ge.fixed && re_ge.instance == orig_ge.instance
        && re_ge.life.is_some() && re_ge.retired.is_none()
        && Life::from_parts(re_ge.life.unwrap()) == Life::from_parts(orig_ge.life.unwrap())
        && re_ge.link_point == orig_ge.link_point && re_ge.link_word == orig_ge.link_word
        && re_ge.successor == orig_ge.successor
        && re_ge.consumer_start == orig_ge.consumer_start && re_ge.link_handoff == orig_ge.link_handoff);
    let ghost rebuilt = LiveState {
        generations: state.generations.insert(generation, rebuilt_entry),
        ..state
    };
    assert(rebuilt.generations.dom() =~= orig.generations.dom());
    preserve_repacked_gen(key, orig, rebuilt, generation);
    (life, link_point, (state, fixed, entry_inst, link_word, successor, consumer_start, link_handoff))
}

#[verifier::spinoff_prover]
proof fn close_generation_pub_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    state: LiveState<T, S>,
    generation: nat,
    position: int,
    mark_id: Loc,
    item: T,
    pub_view: ThreadView,
    before: LiveSlots<T, S>,
    life: LiveSlots<T, S>,
    link_point: Option<AtomicPointsTo<Marker<S>>>,
)
    requires
        live_inv(key, prior),
        prior.generations.contains_key(generation),
        state.generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| prior.generations.contains_key(gx) && gx != generation ==>
            #[trigger] state.generations[gx] == prior.generations[gx],
        ({
            let eb = GenEntry::from_parts(prior.generations[generation]);
            let ea = GenEntry::from_parts(state.generations[generation]);
            &&& eb.life matches Some(lb) && Life::from_parts(lb) == before
            &&& ea.life matches Some(la) && Life::from_parts(la) == life
            &&& eb.retired.is_none() && ea.retired.is_none()
            &&& ea.fixed == eb.fixed
            &&& ea.link_point@ == link_point && eb.link_point@ == link_point
        }),
        state.pub_table@ == prior.pub_table@.insert(position, (generation, mark_id, item, pub_view)),
        state.pub_slots_map.value() == prior.pub_slots_map.value().insert(position, (generation, mark_id)),
        0 <= position,
        before.key.first <= position < before.end,
        life.valid_with_link(link_point),
        life.key == before.key,
        life.consumed == before.consumed,
        life.end == before.end,
        life.frozen == before.frozen,
        life.floor == before.floor,
        life.reader@ == before.reader@,
        before.marks.contains_key(position),
        before.state(position) is Claimed,
        Some(position) != before.frozen,
        life.marks.contains_key(position),
        life.marks[position].id() == mark_id,
        life.marks[position]@.granted == before.marks[position]@.granted,
        life.state(position) is Published,
        life.records.contains_key(position),
        S::item(life.records[position].0) == item,
        pub_view.contains(before.marks[position]@.granted),
        ({
            let full = life.with_link_word(link_point);
            let slot = before.key.index(position);
            &&& full.messages[slot] matches Some(msg)
            &&& msg.message == pub_view
            &&& full.all_points()[slot].get_timestamp(pub_view) matches Some(f) && msg.stamp <= f
        }),
        forall |i: usize| i < before.key.slots() && i != before.key.index(position) ==>
            #[trigger] life.with_link_word(link_point).all_points()[i]
                == before.with_link_word(link_point).all_points()[i]
            && life.with_link_word(link_point).messages[i]
                == before.with_link_word(link_point).messages[i],
        forall |p: int| before.marks.contains_key(p) && p != position ==> #[trigger] life.marks[p] == before.marks[p],
        forall |p: int| p != position && #[trigger] life.records.contains_key(p) ==>
            before.records.contains_key(p) && life.records[p] == before.records[p],
    ensures
        pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value()),
{
    reveal(live_inv);
    ThreadView::contains_refl(pub_view);
    reveal(pub_valid);
    let ghost eg_gen = GenEntry::from_parts(state.generations[generation]);
    assert(
        before.valid_with_link(link_point)
        && before.key == guarded_key(eg_gen.fixed@.key, eg_gen.fixed@.owner, eg_gen.fixed@.share_id)
    ) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior, generation));
    };
    assert(state.pub_slots_map.value().dom() =~= state.pub_table@.dom());
    assert forall |p: int| #[trigger] state.pub_table@.contains_key(p) implies {
        let (g, mid, it, pv) = state.pub_table@[p];
        &&& 0 <= p
        &&& state.pub_slots_map.value().contains_key(p)
        &&& state.pub_slots_map.value()[p] == (g, mid)
        &&& state.generations.contains_key(g)
        &&& ({
            let eg = GenEntry::from_parts(state.generations[g]);
            let slot = eg.fixed@.key.index(p);
            match (eg.life, eg.retired) {
                (Some(lp), None) => {
                    let l = Life::from_parts(lp);
                    &&& eg.fixed@.key.first <= p < l.end
                    &&& (l.frozen matches Some(fr) ==> p < fr)
                    &&& l.marks.contains_key(p)
                    &&& l.marks[p].id() == mid
                    &&& pv.contains(l.marks[p]@.granted)
                    &&& !(l.state(p) is Claimed)
                    &&& (l.records.contains_key(p) ==> S::item(l.records[p].0) == it)
                    &&& (p == l.consumed ==> (l.reader@.lent matches Some(lent_rec) ==> S::item(lent_rec.0) == it))
                    &&& (l.state(p) is Loaned ==> (l.messages[slot] matches Some(msg) && msg.message.contains(pv)))
                    &&& (l.state(p) is Published ==> {
                        let full = l.with_link_word(eg.link_point@);
                        &&& full.messages[slot] matches Some(msg)
                        &&& msg.message.contains(pv)
                        &&& (pv.contains(msg.message)
                            || (p == l.consumed && l.floor.contains(msg.message)))
                        &&& (
                            (full.all_points()[slot].get_timestamp(pv) matches Some(f) && msg.stamp <= f)
                            || (p == l.consumed
                                && (full.all_points()[slot].get_timestamp(l.floor) matches Some(f)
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
        if p == position {
            let eg = GenEntry::from_parts(state.generations[generation]);
            assert(
                before.valid_with_link(link_point)
                && before.key == guarded_key(eg.fixed@.key, eg.fixed@.owner, eg.fixed@.share_id)
            ) by {
                reveal(gen_entry_valid_fields);
                assert(gen_entry_valid(key, prior, generation));
            };
            assert(eg.fixed@.key.index(position) == before.key.index(position));
            if life.frozen.is_some() {
                let fr = life.frozen.unwrap();
                assert(life.with_link_word(link_point).valid());
                assert(life.end == fr + 1);
                assert(position < before.frozen.unwrap());
            }
            if position == life.consumed {
                let full_l = life.with_link_word(link_point);
                assert(full_l.valid());
                assert(!(full_l.state(position) is Loaned));
                assert(life.reader@.lent.is_none());
            }
        } else {
            assert(prior.pub_table@.contains_key(p));
            assert(pub_valid(key, prior.generations, prior.pub_table@, prior.pub_slots_map.value()));
            let (g, _, _, _) = prior.pub_table@[p];
            if g == generation {
                assert(before.marks.contains_key(p));
                assert(life.marks[p] == before.marks[p]);
                if life.records.contains_key(p) {
                    assert(before.records.contains_key(p));
                    assert(life.records[p] == before.records[p]);
                }
                if life.state(p) is Published {
                    assert(before.state(p) is Published);
                    assert(before.valid_with_link(link_point)) by {
                        reveal(gen_entry_valid_fields);
                        assert(gen_entry_valid(key, prior, generation));
                    };
                    let full_before = before.with_link_word(link_point);
                    assert(full_before.valid());
                    assert(full_before.live(p) && full_before.live(position));
                    let p_slot = before.key.index(p);
                    let pos_slot = before.key.index(position);
                    before.key.index_is_mod(p);
                    if p_slot == pos_slot {
                        full_before.key.same_slot_same_position(p, position);
                        assert(false);
                    }
                    assert(p_slot != pos_slot);
                    assert(life.with_link_word(link_point).all_points()[p_slot] == full_before.all_points()[p_slot]);
                    assert(life.with_link_word(link_point).messages[p_slot] == full_before.messages[p_slot]);
                }
            }
        }
    };
    assert forall |g: nat| #[trigger] state.generations.contains_key(g) implies {
        let eg = GenEntry::from_parts(state.generations[g]);
        eg.life matches Some(lp) ==> {
            let lx = Life::from_parts(lp);
            forall |p: int| #[trigger] lx.marks.contains_key(p)
                && !(lx.state(p) is Claimed)
                && Some(p) != lx.frozen
                ==> state.pub_table@.contains_key(p)
        }
    } by {
        assert(pub_valid(key, prior.generations, prior.pub_table@, prior.pub_slots_map.value()));
        assert(prior.generations.contains_key(g));
        if g == generation {
            assert forall |p: int| #[trigger] life.marks.contains_key(p)
                && !(life.state(p) is Claimed)
                && Some(p) != life.frozen
                implies state.pub_table@.contains_key(p) by {
                if p != position {
                    assert(before.marks.contains_key(p));
                    assert(life.marks[p] == before.marks[p]);
                    assert(prior.pub_table@.contains_key(p));
                }
            };
        }
    };
}

#[verifier::spinoff_prover]
proof fn close_generation_gen_entries<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    state: LiveState<T, S>,
    generation: nat,
    position: int,
    before: LiveSlots<T, S>,
    life: LiveSlots<T, S>,
    link_point: Option<AtomicPointsTo<Marker<S>>>,
)
    requires
        live_inv(key, prior),
        prior.generations.contains_key(generation),
        state.tail == prior.tail,
        state.tails == prior.tails,
        state.epoch == prior.epoch,
        state.epochs == prior.epochs,
        state.ledger == prior.ledger,
        state.staged_next == prior.staged_next,
        state.consumer_auth == prior.consumer_auth,
        state.generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| prior.generations.contains_key(gx) && gx != generation ==>
            #[trigger] state.generations[gx] == prior.generations[gx],
        ({
            let eb = GenEntry::from_parts(prior.generations[generation]);
            let ea = GenEntry::from_parts(state.generations[generation]);
            &&& eb.life matches Some(lb) && Life::from_parts(lb) == before
            &&& ea.life matches Some(la) && Life::from_parts(la) == life
            &&& eb.retired.is_none() && ea.retired.is_none()
            &&& ea.fixed == eb.fixed
            &&& ea.instance == eb.instance
            &&& ea.link_point == eb.link_point && ea.link_point@ == link_point
            &&& ea.link_word == eb.link_word
            &&& ea.successor == eb.successor
            &&& ea.consumer_start == eb.consumer_start
            &&& ea.link_handoff == eb.link_handoff
        }),
        life.valid_with_link(link_point),
        life.loaned_word == before.loaned_word,
        life.key == before.key,
        life.consumed == before.consumed,
        life.instance == before.instance,
        life.frozen == before.frozen,
        life.marks.dom() == before.marks.dom(),
        before.marks.contains_key(position),
        life.marks.contains_key(position),
        life.marks[position]@.granted == before.marks[position]@.granted,
        forall |p: int| before.marks.contains_key(p) && p != position ==> #[trigger] life.marks[p] == before.marks[p],
    ensures
        forall |g: nat| #[trigger] state.generations.contains_key(g) ==> gen_entry_valid(key, state, g),
{
    assert(forall |g: nat| #[trigger] prior.generations.contains_key(g) ==> gen_entry_valid(key, prior, g)) by {
        reveal(live_inv);
    };
    assert forall |g: nat| #[trigger] state.generations.contains_key(g) implies gen_entry_valid(key, state, g) by {
        reveal(gen_entry_valid_fields);
        if g != generation {
            assert(prior.generations.contains_key(g));
            assert(state.generations[g] == prior.generations[g]);
            assert(gen_entry_valid(key, prior, g));
            let eg_g = GenEntry::from_parts(state.generations[g]);
            if eg_g.link_handoff.is_some() {
                let lh = FrozenLinkHandoff::from_parts(eg_g.link_handoff.unwrap());
                if state.generations.contains_key(lh.next_gen) {
                    assert(GenEntry::from_parts(state.generations[lh.next_gen]).fixed
                        == GenEntry::from_parts(prior.generations[lh.next_gen]).fixed);
                    assert(GenEntry::from_parts(state.generations[lh.next_gen]).consumer_start
                        == GenEntry::from_parts(prior.generations[lh.next_gen]).consumer_start);
                }
            }
        } else {
            assert(gen_entry_valid(key, prior, generation));
            let f = GenEntry::from_parts(state.generations[generation]).fixed@;
            assert forall |p: int| #[trigger] life.marks.contains_key(p) && Some(p) != life.frozen implies {
                &&& life.marks[p]@.granted.contains(f.key.initial)
                &&& exists |t: nat| #[trigger] state.tails@.positions().contains_key(t)
                    && 2 * (p + 1) <= state.tails@.positions()[t]
                    && view_covers_tail(
                        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int,
                        life.marks[p]@.granted, t,
                    )
            } by {
                if p != position {
                    assert(before.marks.contains_key(p));
                    assert(life.marks[p] == before.marks[p]);
                } else {
                    assert(before.marks.contains_key(position));
                    assert(life.marks[position]@.granted == before.marks[position]@.granted);
                }
            };
        }
    };
}

/// Closes generation `generation` after `publish_claimed_word` updated a single claimed slot,
/// registering `(position, generation, mark_id, item, pub_view)` into the append-only publication log
/// and linear slot registry.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn close_generation<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    generation: nat,
    position: int,
    mark_id: Loc,
    item: T,
    pub_view: ThreadView,
    tracked life: LiveSlots<T, S>,
    link_point: Option<AtomicPointsTo<Marker<S>>>,
    before: LiveSlots<T, S>,
    tracked rest: LiveRest<T, S>, tracked payment: CyclePermits,
) -> (tracked out: (LiveState<T, S>, LivePubAuth<T>))
    requires
        payment.instance_id() == key.cycle.id(), payment.count() == 2,
        rest_matches_gen(key, generation, before, link_point, rest),
        key.observer.is_none() || key.cursor_only,
        life.valid_with_link(link_point),
        life.loaned_word == before.loaned_word,
        life.key == before.key,
        life.instance == before.instance,
        life.consumed == before.consumed,
        life.end == before.end,
        life.frozen == before.frozen,
        life.floor == before.floor,
        life.vacated == before.vacated,
        life.empties == before.empties,
        life.link_view == before.link_view,
        life.reader@ == before.reader@,
        before.key.first <= position < before.end,
        before.marks.contains_key(position),
        before.state(position) is Claimed,
        Some(position) != before.frozen,
        life.marks.contains_key(position),
        life.marks[position].id() == mark_id,
        life.marks[position]@.granted == before.marks[position]@.granted,
        life.state(position) is Published,
        life.records.contains_key(position),
        S::item(life.records[position].0) == item,
        pub_view.contains(before.marks[position]@.granted),
        ({
            let full = life.with_link_word(link_point);
            let slot = before.key.index(position);
            &&& full.messages[slot] matches Some(msg)
            &&& msg.message == pub_view
            &&& full.all_points()[slot].get_timestamp(pub_view) matches Some(f) && msg.stamp <= f
        }),
        forall |i: usize| i < before.key.slots() && i != before.key.index(position) ==>
            #[trigger] life.with_link_word(link_point).all_points()[i]
                == before.with_link_word(link_point).all_points()[i]
            && life.with_link_word(link_point).messages[i]
                == before.with_link_word(link_point).messages[i],
        forall |p: int| before.marks.contains_key(p) && p != position ==> #[trigger] life.marks[p] == before.marks[p],
        forall |p: int| p != position && #[trigger] life.records.contains_key(p) ==>
            before.records.contains_key(p) && life.records[p] == before.records[p],
        forall |p: int| before.records.contains_key(p) && p != position ==>
            #[trigger] life.records.contains_key(p) && life.records[p] == before.records[p],
        forall |i: usize| i < before.key.slots() ==>
            #[trigger] life.with_link_word(link_point).all_points()[i].loc()
                == before.with_link_word(link_point).all_points()[i].loc()
            && life.with_link_word(link_point).all_points()[i].hist().get(life.empties[i])
                == before.with_link_word(link_point).all_points()[i].hist().get(before.empties[i]),
    ensures
        live_inv(key, out.0),
        0 <= position,
        observations::pub_issued(out.1.0, key.pub_log),
        out.1.0.1@ == (position, generation, mark_id, item, pub_view),
        out.1.1.instance_id() == key.pub_slots.id(),
        out.1.1.element() == position,
{
    reveal(live_inv);
    let tracked (mut state, fixed, instance, link_word, successor, consumer_start, link_handoff) = rest;
    let ghost prior_entry: GenEntryParts<T, S> = (
        (fixed, instance),
        (((Some(before.spec_pack()), None), (Ghost(link_point), link_word)), (successor, (consumer_start, link_handoff))),
    );
    before.from_parts_spec_pack();
    let ghost prior = LiveState { generations: state.generations.insert(generation, prior_entry), ..state };
    assert(live_inv(key, prior));
    assert(prior.generations.contains_key(generation));
    assert(0 <= fixed@.key.first <= position
        && before.key == guarded_key(fixed@.key, fixed@.owner, fixed@.share_id)
        && life.marks.dom() == before.marks.dom()
    ) by {
        reveal(gen_entry_valid_fields);
        assert(gen_entry_valid(key, prior, generation));
        let full_b = before.with_link_word(link_point);
        let full_l = life.with_link_word(link_point);
        assert(full_b.valid() && full_l.valid());
        assert(life.marks.dom() =~= before.marks.dom());
    };

    // Prove global position uniqueness across all generations via `gen_intervals_valid`.
    assert(!prior.pub_table@.contains_key(position)) by {
        reveal(pub_valid);
        reveal(gen_intervals_valid);
        if prior.pub_table@.contains_key(position) {
            assert(pub_valid(key, prior.generations, prior.pub_table@, prior.pub_slots_map.value()));
            let (g_prev, _, _, _) = prior.pub_table@[position];
            assert(prior.generations.contains_key(g_prev));
            let eg_prev = GenEntry::from_parts(prior.generations[g_prev]);
            if g_prev == generation {
                let l_prev = Life::from_parts(eg_prev.life.unwrap());
                assert(l_prev == before);
                assert(!(before.state(position) is Claimed));
            } else if g_prev < generation {
                assert(gen_intervals_valid(prior.generations));
                assert(gen_frozen(eg_prev) matches Some(fr_prev) && fr_prev <= before.key.first);
                let fr_prev = gen_frozen(eg_prev).unwrap();
                assert(position < fr_prev);
            } else {
                assert(gen_intervals_valid(prior.generations));
                assert(before.frozen matches Some(fr) && fr <= eg_prev.fixed@.key.first && before.end == fr + 1);
                assert(position < before.frozen.unwrap());
            }
        }
    };
    assert(!state.pub_slots_map.value().contains_key(position)) by {
        reveal(pub_valid);
    };

    state.cycle_inst.release_position(position, payment, &mut state.published);
    let tracked pos_tok = state.pub_slots_inst.record(position, generation, mark_id, &mut state.pub_slots_map);
    let ghost prior_pub_table = prior.pub_table@;
    let ghost next_pub_table = prior_pub_table.insert(position, (generation, mark_id, item, pub_view));
    super::fifo::publish(prior_pub_table, prior.consumer_auth@.gen_consumed,
        position, (generation, mark_id, item, pub_view));
    observations::preserve_pub(state.pub_log, state.pub_log_inst, prior_pub_table, position, generation, mark_id, item, pub_view);
    let tracked pub_receipt = observations::register_pub(
        &mut state.pub_log, &state.pub_log_inst, next_pub_table, position, generation, mark_id, item, pub_view,
    );
    state.pub_table = Ghost(next_pub_table);

    let tracked new_entry = GenEntry {
        fixed, instance, life: Some(life.pack()), retired: None, link_point: Ghost(link_point), link_word,
        successor, consumer_start, link_handoff,
    };
    state.generations.tracked_insert(generation, new_entry.pack());
    assert(state.generations.dom() =~= prior.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior.generations, prior.staged_next));
    assert(words_valid(key, state));
    assert(phase_valid(key, state));
    assert(consumer_valid(key, state));
    close_generation_gen_entries(key, prior, state, generation, position, before, life, link_point);
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert forall |g1: nat, g2: nat|
            #[trigger] state.generations.contains_key(g1)
            && #[trigger] state.generations.contains_key(g2)
            && g1 < g2 implies {
            let e1 = GenEntry::from_parts(state.generations[g1]);
            let f1 = e1.fixed@;
            let f2 = GenEntry::from_parts(state.generations[g2]).fixed@;
            &&& gen_frozen(e1) matches Some(fr)
            &&& f1.key.first < fr <= f2.key.first
            &&& gen_end(e1) == fr + 1
            &&& (e1.link_handoff matches Some(lh) ==> FrozenLinkHandoff::from_parts(lh).next_gen <= g2)
        } by {
            assert(prior.generations.contains_key(g1) && prior.generations.contains_key(g2));
            assert(gen_intervals_valid(prior.generations));
        };
    };
    close_generation_pub_valid(
        key, prior, state, generation, position, mark_id, item, pub_view, before, life, link_point,
    );
    assert(active_gen_valid(key, state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior.tail, prior.tails@, prior.ledger@, prior.generations));
        assert forall |s: nat| #[trigger] state.tails@.positions().contains_key(s)
            && state.tail.hist().value(s) & RESIZING == 0 implies {
            let g = state.ledger@.generation_at(s);
            let eg = GenEntry::from_parts(state.generations[g]);
            &&& state.ledger@.has_tail(s)
            &&& state.generations.contains_key(g)
            &&& (g == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
            &&& (g == key.first_gen || eg.successor.is_none()
                || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                    && eg.fixed@.successor_empty <= f))
        } by {
            assert(prior.tails@.positions().contains_key(s));
            let g = state.ledger@.generation_at(s);
            assert(GenEntry::from_parts(state.generations[g]).fixed == GenEntry::from_parts(prior.generations[g]).fixed);
            assert(GenEntry::from_parts(state.generations[g]).successor == GenEntry::from_parts(prior.generations[g]).successor);
        };
    };
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state)) by { reveal(head_bounds_valid); };
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
    (state, (pub_receipt, pos_tok))
}

/// Preserves `live_inv` when a single generation `g` was unpacked and repacked with
/// identical logical `GenEntry` and `Life` state.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn preserve_repacked_gen<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    prior: LiveState<T, S>,
    state: LiveState<T, S>,
    g: nat,
)
    requires
        live_inv(key, prior),
        prior.generations.contains_key(g),
        state == (LiveState { generations: state.generations, ..prior }),
        state.generations.dom() =~= prior.generations.dom(),
        forall |gx: nat| prior.generations.contains_key(gx) && gx != g ==>
            #[trigger] state.generations[gx] == prior.generations[gx],
        ({
            let eb = GenEntry::from_parts(prior.generations[g]);
            let ea = GenEntry::from_parts(state.generations[g]);
            &&& ea.fixed == eb.fixed
            &&& ea.instance == eb.instance
            &&& ea.life.is_some() == eb.life.is_some()
            &&& (eb.life matches Some(lp_b) ==> Life::from_parts(ea.life.unwrap()) == Life::from_parts(lp_b))
            &&& ea.retired == eb.retired
            &&& ea.link_point == eb.link_point
            &&& ea.link_word == eb.link_word
            &&& ea.successor == eb.successor
            &&& ea.consumer_start == eb.consumer_start
            &&& ea.link_handoff == eb.link_handoff
        }),
    ensures
        live_inv(key, state),
{
    reveal(live_inv);
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior.generations));
    assert(all_gen_fixed_map(state.generations, state.staged_next)
        =~= all_gen_fixed_map(prior.generations, prior.staged_next));
    assert(words_valid(key, state));
    assert(phase_valid(key, state));
    assert(consumer_valid(key, state));
    assert forall |gx: nat| #[trigger] state.generations.contains_key(gx) implies gen_entry_valid(key, state, gx) by {
        reveal(gen_entry_valid_fields);
        assert(prior.generations.contains_key(gx));
        assert(gen_entry_valid(key, prior, gx));
    };
    assert(gen_intervals_valid(state.generations)) by {
        reveal(gen_intervals_valid);
        assert(gen_intervals_valid(prior.generations));
    };
    assert(pub_valid(key, state.generations, state.pub_table@, state.pub_slots_map.value())) by {
        reveal(pub_valid);
        assert(pub_valid(key, prior.generations, prior.pub_table@, prior.pub_slots_map.value()));
    };
    assert(active_gen_valid(key, state));
    assert(tail_views_valid(key, state.tail, state.tails@, state.ledger@, state.generations)) by {
        reveal(tail_views_valid);
        assert(tail_views_valid(key, prior.tail, prior.tails@, prior.ledger@, prior.generations));
    };
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state)) by { reveal(head_bounds_valid); };
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
}

/// Global inter-call FIFO ordering: whenever operation 2 starts at a view containing operation 1's
/// completion view, operation 1's last published position strictly precedes operation 2's first position.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn fifo_order_positions<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked end_read_1: &TailRead,
    tracked start_bound_2: &StartBound,
    r1_last_pos: int,
    r2_first_pos: int,
)
    requires
        observations::issued(*end_read_1, shared.constant().tail_reads),
        end_read_1.1@.1 >= 2 * r1_last_pos + 1,
        observations::start_bound_issued(*start_bound_2, shared.constant().start_bounds),
        start_bound_2.1@.2 == 2 * r2_first_pos,
        start_bound_2.1@.0.contains(end_read_1.1@.0.observation().seen),
    ensures
        r1_last_pos < r2_first_pos,
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        reveal(head_bounds_valid);
        let tracked state = LiveState::unpack(parts);
        let ghost v1 = end_read_1.1@.0.observation().seen;
        let ghost v2 = start_bound_2.1@.0;
        let ghost t1 = end_read_1.1@.0.observation().stamp;
        let ghost t2 = start_bound_2.1@.1;
        observations::authenticate_word(
            &state.tail_reads, &state.tail_reads_inst, end_read_1,
            state.tail, state.tails@.positions(), v1,
        );
        observations::authenticate_start_bound(
            &state.start_bounds, &state.start_bounds_inst, start_bound_2,
            state.tail, state.tails@.positions(),
        );
        state.tail.get_timestamp_monotonic(v2, v1);
        assert(t1 <= t2);
        state.tails@.positions_cover(state.tail);
        if t1 < t2 {
            assert(state.tails@.positions()[t1] < state.tails@.positions()[t2]);
        }
        assert(2 * r1_last_pos + 1 <= state.tails@.positions()[t1] <= state.tails@.positions()[t2] == 2 * r2_first_pos);
        assert(r1_last_pos < r2_first_pos);
        parts = state.pack();
    });
}

/// Concurrent distinctness: two linear publication position tokens from the same queue name distinct positions.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn distinct_pub_positions<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked tok1: PubPosTok,
    tracked tok2: &PubPosTok,
) -> (tracked tok1_out: PubPosTok)
    requires
        tok1.instance_id() == shared.constant().pub_slots.id(),
        tok2.instance_id() == shared.constant().pub_slots.id(),
    ensures
        tok1_out.instance_id() == tok1.instance_id(),
        tok1_out.element() == tok1.element(),
        tok1.element() != tok2.element(),
    opens_invariants [shared.namespace()]
{
    let tracked out;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        reveal(head_bounds_valid);
        let tracked state = LiveState::unpack(parts);
        out = state.pub_slots_inst.check_distinct(tok1.element(), tok2.element(), tok1, tok2);
        parts = state.pack();
    });
    out
}

/// A bounded queue has one chunk word and one generation. Authenticate the
/// individual publication and relate its cells to the first allocation.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn bounded_publication<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked receipt: &PubReceipt<T>,
)
    requires
        shared.constant().words.bounded(),
        observations::pub_issued(*receipt, shared.constant().pub_log),
    ensures
        receipt.1@.1 == shared.constant().first_gen,
        shared.constant().fixed_storage(),
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        let ghost key = shared.constant();
        let tracked state = LiveState::unpack(parts);
        reveal(live_inv);
        reveal(pub_valid);
        reveal(gen_entry_valid_fields);
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, receipt, state.pub_table@);
        let ghost position = receipt.1@.0;
        let ghost entry = GenEntry::from_parts(state.generations[key.first_gen]);
        assert(state.ledger@.generation_at(state.tails@.tip()) == key.first_gen);
        assert(state.generations.contains_key(key.first_gen));
        assert(gen_entry_valid(key, state, key.first_gen));
        assert(entry.fixed@.key.first == 0);
        assert(0 <= position);
        publication_generation(key, state, position);
        assert(state.pub_table@[position].0 == key.first_gen);
        assert(key.bounded_lease == Some(entry.fixed@.owner.1@));
        assert(entry.fixed@.owner.1@.chunk_value().slot_values() == key.first_slots);
        parts = state.pack();
    });
}

/// Carries the same publication to the marker check without consuming the caller's receipt.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn clone_publication<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked receipt: &PubReceipt<T>,
) -> (tracked copy: PubReceipt<T>)
    requires observations::pub_issued(*receipt, shared.constant().pub_log),
    ensures
        observations::pub_issued(copy, shared.constant().pub_log),
        copy.1@ == receipt.1@,
    opens_invariants [shared.namespace()]
{
    let tracked copy;
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, receipt, state.pub_table@);
        let ghost (pos, generation, id, item, published) = receipt.1@;
        copy = observations::register_pub(
            &mut state.pub_log, &state.pub_log_inst, state.pub_table@, pos, generation, id, item, published,
        );
        assert(logs_valid(shared.constant(), state));
        parts = state.pack();
    });
    copy
}

/// Authenticates that any two publication receipts for the same logical position agree on generation, mark, and item.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn authenticate_pub_unique<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked r1: &PubReceipt<T>,
    tracked r2: &PubReceipt<T>,
)
    requires
        observations::pub_issued(*r1, shared.constant().pub_log),
        observations::pub_issued(*r2, shared.constant().pub_log),
        r1.1@.0 == r2.1@.0,
    ensures
        r1.1@.1 == r2.1@.1,
        r1.1@.2 == r2.1@.2,
        r1.1@.3 == r2.1@.3,
        r1.1@.4 == r2.1@.4,
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        reveal(head_bounds_valid);
        let tracked state = LiveState::unpack(parts);
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, r1, state.pub_table@);
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, r2, state.pub_table@);
        parts = state.pack();
    });
}

/// With a fixed floor no producer can claim more than the unborrowed credits.
proof fn idle_upper_bound<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>, tracked idle: &IdleSize,
)
    requires live_inv(key, *state), idle.live(key),
    ensures state.tails@.positions()[state.tails@.tip()] <= 2 * idle.end,
{
    reveal(live_inv);
    let tracked pair = idle.cycle.tracked_borrow();
    state.cycle_floor_auth.agree(pair.0);
    state.cycle_inst.budget_tail_upper_bound(
        pair.1.count(), &state.cycle_tail, &state.cycle_floor, pair.1,
    );
}

/// The observed reservation ends at the ordinary claim or the release that
/// reopens a frozen tail. A later prefix cannot exceed the retained budget.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn idle_tail<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>, tracked idle: &IdleSize, before: ThreadView,
)
    requires live_inv(key, *state), idle.live(key), before.contains(idle.ready),
    ensures reads_position(state.tail, before, 2 * idle.end),
{
    reveal(live_inv);
    open_live_words(key, *state);
    idle_upper_bound(key, state, idle);
    let ghost positions = state.tails@.positions();
    let ghost tip = state.tails@.tip();
    let ghost lower;
    state.tails@.positions_cover(state.tail);
    if let Some(read) = idle.last {
        let ghost seen = read.1@.0.observation().seen;
        lower = read.1@.0.observation().stamp;
        ThreadView::contains_trans(before, idle.ready, seen);
        observations::authenticate_word(
            &state.tail_reads, &state.tail_reads_inst, read, state.tail, positions, before,
        );
        if read.1@.1 != 2 * idle.end {
            observations::reopening_stamp(*read, state.tail, before);
        }
    } else {
        lower = key.first_tail_stamp;
        ThreadView::contains_trans(before, idle.ready, key.base);
        state.tail.get_timestamp_monotonic(before, key.base);
    }
    assert(positions.contains_key(lower));
    assert forall |t: nat| #[trigger] state.tail.hist().contains_timestamp(t)
        && state.tail.get_timestamp(before).unwrap() <= t implies
        represents(state.tail.hist().value(t), 2 * idle.end) by {
        assert(positions.contains_key(t));
        assert(lower <= t <= tip);
        if lower < t { assert(positions[lower] < positions[t]); }
        if t < tip { assert(positions[t] < positions[tip]); }
        assert(positions[t] == 2 * idle.end);
    };
}

/// A held consumer cursor fixes the latest head. At the end of a queue,
/// a previous head observation and the remaining budget also suffice.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn idle_head<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>, tracked idle: &IdleSize, before: ThreadView,
)
    requires live_inv(key, *state), idle.live(key), !idle.parked(), before.contains(idle.ready),
    ensures
        reads_position(HeadRight::from_parts(state.head).word(), before, 2 * idle.first),
        key.words.bounded() ==> 2 * (idle.end - idle.first) <= key.words.window(),
{
    reveal(live_inv);
    open_live_words(key, *state);
    let ghost head = HeadRight::from_parts(state.head);
    let ghost word = head.word();
    let ghost positions = head.positions();
    if let Some(tok) = idle.active {
        state.consumer_auth.agree(tok);
        if key.words.bounded() { bounded_idle_window(key, state, idle); }
        ThreadView::contains_trans(before, idle.ready, tok@.head_view);
        word.get_timestamp_monotonic(before, tok@.head_view);
        assert(positions.contains_key(head.tip()));
        latest_position(word, before, head.tip(), 2 * idle.first);
    } else {
        idle_upper_bound(key, state, idle);
        let ghost lower;
        if let Some(read) = idle.consumed {
            let ghost seen = read.1@.0.observation().seen;
            lower = read.1@.0.observation().stamp;
            ThreadView::contains_trans(before, idle.ready, seen);
            observations::authenticate_word(
                &state.head_reads, &state.head_reads_inst, read, word, positions, before,
            );
        } else {
            lower = key.first_head_stamp;
            ThreadView::contains_trans(before, idle.ready, key.base);
            word.get_timestamp_monotonic(before, key.base);
        }
        assert(positions.contains_key(lower));
        assert forall |t: nat| #[trigger] word.hist().contains_timestamp(t)
            && word.get_timestamp(before).unwrap() <= t implies
            represents(word.hist().value(t), 2 * idle.first) by {
            assert(positions.contains_key(t));
            assert(positions[lower] <= positions[t]);
            head_at_most_tail(key, *state, t);
            assert(positions[t] == 2 * idle.first);
        };
    }
}

/// Bounds any authenticated tail read from above using the caller's held budget share and known `cycle_floor`.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn tail_read_budget_upper_bound<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked floor_tok: &CycleFloorTok,
    tracked budget: &CycleBudgetTok,
    tracked tail_read: &TailRead,
)
    requires
        floor_tok.id() == shared.constant().cycle_floor_id,
        0 <= floor_tok@,
        budget.instance_id() == shared.constant().cycle.id(),
        observations::issued(*tail_read, shared.constant().tail_reads),
    ensures
        tail_read.1@.1 <= floor_tok@
            + (TICKET_PERIOD - 1 - shared.constant().words.window() - budget.count() as int),
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        reveal(head_bounds_valid);
        let tracked state = LiveState::unpack(parts);
        state.cycle_floor_auth.agree(floor_tok);
        state.cycle_inst.budget_tail_upper_bound(
            budget.count(), &state.cycle_tail, &state.cycle_floor, budget,
        );
        observations::authenticate_word(
            &state.tail_reads, &state.tail_reads_inst, tail_read,
            state.tail, state.tails@.positions(), tail_read.1@.0.observation().seen,
        );
        let ghost ts = tail_read.1@.0.observation().stamp;
        state.tails@.positions_cover(state.tail);
        assert(state.tail.hist().contains_timestamp(ts));
        assert(ts <= state.tails@.tip());
        if ts < state.tails@.tip() {
            assert(state.tails@.positions()[ts] < state.tails@.positions()[state.tails@.tip()]);
        }
        assert(tail_read.1@.1 <= state.cycle_tail.value());
        parts = state.pack();
    });
}

proof fn nonnegative_idle_head<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>,
)
    requires live_inv(key, *state),
    ensures 0 <= state.consumer_auth@.head_pos,
{
    reveal(live_inv);
    open_live_words(key, *state);
    let ghost head = HeadRight::from_parts(state.head);
    assert(head.word().hist().contains_timestamp(key.first_head_stamp));
    assert(key.first_head_stamp <= head.tip());
    if key.first_head_stamp < head.tip() {
        assert(head.positions()[key.first_head_stamp] <= head.positions()[head.tip()]);
    }
}

/// In a bounded queue the latest epoch covers at most one window
/// beyond the published consumer head.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn bounded_read_window<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>, tracked tail_read: &TailRead,
)
    requires
        live_inv(key, *state), key.words.bounded(),
        observations::issued(*tail_read, key.tail_reads),
    ensures tail_read.1@.1 <= state.consumer_auth@.head_pos + key.words.window(),
{
    reveal(live_inv);
    reveal(initial_epoch_limit);
    open_live_words(key, *state);
    let ghost head = HeadRight::from_parts(state.head);
    nonnegative_idle_head(key, state);
    observations::authenticate_word(
        &state.tail_reads, &state.tail_reads_inst, tail_read,
        state.tail, state.tails@.positions(), tail_read.1@.0.observation().seen,
    );
    let ghost ts = tail_read.1@.0.observation().stamp;
    let ghost tip = state.tails@.tip();
    state.tails@.positions_cover(state.tail);
    assert(state.tail.hist().contains_timestamp(ts));
    assert(ts <= tip);
    if ts < tip {
        assert(state.tails@.positions()[ts] < state.tails@.positions()[tip]);
    }
    coherence::unfrozen_below_epoch_tip(
        state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, tip,
    );
    let ghost e = state.epochs@.tip();
    state.epochs@.positions_cover(state.epoch);
    assert(state.epochs@.positions().contains_key(e));
    bounded_epoch_limit(key, state, e);
}

/// Each epoch is backed by the initial capacity or a real head release.
/// The release cannot exceed the current head.
#[verifier::spinoff_prover]
proof fn bounded_epoch_limit<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>, e: nat,
)
    requires live_inv(key, *state), key.words.bounded(), state.epochs@.positions().contains_key(e),
    ensures state.epochs@.positions()[e] <= state.consumer_auth@.head_pos + key.words.window(),
{
    reveal(live_inv);
    reveal(initial_epoch_limit);
    open_live_words(key, *state);
    let ghost head = HeadRight::from_parts(state.head);
    nonnegative_idle_head(key, state);
    if state.epochs@.positions()[e] > key.words.window() {
        assert(epoch_reuse_valid(key, *state));
        let h = choose |h: nat| #[trigger] head.positions().contains_key(h)
            && state.epochs@.positions()[e] <= head.positions()[h] + key.words.window()
            && state.epoch.hist().thread_view(e).contains(head.word().hist().thread_view(h));
        assert(head.word().hist().contains_timestamp(h));
        assert(h <= head.tip());
        if h < head.tip() {
            assert(head.positions()[h] <= head.positions()[head.tip()]);
        }
    }
    assert(state.epochs@.positions()[e] <= state.consumer_auth@.head_pos + key.words.window());
}

pub(in crate::queues) proof fn bounded_epoch_sample<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>, tracked sample: &EpochRead,
)
    requires
        live_inv(key, *state), key.words.bounded(),
        observations::issued(*sample, key.epoch_reads),
    ensures sample.1@.1 <= state.consumer_auth@.head_pos + key.words.window(),
{
    reveal(live_inv);
    observations::authenticate_word(
        &state.epoch_reads, &state.epoch_reads_inst, sample,
        state.epoch, state.epochs@.positions(), sample.1@.0.observation().seen,
    );
    bounded_epoch_limit(key, state, sample.1@.0.observation().stamp);
}

#[verifier::spinoff_prover]
pub(in crate::queues) proof fn bounded_idle_window<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, tracked state: &LiveState<T, S>, tracked idle: &IdleSize,
)
    requires
        live_inv(key, *state), key.words.bounded(), idle.live(key),
        state.consumer_auth@.head_pos == 2 * idle.first,
    ensures 2 * (idle.end - idle.first) <= key.words.window(),
{
    open_live_words(key, *state);
    if idle.last.is_some() {
        bounded_read_window(key, state, idle.last.tracked_unwrap());
    } else {
        nonnegative_idle_head(key, state);
    }
}

/// A held consumer head bounds all earlier reservations in the same bounded queue.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn tail_read_behind_capacity<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked held: &ConsumerHeadTok,
    tracked tail_read: &TailRead,
)
    requires
        shared.constant().words.bounded(),
        held.id() == shared.constant().consumer_id,
        0 <= held@.head_pos,
        observations::issued(*tail_read, shared.constant().tail_reads),
    ensures
        tail_read.1@.1 <= held@.head_pos + shared.constant().words.window(),
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked state = LiveState::unpack(parts);
        state.consumer_auth.agree(held);
        bounded_read_window(key, &state, tail_read);
        parts = state.pack();
    });
}

/// An issued data-slot grant records a tail update that already
/// covers its position, even when the producer has yet to publish.
#[verifier::spinoff_prover]
proof fn live_mark_before_tail<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, p: int,
)
    requires
        live_inv(key, state),
        state.generations.contains_key(g),
        GenEntry::from_parts(state.generations[g]).life matches Some(lp)
            && Life::from_parts(lp).marks.contains_key(p) && Some(p) != Life::from_parts(lp).frozen,
    ensures
        2 * (p + 1) <= state.tails@.positions()[state.tails@.tip()],
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    assert(gen_entry_valid(key, state, g));
    let life = Life::from_parts(GenEntry::from_parts(state.generations[g]).life.unwrap());
    let tails = state.tails@;
    tails.positions_cover(state.tail);
    assert(life.marks.contains_key(p) && Some(p) != life.frozen);
    let stamp = choose |t: nat| #[trigger] tails.positions().contains_key(t)
        && 2 * (p + 1) <= tails.positions()[t]
        && view_covers_tail(
            tails, state.tail, state.epochs@, state.epoch, key.words.window() as int,
            life.marks[p]@.granted, t,
        );
    assert(tails.positions().contains_key(stamp));
    assert(state.tail.hist().contains_timestamp(stamp));
    assert(stamp <= tails.tip());
    if stamp < tails.tip() {
        assert(tails.positions()[stamp] < tails.positions()[tails.tip()]);
    }
}

/// Every published ticket is covered by a successful earlier reservation.
/// A retired generation ends before the first position of the current generation.
#[verifier::spinoff_prover]
proof fn publication_before_tail<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, pos: int,
)
    requires
        live_inv(key, state),
        state.pub_table@.contains_key(pos),
    ensures
        2 * (pos + 1) <= state.tails@.positions()[state.tails@.tip()],
        ({
            let g = state.pub_table@[pos].0;
            let entry = GenEntry::from_parts(state.generations[g]);
            &&& state.generations.contains_key(g)
            &&& entry.fixed@.key.first <= pos < gen_end(entry)
            &&& (gen_frozen(entry) matches Some(fr) ==> pos < fr)
        }),
{
    reveal(live_inv);
    reveal(pub_valid);
    reveal(gen_entry_valid_fields);
    let tails = state.tails@;
    tails.positions_cover(state.tail);
    let g = state.pub_table@[pos].0;
    let eg = GenEntry::from_parts(state.generations[g]);
    let active = state.ledger@.generation_at(tails.tip());
    assert(state.generations.contains_key(g));
    assert(gen_entry_valid(key, state, g));
    let stamp = if eg.life.is_some() {
        let life = Life::from_parts(eg.life.unwrap());
        assert(life.marks.contains_key(pos) && Some(pos) != life.frozen);
        live_mark_before_tail(key, state, g, pos);
        return;
    } else {
        reveal(gen_intervals_valid);
        let current = GenEntry::from_parts(state.generations[active]);
        let f = current.fixed@;
        assert(gen_entry_valid(key, state, active));
        assert(pos < gen_frozen(eg).unwrap());
        if g == active {
            assert(current.retired.is_some());
            assert(state.tail.hist().value(tails.tip()) & RESIZING != 0);
            assert(RESIZING == 1) by (compute);
            assert(2 * (pos + 1) <= tails.positions()[tails.tip()]);
            return;
        }
        assert(g < active);
        assert(pos < f.key.first);
        assert(active != key.first_gen);
        assert(INCREMENT == 2) by (compute);
        f.born_tail_stamp
    };
    assert(tails.positions().contains_key(stamp));
    assert(state.tail.hist().contains_timestamp(stamp));
    assert(stamp <= tails.tip());
    if stamp < tails.tip() {
        assert(tails.positions()[stamp] < tails.positions()[tails.tip()]);
    }
}

/// A published front read cannot exceed the positions already paid for by producer credits.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn publication_budget_bound<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>, tracked credit: OpenInvariantCredit,
    tracked floor_tok: &CycleFloorTok, tracked budget: &CycleBudgetTok,
    tracked publication: &PubReceipt<T>,
)
    requires
        floor_tok.id() == shared.constant().cycle_floor_id,
        0 <= floor_tok@,
        budget.instance_id() == shared.constant().cycle.id(),
        observations::pub_issued(*publication, shared.constant().pub_log),
    ensures
        2 * (publication.1@.0 + 1) <= floor_tok@
            + (TICKET_PERIOD - 1 - shared.constant().words.window() - budget.count() as int),
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked state = LiveState::unpack(parts);
        state.cycle_floor_auth.agree(floor_tok);
        state.cycle_inst.budget_tail_upper_bound(
            budget.count(), &state.cycle_tail, &state.cycle_floor, budget,
        );
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, publication, state.pub_table@);
        publication_before_tail(shared.constant(), state, publication.1@.0);
        parts = state.pack();
    });
}

/// A renewed epoch cannot run ahead of the latest head by more than a window.
/// A resize instead grants the window beginning at the new chunk's first position.
#[verifier::spinoff_prover]
proof fn active_credit_limit<T, S: SlotStorage<T>>(key: LiveKey<T, S>, state: LiveState<T, S>)
    requires
        live_inv(key, state),
        !key.words.bounded(),
        key.words.window() == 2 * (key.slots as int - 1),
    ensures
        state.epochs@.positions()[state.epochs@.tip()] <= state.phase_auth@.epoch_reuse_floor + key.words.window()
        || state.epochs@.positions()[state.epochs@.tip()] <= state.consumer_auth@.head_pos + key.words.window(),
{
    reveal(live_inv);
    reveal(initial_epoch_limit);
    let head = HeadRight::from_parts(state.head);
    let e = state.epochs@.tip();
    state.epochs@.positions_cover(state.epoch);
    assert(state.epochs@.positions().contains_key(e));
    if state.epochs@.positions()[e] > state.phase_auth@.epoch_reuse_floor + key.words.window() {
        assert(epoch_reuse_valid(key, state));
        let h = choose |h: nat| #[trigger] head.positions().contains_key(h)
            && state.epochs@.positions()[e] <= head.positions()[h] + key.words.window()
            && state.epoch.hist().thread_view(e).contains(head.word().hist().thread_view(h));
        assert(head.word().hist().contains_timestamp(h));
        assert(h <= head.tip());
        if h < head.tip() {
            assert(head.positions()[h] <= head.positions()[head.tip()]);
        }
        assert(state.epochs@.positions()[e] <= state.consumer_auth@.head_pos + key.words.window());
    }
}

/// An earlier generation ends before the first item in any later generation.
#[verifier::spinoff_prover]
proof fn publication_generation<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, position: int,
)
    requires
        live_inv(key, state),
        state.pub_table@.contains_key(position),
    ensures
        ({
            let active = state.ledger@.generation_at(state.tails@.tip());
            let first = GenEntry::from_parts(state.generations[active]).fixed@.key.first;
            let generation = state.pub_table@[position].0;
            &&& generation <= active
            &&& (generation == active <==> first <= position)
        }),
{
    reveal(live_inv);
    reveal(pub_valid);
    reveal(gen_entry_valid_fields);
    reveal(gen_intervals_valid);
    let active = state.ledger@.generation_at(state.tails@.tip());
    let generation = state.pub_table@[position].0;
    let entry = GenEntry::from_parts(state.generations[generation]);
    assert(state.generations.contains_key(active));
    assert(state.generations.contains_key(generation));
    assert(gen_entry_valid(key, state, generation));
    assert(entry.fixed@.key.first <= position);
    if generation < active {
        assert(gen_frozen(entry) matches Some(end) &&
            end <= GenEntry::from_parts(state.generations[active]).fixed@.key.first);
        assert(position < gen_frozen(entry).unwrap());
    }
}

/// While the single consumer holds a published front, a reservation
/// beyond its chunk window must belong to a later generation. Its owner
/// can delay publishing across the link without giving up the slot.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn pending_after_front<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>, tracked credit: OpenInvariantCredit,
    tracked held: &ConsumerHeadTok,
    tracked front: &PubReceipt<T>, tracked granted: &LiveGrant<T, S>,
)
    requires
        !shared.constant().words.bounded(),
        shared.constant().words.window() == 2 * (shared.constant().slots as int - 1),
        held.id() == shared.constant().consumer_id,
        observations::pub_issued(*front, shared.constant().pub_log),
        observations::gen_issued(granted.2, shared.constant().gen_log),
        granted.0.right().ticket.instance_id() == granted.2.1@.1.key.registry,
        held@.gen_consumed == front.1@.0,
        2 * front.1@.0 + shared.constant().words.window() < 2 * (granted.0.right().position + 1),
    ensures front.1@.1 < granted.2.1@.0,
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked state = LiveState::unpack(parts);
        state.consumer_auth.agree(held);
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, front, state.pub_table@);
        pending_excludes_publication(shared.constant(), &state, granted);
        publication_before_tail(shared.constant(), state, front.1@.0);
        later_chunk(
            shared.constant(), state, front.1@.1, front.1@.0,
            granted.2.1@.0, granted.0.right().position,
        );
        parts = state.pack();
    });
}

/// A held item and a later publication beyond its window cannot belong to
/// the same generation, even when other producers continue reserving.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn publications_span_chunks<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>, tracked credit: OpenInvariantCredit,
    tracked held: &ConsumerHeadTok,
    tracked front: &PubReceipt<T>, tracked last: &PubReceipt<T>,
)
    requires
        !shared.constant().words.bounded(),
        shared.constant().words.window() == 2 * (shared.constant().slots as int - 1),
        held.id() == shared.constant().consumer_id,
        observations::pub_issued(*front, shared.constant().pub_log),
        observations::pub_issued(*last, shared.constant().pub_log),
        held@.gen_consumed == front.1@.0,
        2 * front.1@.0 + shared.constant().words.window() < 2 * (last.1@.0 + 1),
        0 <= last.1@.0,
    ensures front.1@.1 < last.1@.1,
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        let tracked state = LiveState::unpack(parts);
        state.consumer_auth.agree(held);
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, front, state.pub_table@);
        observations::authenticate_pub(&state.pub_log, &state.pub_log_inst, last, state.pub_table@);
        publication_before_tail(shared.constant(), state, front.1@.0);
        publication_before_tail(shared.constant(), state, last.1@.0);
        later_chunk(shared.constant(), state, front.1@.1, front.1@.0, last.1@.1, last.1@.0);
        parts = state.pack();
    });
}

/// The outstanding budget also bounds every observation of the consumer head.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn head_read_budget_upper_bound<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked floor_tok: &CycleFloorTok,
    tracked budget: &CycleBudgetTok,
    tracked head_read: &HeadRead,
)
    requires
        floor_tok.id() == shared.constant().cycle_floor_id,
        0 <= floor_tok@,
        budget.instance_id() == shared.constant().cycle.id(),
        observations::issued(*head_read, shared.constant().head_reads),
    ensures
        head_read.1@.1 <= floor_tok@
            + (TICKET_PERIOD - 1 - shared.constant().words.window() - budget.count() as int),
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        reveal(head_bounds_valid);
        let tracked state = LiveState::unpack(parts);
        state.cycle_floor_auth.agree(floor_tok);
        state.cycle_inst.budget_tail_upper_bound(
            budget.count(), &state.cycle_tail, &state.cycle_floor, budget,
        );
        let ghost head = HeadRight::from_parts(state.head);
        observations::authenticate_word(
            &state.head_reads, &state.head_reads_inst, head_read,
            head.word(), head.positions(), head_read.1@.0.observation().seen,
        );
        head_at_most_tail(shared.constant(), state, head_read.1@.0.observation().stamp);
        assert(head_read.1@.1 <= state.cycle_tail.value());
        parts = state.pack();
    });
}

/// Orders an earlier head read before a later consumer head start bound when the later call's
/// starting view contains the earlier observation's view.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn head_bound_order<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked earlier: &HeadRead,
    tracked later_bound: &StartBound,
)
    requires
        observations::issued(*earlier, shared.constant().head_reads),
        observations::start_bound_issued(*later_bound, shared.constant().head_bounds),
        later_bound.1@.0.contains(earlier.1@.0.observation().seen),
    ensures
        earlier.1@.1 <= later_bound.1@.2,
    opens_invariants [shared.namespace()]
{
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        reveal(live_inv);
        reveal(head_bounds_valid);
        let tracked state = LiveState::unpack(parts);
        let ghost head = HeadRight::from_parts(state.head);
        let ghost v1 = earlier.1@.0.observation().seen;
        let ghost v2 = later_bound.1@.0;
        let ghost s1 = earlier.1@.0.observation().stamp;
        let ghost s2 = later_bound.1@.1;
        observations::authenticate_word(
            &state.head_reads, &state.head_reads_inst, earlier,
            head.word(), head.positions(), v1,
        );
        observations::authenticate_start_bound(
            &state.head_bounds, &state.head_bounds_inst, later_bound,
            head.word(), head.positions(),
        );
        head.word().get_timestamp_monotonic(v2, v1);
        assert(s1 <= s2);
        assert(head.positions()[s1] <= head.positions()[s2]);
        parts = state.pack();
    });
}

/// Orders any observer's floor at or before a later consumer head start bound whose starting view
/// contains a view at which the observer was ready.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn head_bound_after_observer<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked obs: &CycleObserver,
    tracked later_bound: &StartBound,
    obs_view: ThreadView,
)
    requires
        shared.constant().observer_ready(*obs, obs_view),
        observations::start_bound_issued(*later_bound, shared.constant().head_bounds),
        later_bound.1@.0.contains(obs_view),
    ensures
        obs_floor(obs.token) <= later_bound.1@.2,
    opens_invariants [shared.namespace()]
{
    let ghost key = shared.constant();
    open_atomic_invariant_in_proof!(credit => shared.objective().inner() => parts => {
        let tracked state = LiveState::unpack(parts);
        authenticate_observer(key, &state, obs, obs_view);
        reveal(live_inv);
        reveal(head_bounds_valid);
        let ghost head = HeadRight::from_parts(state.head);
        let ghost hs = choose |hs: nat| #[trigger] head.positions().contains_key(hs)
            && obs_floor(obs.token) <= head.positions()[hs]
            && (head.word().get_timestamp(obs_view) matches Some(f) && hs <= f);
        observations::authenticate_start_bound(
            &state.head_bounds, &state.head_bounds_inst, later_bound,
            head.word(), head.positions(),
        );
        head.word().get_timestamp_monotonic(later_bound.1@.0, obs_view);
        assert(hs <= later_bound.1@.1);
        assert(obs_floor(obs.token) <= head.positions()[hs] <= head.positions()[later_bound.1@.1]);
        parts = state.pack();
    });
}

} // verus!
