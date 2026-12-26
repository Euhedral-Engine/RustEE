// verus: proven
//! Live multi-epoch, multi-generation shared invariant for multi-producer queues.
//!
//! One `ObjectiveInvariant` (`LiveShared<T, S>`) governs both bounded stationary and unbounded
//! growing multi-producer queues across arbitrary epoch renewals, signed counter wraps, and chunk
//! resizes. Prior generations stay registered in `generations` so paused winners can publish into
//! their original chunk after peer resizes, while a renewable sliding-floor cycle budget enforces
//! counter-period recurrence bounds per observation without any lifetime operation cap.

use super::coherence::{
    self, claim_keeps, coherent, coherent_epoch_bounds, epoch_append_keeps, frozen_append_keeps,
    read_in_range, seen_by, tail_write_credit, tip_sees_install, unfrozen_append_keeps,
};
use super::custody::{ChunkGenerations, SlotGrant};
use super::cycle_budget::{
    CycleActive, CycleBudgetTok, CycleFloor, CycleInstance, CycleObserverTok, CycleTail,
    start_cycle_budget,
};
use super::head_cover::{
    self, covering_in_view, head_append_keeps, head_covered, head_covered_after_tail_write,
    head_covered_at, renewal_distance, renewal_fits_from_head,
};
use super::observations::{self, ChunkRead, ChunkReadLog, GenLog, GenReceipt, ReadLog, TailRead};
use super::{MpQueueWords, ResizeClaim, ResizeSample, TailReservation};
use crate::queues::chunk::front_selection::{FrontWord, Marker};
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::successor::verus::LinkPublication;
use crate::queues::chunk::successor::verus::exchange::{self, Exchange, Progress};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::assembly::chunk_link::SlotRight as LinkSlotRight;
use crate::queues::queue_utils::{INCREMENT, MAX_SIZE, RESIZING};
use crate::queues::sp_access::verus::{
    EntryRight, HeadParts, HeadRight, MpEpochHistory, MpTailHistory, TicketEvidence,
};
use crate::queues::verus::chunk_window::{RingInvariant, SideRight};
use crate::queues::verus::growing_physical::life::{
    Life, LifeKey, LinkRight, PosState, Reader, Vacated, seen_at,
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
use vstd::multiset::Multiset;
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::CountToken;
use vstd::tokens::ElementToken;
use vstd::tokens::ValueToken;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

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

/// Observer floor token paired with the authenticated head observation (or base 0) that witnesses it.
pub(in crate::queues) tracked struct CycleObserver {
    pub tracked token: CycleObserverTok,
    pub tracked anchor: Option<HeadRead>,
}

/// Authenticated sample of `(tail, epoch, chunk)` for one attempt of `mp_reserve`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct LiveSample<T, S: SlotStorage<T>> {
    pub tracked tail: TailRead,
    pub tracked epoch: EpochRead,
    pub tracked chunk: ChunkRead<T, S>,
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
    pub installed_epoch: Option<(nat, ThreadView)>,
    pub staged_gen: Option<nat>,
    pub staged_lease: Option<ChunkLease<T, S>>,
    pub staged_view: Option<ThreadView>,
    pub epoch_reuse_floor: int,
}

pub(in crate::queues) type ResizePhaseTok<T, S> = GhostVar<ResizePhase<T, S>>;

/// Sole-consumer head and active-generation retirement snapshot synchronized with `LiveState`.
pub(in crate::queues) ghost struct ConsumerHeadState {
    pub head_tip: nat,
    pub head_pos: int,
    pub head_view: ThreadView,
    pub gen_stamp: nat,
    pub gen_consumed: int,
    pub gen_vacated: Map<usize, Vacated>,
}

pub(in crate::queues) type ConsumerHeadTok = GhostVar<ConsumerHeadState>;

/// Consumer-side handoff tokens for a frozen generation, deposited when the resizer finishes.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct FrozenLinkHandoff<T, S: SlotStorage<T>> {
    pub tracked exchange: Exchange<Chunk<T, S>, Marker<S>>,
    pub tracked writer: Progress<Chunk<T, S>, Marker<S>>,
    pub tracked reader: Progress<Chunk<T, S>, Marker<S>>,
    pub tracked link_right: LinkRight,
    pub tracked link_share: Released<Frac<LiveLease<T, S>>>,
    pub tracked cell: ViewAt<<S as crate::queues::chunk::sealed::Sealed>::LinkCell>,
    pub tracked publication: Ghost<LinkPublication<Chunk<T, S>, Marker<S>>>,
}

/// Tracked state of one generation retained inside `LiveState.generations`.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct GenEntry<T, S: SlotStorage<T>> {
    pub tracked fixed: Ghost<GenFixed<T, S>>,
    pub tracked instance: TicketInstance,
    pub tracked life: LiveLifeParts<T, S>,
    pub tracked link_point: Ghost<Option<AtomicPointsTo<Marker<S>>>>,
    pub tracked successor: Option<AtomicPointsTo<*mut Chunk<T, S>>>,
    pub tracked consumer_start: Option<ViewAt<ConsumerGenStart<T, S>>>,
    pub tracked link_handoff: Option<ViewAt<FrozenLinkHandoff<T, S>>>,
}

/// Objective nested-pair representation of `GenEntry` for `ObjectiveInvariant`.
pub(in crate::queues) type GenEntryParts<T, S> = (
    (Ghost<GenFixed<T, S>>, TicketInstance),
    (
        (LiveLifeParts<T, S>, Ghost<Option<AtomicPointsTo<Marker<S>>>>),
        (
            Option<AtomicPointsTo<*mut Chunk<T, S>>>,
            (Option<ViewAt<ConsumerGenStart<T, S>>>, Option<ViewAt<FrozenLinkHandoff<T, S>>>),
        ),
    ),
);

impl<T, S: SlotStorage<T>> GenEntry<T, S> {
    pub(in crate::queues) closed spec fn from_parts(parts: GenEntryParts<T, S>) -> Self {
        let ((fixed, instance), ((life, link_point), (successor, (consumer_start, link_handoff)))) = parts;
        Self { fixed, instance, life, link_point, successor, consumer_start, link_handoff }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: GenEntryParts<T, S>)
        ensures Self::from_parts(parts) == self,
    {
        ((self.fixed, self.instance),
            ((self.life, self.link_point), (self.successor, (self.consumer_start, self.link_handoff))))
    }

    pub(in crate::queues) proof fn unpack(tracked parts: GenEntryParts<T, S>) -> (tracked entry: Self)
        ensures entry == Self::from_parts(parts),
    {
        let tracked ((fixed, instance), ((life, link_point), (successor, (consumer_start, link_handoff)))) = parts;
        Self { fixed, instance, life, link_point, successor, consumer_start, link_handoff }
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
    pub cycle: CycleInstance,
    pub ring: Option<RingInvariant<Chunk<T, S>>>,
    pub take_id: Option<Loc>,
    pub phase_id: Loc,
    pub consumer_id: Loc,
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
    pub tracked cycle_inst: CycleInstance,
    pub tracked cycle_tail: CycleTail,
    pub tracked cycle_floor: CycleFloor,
    pub tracked cycle_active: CycleActive,
    pub tracked take: Option<SideRight>,
    pub tracked phase_auth: GhostVarAuth<ResizePhase<T, S>>,
    pub tracked phase_var: Option<ResizePhaseTok<T, S>>,
    pub tracked consumer_auth: GhostVarAuth<ConsumerHeadState>,
    pub tracked auth: LiveAuthority<T, S>,
}

/// Objective nested-pair representation of `LiveState` for `ObjectiveInvariant`.
pub(in crate::queues) type LiveStateParts<T, S> = (
    (
        ((AtomicPointsTo<i64>, Ghost<MpTailHistory>), (AtomicPointsTo<i64>, Ghost<MpEpochHistory>)),
        (
            (HeadParts, Option<AtomicPointsTo<*mut Chunk<T, S>>>),
            (Ghost<ChunkGenerations<T, S>>, Map<nat, GenEntryParts<T, S>>),
        ),
    ),
    (
        (
            ((TicketInstance, ReadLog), (TicketInstance, ReadLog)),
            (
                (TicketInstance, ReadLog),
                ((TicketInstance, ChunkReadLog<T, S>), (TicketInstance, GenLog<GenFixed<T, S>>)),
            ),
        ),
        (
            ((CycleInstance, CycleTail), (CycleFloor, CycleActive)),
            (
                (Option<SideRight>, ((GhostVarAuth<ResizePhase<T, S>>, Option<ResizePhaseTok<T, S>>), GhostVarAuth<ConsumerHeadState>)),
                LiveAuthority<T, S>,
            ),
        ),
    ),
);

impl<T, S: SlotStorage<T>> LiveState<T, S> {
    pub(in crate::queues) closed spec fn from_parts(parts: LiveStateParts<T, S>) -> Self {
        let (
            (((tail, tails), (epoch, epochs)), ((head, chunk_word), (ledger, generations))),
            (
                (((tail_reads_inst, tail_reads), (epoch_reads_inst, epoch_reads)),
                    ((head_reads_inst, head_reads),
                        ((chunk_reads_inst, chunk_reads), (gen_log_inst, gen_log)))),
                (((cycle_inst, cycle_tail), (cycle_floor, cycle_active)),
                    ((take, ((phase_auth, phase_var), consumer_auth)), auth)),
            ),
        ) = parts;
        Self {
            tail, tails, epoch, epochs, head, chunk_word, ledger, generations,
            tail_reads_inst, tail_reads, epoch_reads_inst, epoch_reads, head_reads_inst, head_reads,
            chunk_reads_inst, chunk_reads, gen_log_inst, gen_log,
            cycle_inst, cycle_tail, cycle_floor, cycle_active,
            take, phase_auth, phase_var, consumer_auth, auth,
        }
    }

    pub(in crate::queues) proof fn pack(tracked self) -> (tracked parts: LiveStateParts<T, S>)
        ensures Self::from_parts(parts) == self,
    {
        (
            (((self.tail, self.tails), (self.epoch, self.epochs)),
                ((self.head, self.chunk_word), (self.ledger, self.generations))),
            (
                (((self.tail_reads_inst, self.tail_reads), (self.epoch_reads_inst, self.epoch_reads)),
                    ((self.head_reads_inst, self.head_reads),
                        ((self.chunk_reads_inst, self.chunk_reads), (self.gen_log_inst, self.gen_log)))),
                (((self.cycle_inst, self.cycle_tail), (self.cycle_floor, self.cycle_active)),
                    ((self.take, ((self.phase_auth, self.phase_var), self.consumer_auth)), self.auth)),
            ),
        )
    }

    pub(in crate::queues) proof fn unpack(tracked parts: LiveStateParts<T, S>) -> (tracked state: Self)
        ensures state == Self::from_parts(parts),
    {
        let tracked (
            (((tail, tails), (epoch, epochs)), ((head, chunk_word), (ledger, generations))),
            (
                (((tail_reads_inst, tail_reads), (epoch_reads_inst, epoch_reads)),
                    ((head_reads_inst, head_reads),
                        ((chunk_reads_inst, chunk_reads), (gen_log_inst, gen_log)))),
                (((cycle_inst, cycle_tail), (cycle_floor, cycle_active)),
                    ((take, ((phase_auth, phase_var), consumer_auth)), auth)),
            ),
        ) = parts;
        Self {
            tail, tails, epoch, epochs, head, chunk_word, ledger, generations,
            tail_reads_inst, tail_reads, epoch_reads_inst, epoch_reads, head_reads_inst, head_reads,
            chunk_reads_inst, chunk_reads, gen_log_inst, gen_log,
            cycle_inst, cycle_tail, cycle_floor, cycle_active,
            take, phase_auth, phase_var, consumer_auth, auth,
        }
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
    pub ghost vacant_stamp: nat,
    pub tracked successor: AtomicPointsTo<*mut Chunk<T, S>>,
    pub ghost successor_empty: nat,
    pub tracked exchange: Exchange<Chunk<T, S>, Marker<S>>,
    pub tracked writer: Progress<Chunk<T, S>, Marker<S>>,
    pub tracked reader: Progress<Chunk<T, S>, Marker<S>>,
    pub tracked head_read: HeadRead,
    pub ghost old_gen: nat,
    pub ghost old_meta: GenFixed<T, S>,
}

/// State held temporarily outside `LiveState` while one slot publishes into generation `g`.
pub(in crate::queues) type LiveRest<T, S> = (
    LiveState<T, S>,
    Ghost<GenFixed<T, S>>,
    TicketInstance,
    Option<AtomicPointsTo<*mut Chunk<T, S>>>,
    Option<ViewAt<ConsumerGenStart<T, S>>>,
    Option<ViewAt<FrozenLinkHandoff<T, S>>>,
);

pub(in crate::queues) struct LiveMp;

pub(in crate::queues) type LiveShared<T, S> = ObjectiveInvariant<LiveKey<T, S>, LiveStateParts<T, S>, LiveMp>;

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

    pub(in crate::queues) open spec fn observer_ready(self, obs: CycleObserver, view: ThreadView) -> bool {
        &&& obs.token.instance_id() == self.cycle.id()
        &&& view.contains(self.base)
        &&& match obs.anchor {
            None => obs.token.element() == 0,
            Some(hr) => {
                &&& observations::issued(hr, self.head_reads)
                &&& obs.token.element() <= hr.1@.1
                &&& view.contains(hr.1@.0.observation().seen)
            }
        }
    }

    pub(in crate::queues) open spec fn tail_read_ok(self, read: TailRead, obs: CycleObserver) -> bool {
        let (ev, pos) = read.1@;
        &&& observations::issued(read, self.tail_reads)
        &&& ev.observation().word == self.words.tail()
        &&& ev.observation().seen.contains(self.base)
        &&& ev.observation().seen.contains(ev.observation().message)
        &&& obs.token.element() <= pos
        &&& represents(ev.observation().ticket, pos)
        &&& ev.observation().ticket & RESIZING == 0 ==> pos % 2 == 0
    }

    pub(in crate::queues) open spec fn epoch_read_ok(self, read: EpochRead, obs: CycleObserver) -> bool {
        let (ev, pos) = read.1@;
        &&& observations::issued(read, self.epoch_reads)
        &&& ev.observation().word == self.words.epoch()
        &&& ev.observation().seen.contains(self.base)
        &&& ev.observation().seen.contains(ev.observation().message)
        &&& obs.token.element() <= pos
        &&& represents(ev.observation().ticket, pos)
        &&& pos % 2 == 0
    }

    pub(in crate::queues) open spec fn head_read_ok(self, read: HeadRead, obs: CycleObserver) -> bool {
        let (ev, pos) = read.1@;
        &&& observations::issued(read, self.head_reads)
        &&& ev.observation().word == self.words.head()
        &&& ev.observation().seen.contains(self.base)
        &&& ev.observation().seen.contains(ev.observation().message)
        &&& obs.token.element() <= pos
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
            active_life: Life::from_parts(GenEntry::from_parts(self.generations[g]).life),
        }
    }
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
    &&& head_covered(tails, state.tail, head)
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
    &&& epochs.positions().contains_key(key.first_epoch_stamp)
    &&& epochs.positions()[key.first_epoch_stamp] == key.words.window()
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
        &&& phase.installed_epoch.is_none()
        &&& phase.staged_gen.is_none()
        &&& phase.staged_lease.is_none()
        &&& phase.staged_view.is_none()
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
        &&& !key.words.bounded()
        &&& state.phase_var.is_none()
        &&& state.take.is_none()
        &&& l % 2 == 0 && tip_pos == l + RESIZING
        &&& 1 <= tip && tails.positions().contains_key((tip - 1) as nat)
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
        &&& 2 * GenEntry::from_parts(state.generations[active_gen]).fixed@.key.first <= l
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
                &&& phase.epoch_reuse_floor == 2 * GenEntry::from_parts(state.generations[active_gen]).fixed@.key.first
                &&& epochs.sees_install(state.epoch, state.tail.hist().thread_view(tip))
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
    &&& state.generations.contains_key(c.gen_stamp)
    &&& c.gen_stamp <= g
    &&& (c.gen_stamp == g ==> {
        let life = Life::from_parts(GenEntry::from_parts(state.generations[g]).life);
        c.gen_consumed == life.consumed && c.gen_vacated == life.vacated
    })
    &&& (c.gen_stamp < g ==> c.gen_consumed <= GenEntry::from_parts(state.generations[g]).fixed@.key.first)
}

pub(in crate::queues) open spec fn gen_entry_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat,
) -> bool {
    let tails = state.tails@;
    let ledger = state.ledger@;
    let e = GenEntry::from_parts(state.generations[g]);
    let f = e.fixed@;
    let life = Life::from_parts(e.life);
    &&& g <= ledger.generation_at(tails.tip())
    &&& e.instance == f.instance && life.instance == f.instance
    &&& life.key == guarded_key(f.key, f.owner, f.share_id)
    &&& life.valid_with_link(e.link_point@)
    &&& ledger.knows(g) && ledger.identity(g) == f.owner.1@
    &&& f.owner.1@.binds(f.pointer)
    &&& f.owner.1@.chunk_value().slot_values().len() == key.slots
    &&& (key.words.bounded() ==> f.owner.0.is_none())
    &&& (!key.words.bounded() ==> f.owner.0 == Some(f.owner.1@))
    &&& S::accepts(f.key, f.owner.1@.chunk_value().slot_values())
    &&& f.key.slots() == key.slots
    &&& forall |i: int| 0 <= i < key.slots ==>
        #[trigger] f.key.cells[i] == S::physical_cell(f.owner.1@.chunk_value().slot_values()[i])
    &&& f.key.empty == S::link_vacancy()
    &&& S::is_link(f.key.link)
    &&& tails.positions().contains_key(f.born_tail_stamp)
    &&& ledger.has_tail(f.born_tail_stamp)
    &&& ledger.generation_at(f.born_tail_stamp) == g
    &&& (g == key.first_gen ==> f.born_tail_stamp == key.first_tail_stamp && key.base.contains(f.key.initial))
    &&& (g != key.first_gen ==> state.tail.hist().thread_view(f.born_tail_stamp).contains(f.key.initial))
    &&& e.successor matches Some(succ) ==> {
        &&& succ.loc() == f.owner.1@.chunk_value().successor_location()
        &&& succ.hist().is_max_timestamp(f.successor_empty)
        &&& succ.hist().get_value(f.successor_empty) == Some(ptr::null_mut::<Chunk<T, S>>())
        &&& (g == key.first_gen ==> (succ.get_timestamp(key.base) matches Some(s) && f.successor_empty <= s))
        &&& (g != key.first_gen ==>
            (succ.get_timestamp(state.tail.hist().thread_view(f.born_tail_stamp)) matches Some(s) && f.successor_empty <= s))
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
    let life = Life::from_parts(e.life);
    let head = HeadRight::from_parts(state.head);
    &&& state.generations.contains_key(g)
    &&& if !frozen {
        &&& e.link_point@.is_none()
        &&& life.frozen.is_none()
        &&& 2 * life.end == tails.positions()[tip]
        &&& (!key.words.bounded() ==> e.successor.is_some())
        &&& head.positions()[head.tip()] <= 2 * life.consumed
        &&& head_carries_vacated(life, head)
    } else {
        let l = state.phase_auth@.frozen_at.unwrap();
        &&& e.link_point@.is_some()
        &&& life.frozen == Some(l / 2)
        &&& life.end == l / 2 + 1
        &&& e.successor.is_none()
    }
}

pub(in crate::queues) open spec fn tail_views_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    let tails = state.tails@;
    let ledger = state.ledger@;
    forall |s: nat| #[trigger] tails.positions().contains_key(s)
        && state.tail.hist().value(s) & RESIZING == 0 ==> {
        let g = ledger.generation_at(s);
        let eg = GenEntry::from_parts(state.generations[g]);
        &&& ledger.has_tail(s)
        &&& state.generations.contains_key(g)
        &&& (g == key.first_gen || state.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
        &&& (g == key.first_gen || eg.successor.is_none()
            || (eg.successor.unwrap().get_timestamp(state.tail.hist().thread_view(s)) matches Some(f)
                && eg.fixed@.successor_empty <= f))
    }
}

pub(in crate::queues) open spec fn epoch_reuse_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    let epochs = state.epochs@;
    let head = HeadRight::from_parts(state.head);
    forall |e: nat| #[trigger] epochs.positions().contains_key(e) ==> {
        epochs.positions()[e] <= state.phase_auth@.epoch_reuse_floor + 2 * (key.slots as int - 1)
        || exists |h: nat| #[trigger] head.positions().contains_key(h)
            && epochs.positions()[e] <= head.positions()[h] + key.words.window()
            && state.epoch.hist().thread_view(e).contains(head.word().hist().thread_view(h))
    }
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
    &&& observations::gen_recorded(state.gen_log, key.gen_log, gen_fixed_map(state.generations))
}

pub(in crate::queues) open spec fn cycle_valid<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>,
) -> bool {
    &&& state.cycle_inst == key.cycle
    &&& state.cycle_tail.instance_id() == key.cycle.id()
    &&& state.cycle_tail.value() == state.tails@.positions()[state.tails@.tip()]
    &&& state.cycle_floor.instance_id() == key.cycle.id()
    &&& state.cycle_active.instance_id() == key.cycle.id()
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
    &&& active_gen_valid(key, state)
    &&& tail_views_valid(key, state)
    &&& epoch_reuse_valid(key, state)
    &&& logs_valid(key, state)
    &&& cycle_valid(key, state)
    &&& observer_valid(key, state)
}

impl<T, S: SlotStorage<T>> InvariantPredicate<LiveKey<T, S>, LiveStateParts<T, S>> for LiveMp {
    closed spec fn inv(key: LiveKey<T, S>, parts: LiveStateParts<T, S>) -> bool {
        live_inv(key, LiveState::from_parts(parts))
    }
}

pub(in crate::queues) broadcast proof fn live_mp_inv_iff<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>, parts: LiveStateParts<T, S>,
)
    ensures #[trigger] LiveMp::inv(key, parts) == live_inv(key, LiveState::from_parts(parts)),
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
        head_covered(state.tails@, state.tail, HeadRight::from_parts(state.head)),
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
        state.phase_auth.id() == key.phase_id,
        state.consumer_auth.id() == key.consumer_id,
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
        state.tail.get_timestamp(key.base) matches Some(f) && key.first_tail_stamp <= f,
        state.epoch.get_timestamp(key.base) matches Some(f) && key.first_epoch_stamp <= f,
        HeadRight::from_parts(state.head).word().get_timestamp(key.base) matches Some(f) && key.first_head_stamp <= f,
        state.chunk_pt(key).get_timestamp(key.base) matches Some(f) && key.first_gen <= f,
        forall |s: nat| #[trigger] state.tails@.positions().contains_key(s) ==>
            (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f),
{
    reveal(live_inv);
    state.tails@.positions_cover(state.tail);
    state.epochs@.positions_cover(state.epoch);
}

/// Registers a tail read in `state.tail_reads` while preserving the opaque `live_inv`.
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

/// Registers a head read in `state.head_reads` while preserving the opaque `live_inv`.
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
) -> (tracked out: (LiveShared<T, S>, CycleBudgetTok, CycleObserver, ConsumerHeadTok, LiveWitness<T, S>))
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
        first_slots.len() == slots,
        base_seen@.contains(ledger.base()),
        base_seen@.contains(key0.initial),
        sees_latest(tail, base_seen@, tails.tip()),
        sees_latest(epoch, base_seen@, epochs.tip()),
        sees_latest(head.word(), base_seen@, head.tip()),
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
    ensures
        out.0.namespace() == ns,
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
        out.0.constant().exchange_ns == exchange_ns,
        out.0.constant().observer == witness_id(out.4),
        out.0.constant().cursor_only == cursor_only,
        out.1.instance_id() == out.0.constant().cycle.id(),
        out.1.count() == (TICKET_PERIOD - 1 - words.window()) as nat,
        out.0.constant().observer_ready(out.2, base_seen@),
        out.2.token.element() == 0,
        out.2.anchor.is_none(),
        out.3.id() == out.0.constant().consumer_id,
        out.3@ == (ConsumerHeadState {
            head_tip: head.tip(), head_pos: 0, head_view: base_seen@,
            gen_stamp: first_gen, gen_consumed: 0, gen_vacated: life0.vacated,
        }),
        out.4.is_some() == serial,
        serial ==> out.4.unwrap()@ == (LiveSnapshot {
            tail, tails, epoch, epochs, head, chunk, ledger,
            active_gen: first_gen, active_life: life0,
        }),
{
    let tracked (tail_reads_inst, tail_reads_next) = empty_tickets(0);
    let tracked (epoch_reads_inst, epoch_reads_next) = empty_tickets(0);
    let tracked (head_reads_inst, head_reads_next) = empty_tickets(0);
    let tracked (chunk_reads_inst, chunk_reads_next) = empty_tickets(0);
    let tracked (gen_log_inst, gen_log_next) = empty_tickets(0);
    let tracked (cycle_inst, cycle_tail, cycle_floor, cycle_active, budget) =
        start_cycle_budget(words.window() as int, 0);
    let ghost init_phase = ResizePhase::<T, S> {
        frozen_at: None, freeze_stamp: None, freeze_ticket: None, freeze_view: None,
        freeze_epoch_stamp: None, installed_epoch: None, staged_gen: None, staged_lease: None,
        staged_view: None, epoch_reuse_floor: 0,
    };
    let tracked (phase_auth, phase_var) = GhostVarAuth::new(init_phase);
    let tracked (consumer_auth, consumer_tok) = GhostVarAuth::new(ConsumerHeadState {
        head_tip: head.tip(), head_pos: 0, head_view: base_seen@,
        gen_stamp: first_gen, gen_consumed: 0, gen_vacated: life0.vacated,
    });
    let ghost fixed0 = GenFixed {
        key: key0, owner: owner0, share_id: share_id0, instance: life0.instance,
        pointer: first_pointer, born_tail_stamp: tails.tip(), born_epoch_stamp: epochs.tip(),
        successor_empty,
    };
    let tracked life_inst = life0.instance.clone();
    let tracked life_parts = life0.pack();
    let tracked mut generations = Map::<nat, GenEntryParts<T, S>>::tracked_empty();
    let tracked entry0 = GenEntry {
        fixed: Ghost(fixed0), instance: life_inst, life: life_parts,
        link_point: Ghost(None), successor: Some(successor),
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
        gen_log: gen_log_inst, cycle: cycle_inst, ring: Some(ring),
        take_id: Some(ring.constant().head_owner), phase_id: phase_auth.id(),
        consumer_id: consumer_auth.id(), exchange_ns,
        observer: witness_id(witness), cursor_only,
    };
    let tracked mut state = LiveState {
        tail, tails: Ghost(tails), epoch, epochs: Ghost(epochs), head: head.pack(),
        chunk_word: Some(chunk), ledger: Ghost(ledger), generations,
        tail_reads_inst, tail_reads: (tail_reads_next, Map::tracked_empty()),
        epoch_reads_inst, epoch_reads: (epoch_reads_next, Map::tracked_empty()),
        head_reads_inst, head_reads: (head_reads_next, Map::tracked_empty()),
        chunk_reads_inst, chunk_reads: (chunk_reads_next, Map::tracked_empty()),
        gen_log_inst, gen_log: (gen_log_next, Map::tracked_empty()),
        cycle_inst, cycle_tail, cycle_floor, cycle_active,
        take: Some(take), phase_auth, phase_var: Some(phase_var), consumer_auth, auth,
    };
    assert(key.valid());
    ledger.tip_has_tail(chunk, tail);
    assert(words_valid(key, state)) by {
        assert(HeadRight::from_parts(state.head) == head);
        assert(state.chunk_pt(key) == chunk);
        assert forall |s: nat| #[trigger] tails.positions().contains_key(s) implies
            (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f) by {
            assert(s == tails.tip());
        };
    };
    assert(phase_valid(key, state));
    assert(consumer_valid(key, state));
    assert(gen_entry_valid(key, state, first_gen));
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
    assert(tail_views_valid(key, state));
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state));
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
    reveal(live_inv);
    assert(live_inv(key, state));
    let tracked obs = enter_observer_from_zero_state(key, &mut state, base_seen@);
    (LiveShared::new(key, state.pack(), ns), budget, obs, consumer_tok, witness)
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
) -> (tracked out: (LiveShared<T, S>, CycleBudgetTok, CycleObserver, ConsumerHeadTok, LiveWitness<T, S>))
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
        sees_latest(tail, base_seen@, tails.tip()),
        sees_latest(epoch, base_seen@, epochs.tip()),
        sees_latest(head.word(), base_seen@, head.tip()),
        sees_latest(bounded_chunk, base_seen@, first_gen),
        S::accepts(key0, first_slots),
        key0.first == 0, key0.slots() == slots,
        forall |i: int| 0 <= i < slots ==> #[trigger] key0.cells[i] == S::physical_cell(first_slots[i]),
        key0.empty == S::link_vacancy(), S::is_link(key0.link),
        life0.valid(), life0.key == guarded_key(key0, owner0, share_id0),
        life0.consumed == 0, life0.end == 0, life0.frozen.is_none(),
    ensures
        out.0.namespace() == ns,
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
        out.0.constant().observer == witness_id(out.4),
        out.0.constant().cursor_only == cursor_only,
        out.1.instance_id() == out.0.constant().cycle.id(),
        out.1.count() == (TICKET_PERIOD - 1 - words.window()) as nat,
        out.0.constant().observer_ready(out.2, base_seen@),
        out.2.token.element() == 0,
        out.2.anchor.is_none(),
        out.3.id() == out.0.constant().consumer_id,
        out.3@ == (ConsumerHeadState {
            head_tip: head.tip(), head_pos: 0, head_view: base_seen@,
            gen_stamp: first_gen, gen_consumed: 0, gen_vacated: life0.vacated,
        }),
        out.4.is_some() == serial,
        serial ==> out.4.unwrap()@ == (LiveSnapshot {
            tail, tails, epoch, epochs, head, chunk: bounded_chunk, ledger,
            active_gen: first_gen, active_life: life0,
        }),
{
    let tracked (tail_reads_inst, tail_reads_next) = empty_tickets(0);
    let tracked (epoch_reads_inst, epoch_reads_next) = empty_tickets(0);
    let tracked (head_reads_inst, head_reads_next) = empty_tickets(0);
    let tracked (chunk_reads_inst, chunk_reads_next) = empty_tickets(0);
    let tracked (gen_log_inst, gen_log_next) = empty_tickets(0);
    let tracked (cycle_inst, cycle_tail, cycle_floor, cycle_active, budget) =
        start_cycle_budget(words.window() as int, 0);
    let ghost init_phase = ResizePhase::<T, S> {
        frozen_at: None, freeze_stamp: None, freeze_ticket: None, freeze_view: None,
        freeze_epoch_stamp: None, installed_epoch: None, staged_gen: None, staged_lease: None,
        staged_view: None, epoch_reuse_floor: 0,
    };
    let tracked (phase_auth, phase_var) = GhostVarAuth::new(init_phase);
    let tracked (consumer_auth, consumer_tok) = GhostVarAuth::new(ConsumerHeadState {
        head_tip: head.tip(), head_pos: 0, head_view: base_seen@,
        gen_stamp: first_gen, gen_consumed: 0, gen_vacated: life0.vacated,
    });
    let ghost fixed0 = GenFixed {
        key: key0, owner: owner0, share_id: share_id0, instance: life0.instance,
        pointer: first_pointer, born_tail_stamp: tails.tip(), born_epoch_stamp: epochs.tip(),
        successor_empty: 0,
    };
    let tracked life_inst = life0.instance.clone();
    let tracked life_parts = life0.pack();
    let tracked mut generations = Map::<nat, GenEntryParts<T, S>>::tracked_empty();
    let tracked entry0 = GenEntry {
        fixed: Ghost(fixed0), instance: life_inst, life: life_parts,
        link_point: Ghost(None), successor: None,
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
        gen_log: gen_log_inst, cycle: cycle_inst, ring: None,
        take_id: None, phase_id: phase_auth.id(), consumer_id: consumer_auth.id(), exchange_ns,
        observer: witness_id(witness), cursor_only,
    };
    let tracked mut state = LiveState {
        tail, tails: Ghost(tails), epoch, epochs: Ghost(epochs), head: head.pack(),
        chunk_word: None, ledger: Ghost(ledger), generations,
        tail_reads_inst, tail_reads: (tail_reads_next, Map::tracked_empty()),
        epoch_reads_inst, epoch_reads: (epoch_reads_next, Map::tracked_empty()),
        head_reads_inst, head_reads: (head_reads_next, Map::tracked_empty()),
        chunk_reads_inst, chunk_reads: (chunk_reads_next, Map::tracked_empty()),
        gen_log_inst, gen_log: (gen_log_next, Map::tracked_empty()),
        cycle_inst, cycle_tail, cycle_floor, cycle_active,
        take: None, phase_auth, phase_var: Some(phase_var), consumer_auth, auth,
    };
    assert(key.valid());
    ledger.tip_has_tail(bounded_chunk, tail);
    assert(words_valid(key, state)) by {
        assert(HeadRight::from_parts(state.head) == head);
        assert(state.chunk_pt(key) == bounded_chunk);
        assert forall |s: nat| #[trigger] tails.positions().contains_key(s) implies
            (state.tail.get_timestamp(state.tail.hist().thread_view(s)) matches Some(f) && s <= f) by {
            assert(s == tails.tip());
        };
    };
    assert(phase_valid(key, state));
    assert(consumer_valid(key, state));
    assert(gen_entry_valid(key, state, first_gen));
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
    assert(tail_views_valid(key, state));
    assert(epoch_reuse_valid(key, state));
    assert(logs_valid(key, state));
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
    reveal(live_inv);
    assert(live_inv(key, state));
    let tracked obs = enter_observer_from_zero_state(key, &mut state, base_seen@);
    (LiveShared::new(key, state.pack(), ns), budget, obs, consumer_tok, witness)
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
        state.cycle_floor.value() <= obs.token.element(),
        (state.tails@.positions()[state.tails@.tip()] + key.words.window()) - obs.token.element() < TICKET_PERIOD,
        exists |ts: nat| #[trigger] state.tails@.positions().contains_key(ts)
            && obs.token.element() <= state.tails@.positions()[ts]
            && (state.tail.get_timestamp(view) matches Some(f) && ts <= f),
        exists |es: nat| #[trigger] state.epochs@.positions().contains_key(es)
            && obs.token.element() <= state.epochs@.positions()[es]
            && (state.epoch.get_timestamp(view) matches Some(f) && es <= f),
        exists |hs: nat| #[trigger] HeadRight::from_parts(state.head).positions().contains_key(hs)
            && obs.token.element() <= HeadRight::from_parts(state.head).positions()[hs]
            && (HeadRight::from_parts(state.head).word().get_timestamp(view) matches Some(f) && hs <= f),
{
    reveal(live_inv);
    let ghost head = HeadRight::from_parts(state.head);
    let ghost obs_floor = obs.token.element();
    state.cycle_inst.observer_above_floor(obs_floor, &state.cycle_tail, &state.cycle_floor, &obs.token);
    if obs.anchor.is_none() {
        assert(obs_floor == 0);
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
        assert(obs_floor <= h_pos);
        let ghost covering = covering_in_view(state.tails@, state.tail, head, view, hr.1@.0);
        state.tails@.positions_cover(state.tail);
        assert(state.tails@.positions().contains_key(covering));
        assert(state.tail.get_timestamp(state.tail.hist().thread_view(covering)) matches Some(f) && covering <= f);
        state.tail.get_timestamp_monotonic(view, state.tail.hist().thread_view(covering));
        let ghost credit = tail_write_credit(
            state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, covering,
        );
        state.epoch.get_timestamp_monotonic(view, state.tail.hist().thread_view(covering));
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
    ensures
        state.cycle_floor.value() <= obs.token.element(),
        (state.tails@.positions()[state.tails@.tip()] + key.words.window()) - obs.token.element() < TICKET_PERIOD,
        state.tails@.positions().contains_key(stamp) && obs.token.element() <= state.tails@.positions()[stamp]
            ==> state.tails@.before_recurrence(stamp),
        state.epochs@.positions().contains_key(stamp) && obs.token.element() <= state.epochs@.positions()[stamp]
            ==> state.epochs@.before_recurrence(stamp),
        HeadRight::from_parts(state.head).positions().contains_key(stamp)
            && obs.token.element() <= HeadRight::from_parts(state.head).positions()[stamp]
            ==> state.epochs@.positions()[state.epochs@.tip()]
                - HeadRight::from_parts(state.head).positions()[stamp] < TICKET_PERIOD,
{
    reveal(live_inv);
    let ghost head = HeadRight::from_parts(state.head);
    let ghost obs_floor = obs.token.element();
    state.cycle_inst.observer_above_floor(obs_floor, &state.cycle_tail, &state.cycle_floor, &obs.token);
    state.tails@.positions_cover(state.tail);
    state.epochs@.positions_cover(state.epoch);
    assert(state.epochs@.positions().contains_key(state.epochs@.tip()));
    coherent_epoch_bounds(state.tails@, state.tail, state.epochs@, state.epoch, key.words.window() as int, state.epochs@.tip());
    if state.tails@.positions().contains_key(stamp) && obs_floor <= state.tails@.positions()[stamp] {
        assert(state.tails@.positions()[state.tails@.tip()] - state.tails@.positions()[stamp] < TICKET_PERIOD);
    }
    if state.epochs@.positions().contains_key(stamp) && obs_floor <= state.epochs@.positions()[stamp] {
        assert(state.epochs@.positions()[state.epochs@.tip()] - state.epochs@.positions()[stamp] < TICKET_PERIOD);
    }
    if head.positions().contains_key(stamp) && obs_floor <= head.positions()[stamp] {
        assert(state.epochs@.positions()[state.epochs@.tip()] - head.positions()[stamp] < TICKET_PERIOD);
    }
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
        state.tails@.positions().contains_key(tail_stamp),
        obs.token.element() <= state.tails@.positions()[tail_stamp],
        HeadRight::from_parts(state.head).positions().contains_key(head_stamp),
    ensures
        HeadRight::from_parts(state.head).positions()[head_stamp]
            - state.tails@.positions()[tail_stamp] < TICKET_PERIOD - key.words.window(),
{
    reveal(live_inv);
    let ghost head = HeadRight::from_parts(state.head);
    let ghost obs_floor = obs.token.element();
    state.cycle_inst.observer_above_floor(obs_floor, &state.cycle_tail, &state.cycle_floor, &obs.token);
    state.tails@.positions_cover(state.tail);
    head_covered_at(state.tails@, state.tail, head, head_stamp);
    let covering = choose |t: nat| #![trigger state.tails@.positions()[t]]
        state.tails@.positions().contains_key(t) && state.tail.hist().value(t) & RESIZING == 0
        && head.positions()[head_stamp] <= state.tails@.positions()[t]
        && head.word().hist().thread_view(head_stamp).contains(state.tail.hist().thread_view(t));
    assert(state.tail.hist().contains_timestamp(covering));
    assert(covering <= state.tails@.tip());
    if covering < state.tails@.tip() {
        assert(state.tails@.positions()[covering] < state.tails@.positions()[state.tails@.tip()]);
    }
    assert(head.positions()[head_stamp] <= state.tails@.positions()[state.tails@.tip()]);
}

/// Enter a new observer at position `0` directly inside an open state when `cycle_floor == 0`.
pub(in crate::queues) proof fn enter_observer_from_zero_state<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    view: ThreadView,
) -> (tracked obs: CycleObserver)
    requires
        live_inv(key, *old(state)),
        old(state).cycle_floor.value() <= 0,
        view.contains(key.base),
    ensures
        live_inv(key, *final(state)),
        key.observer_ready(obs, view),
        obs.token.element() == 0,
        obs.anchor.is_none(),
{
    reveal(live_inv);
    let tracked token = state.cycle_inst.enter_observer(0, &state.cycle_floor, &mut state.cycle_active);
    CycleObserver { token, anchor: None }
}

/// Enter a new observer anchored at `head_read` when its position is at or above the shared floor.
pub(in crate::queues) proof fn enter_observer_at_head_state<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    tracked head_read: HeadRead,
    view: ThreadView,
) -> (tracked obs: CycleObserver)
    requires
        live_inv(key, *old(state)),
        observations::issued(head_read, key.head_reads),
        old(state).cycle_floor.value() <= head_read.1@.1,
        view.contains(key.base),
        view.contains(head_read.1@.0.observation().seen),
    ensures
        live_inv(key, *final(state)),
        key.observer_ready(obs, view),
        obs.token.element() == head_read.1@.1,
        obs.anchor == Some(head_read),
{
    reveal(live_inv);
    let tracked token = state.cycle_inst.enter_observer(head_read.1@.1, &state.cycle_floor, &mut state.cycle_active);
    CycleObserver { token, anchor: Some(head_read) }
}

/// Spawn a peer observer at zero while an existing active observer certifies `cycle_floor <= 0`.
pub(in crate::queues) proof fn enter_observer_from_zero<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked existing: &CycleObserver,
    view: ThreadView,
) -> (tracked obs: CycleObserver)
    requires
        existing.token.instance_id() == shared.constant().cycle.id(),
        existing.token.element() == 0,
        view.contains(shared.constant().base),
    ensures
        shared.constant().observer_ready(obs, view),
        obs.token.element() == 0,
        obs.anchor.is_none(),
    opens_invariants [shared.namespace()]
{
    let tracked out;
    open_atomic_invariant_in_proof!(credit => shared.inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.observer_above_floor(0, &state.cycle_tail, &state.cycle_floor, &existing.token);
        out = enter_observer_from_zero_state(shared.constant(), &mut state, view);
        parts = state.pack();
    });
    out
}

/// Spawn a peer observer anchored at `head_read` while an existing observer certifies `cycle_floor <= head_read`.
pub(in crate::queues) proof fn enter_observer_from_head<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked existing: &CycleObserver,
    tracked head_read: HeadRead,
    view: ThreadView,
) -> (tracked obs: CycleObserver)
    requires
        existing.token.instance_id() == shared.constant().cycle.id(),
        existing.token.element() <= head_read.1@.1,
        observations::issued(head_read, shared.constant().head_reads),
        view.contains(shared.constant().base),
        view.contains(head_read.1@.0.observation().seen),
    ensures
        shared.constant().observer_ready(obs, view),
        obs.token.element() == head_read.1@.1,
        obs.anchor == Some(head_read),
    opens_invariants [shared.namespace()]
{
    let tracked out;
    open_atomic_invariant_in_proof!(credit => shared.inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.observer_above_floor(
            existing.token.element(), &state.cycle_tail, &state.cycle_floor, &existing.token,
        );
        out = enter_observer_at_head_state(shared.constant(), &mut state, head_read, view);
        parts = state.pack();
    });
    out
}

/// Advance an existing observer to a freshly observed head position so the shared floor can slide forward.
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
        next.token.element() == head_read.1@.1,
        next.anchor == Some(head_read),
    opens_invariants [shared.namespace()]
{
    let ghost new_floor = head_read.1@.1;
    let tracked CycleObserver { token: old_tok, anchor: _ } = obs;
    let tracked new_tok;
    open_atomic_invariant_in_proof!(credit => shared.inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.observer_above_floor(old_tok.element(), &state.cycle_tail, &state.cycle_floor, &old_tok);
        new_tok = state.cycle_inst.advance_observer(
            old_tok.element(), new_floor, &state.cycle_floor, old_tok, &mut state.cycle_active,
        );
        parts = state.pack();
    });
    CycleObserver { token: new_tok, anchor: Some(head_read) }
}

/// Retire an observer token so its floor no longer pins the sliding cycle floor.
pub(in crate::queues) proof fn leave_observer<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    tracked obs: CycleObserver,
)
    requires
        obs.token.instance_id() == shared.constant().cycle.id(),
    opens_invariants [shared.namespace()]
{
    let tracked CycleObserver { token, anchor: _ } = obs;
    open_atomic_invariant_in_proof!(credit => shared.inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.leave_observer(token.element(), token, &mut state.cycle_active);
        parts = state.pack();
    });
}

/// Slide the shared cycle floor up to `new_floor` once all active observers are at or above
/// `new_floor`, returning newly replenished tail-advance budget units (zero lifetime cap).
pub(in crate::queues) proof fn slide_cycle_floor<T, S: SlotStorage<T>>(
    tracked shared: &LiveShared<T, S>,
    tracked credit: OpenInvariantCredit,
    new_floor: int,
) -> (tracked replenished: CycleBudgetTok)
    requires
        0 <= new_floor,
    ensures
        replenished.instance_id() == shared.constant().cycle.id(),
    opens_invariants [shared.namespace()]
{
    let tracked out;
    open_atomic_invariant_in_proof!(credit => shared.inner() => parts => {
        reveal(live_inv);
        let tracked mut state = LiveState::unpack(parts);
        state.cycle_inst.floor_bounds(&state.cycle_tail, &state.cycle_floor, &state.cycle_active);
        let cur = state.cycle_floor.value();
        let tip = state.cycle_tail.value();
        if cur <= new_floor && new_floor <= tip
            && forall |f: int| #[trigger] state.cycle_active.value().count(f) > 0 ==> new_floor <= f
        {
            out = state.cycle_inst.slide_floor(new_floor, &state.cycle_tail, &mut state.cycle_floor, &state.cycle_active);
        } else {
            out = state.cycle_inst.slide_floor(cur, &state.cycle_tail, &mut state.cycle_floor, &state.cycle_active);
        }
        parts = state.pack();
    });
    out
}

/// Exact replenishment when callers know no active observers sit below `new_floor` and `new_floor <= tail_tip`.
pub(in crate::queues) proof fn slide_cycle_floor_exact<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    tracked state: &mut LiveState<T, S>,
    new_floor: int,
) -> (tracked replenished: CycleBudgetTok)
    requires
        live_inv(key, *old(state)),
        old(state).cycle_floor.value() <= new_floor <= old(state).tails@.positions()[old(state).tails@.tip()],
        forall |f: int| #[trigger] old(state).cycle_active.value().count(f) > 0 ==> new_floor <= f,
    ensures
        live_inv(key, *final(state)),
        final(state).cycle_floor.value() == new_floor,
        replenished.instance_id() == key.cycle.id(),
        replenished.count() == (new_floor - old(state).cycle_floor.value()) as nat,
{
    reveal(live_inv);
    state.cycle_inst.slide_floor(new_floor, &state.cycle_tail, &mut state.cycle_floor, &state.cycle_active)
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
            let active = Life::from_parts(eg.life);
            &&& life.valid()
            &&& life.key == active.key
            &&& life.consumed == active.consumed
            &&& life.vacated == active.vacated
            &&& life.points == active.points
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
    reveal(live_inv);
    let g = state.ledger@.generation_at(state.tails@.tip());
    let eg = GenEntry::from_parts(state.generations[g]);
    let f = eg.fixed@;
    let active = Life::from_parts(eg.life);
    let head = HeadRight::from_parts(state.head);
    let slots = key.slots as int;
    let first = f.key.first;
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
    let (state, fixed, instance, successor, consumer_start, link_handoff) = rest;
    let entry: GenEntryParts<T, S> = (
        (fixed, instance),
        ((life.spec_pack(), Ghost(link_point)), (successor, (consumer_start, link_handoff))),
    );
    &&& !state.generations.contains_key(generation)
    &&& live_inv(key, LiveState { generations: state.generations.insert(generation, entry), ..state })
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
) -> (tracked out: (LiveSlots<T, S>, Ghost<Option<AtomicPointsTo<Marker<S>>>>, LiveRest<T, S>))
    requires
        live_inv(key, state),
        observations::gen_issued(*receipt, key.gen_log),
        receipt.1@.0 == generation,
        life_key == guarded_key(receipt.1@.1.key, receipt.1@.1.owner, receipt.1@.1.share_id),
        instance == receipt.1@.1.instance,
    ensures
        out.0.valid_with_link(out.1@),
        out.0.key == life_key,
        out.0.instance == instance,
        rest_matches_gen(key, generation, out.0, out.1@, out.2),
{
    reveal(live_inv);
    let ghost orig = state;
    observations::authenticate_gen(&state.gen_log, &state.gen_log_inst, receipt, gen_fixed_map(state.generations));
    assert(state.generations.contains_key(generation));
    let tracked entry_parts = state.generations.tracked_remove(generation);
    let tracked GenEntry { fixed, instance: entry_inst, life: parts, link_point, successor, consumer_start, link_handoff } =
        GenEntry::unpack(entry_parts);
    let tracked life = Life::unpack(parts, instance);
    let ghost rebuilt_entry: GenEntryParts<T, S> = (
        (fixed, entry_inst),
        ((life.spec_pack(), link_point), (successor, (consumer_start, link_handoff))),
    );
    assert(life == Life::from_parts(parts));
    life.from_parts_spec_pack();
    let ghost re_ge = GenEntry::from_parts(rebuilt_entry);
    let ghost orig_ge = GenEntry::from_parts(entry_parts);
    assert(re_ge.fixed == orig_ge.fixed && re_ge.instance == orig_ge.instance
        && Life::from_parts(re_ge.life) == Life::from_parts(orig_ge.life)
        && re_ge.link_point == orig_ge.link_point && re_ge.successor == orig_ge.successor
        && re_ge.consumer_start == orig_ge.consumer_start && re_ge.link_handoff == orig_ge.link_handoff);
    let ghost rebuilt = LiveState {
        generations: state.generations.insert(generation, rebuilt_entry),
        ..state
    };
    assert(rebuilt.generations.dom() =~= orig.generations.dom());
    assert(gen_fixed_map(rebuilt.generations) =~= gen_fixed_map(orig.generations));
    assert(live_inv(key, rebuilt)) by {
        assert(words_valid(key, rebuilt));
        assert(phase_valid(key, rebuilt));
        assert(consumer_valid(key, rebuilt));
        assert forall |g: nat| #[trigger] rebuilt.generations.contains_key(g) implies gen_entry_valid(key, rebuilt, g) by {
            if g != generation {
                assert(orig.generations.contains_key(g));
                assert(rebuilt.generations[g] == orig.generations[g]);
                assert(gen_entry_valid(key, orig, g));
            } else {
                assert(gen_entry_valid(key, orig, generation));
            }
        };
        assert(active_gen_valid(key, rebuilt));
        assert(tail_views_valid(key, rebuilt)) by {
            assert forall |s: nat| #[trigger] rebuilt.tails@.positions().contains_key(s)
                && rebuilt.tail.hist().value(s) & RESIZING == 0 implies {
                let g = rebuilt.ledger@.generation_at(s);
                let eg = GenEntry::from_parts(rebuilt.generations[g]);
                &&& rebuilt.ledger@.has_tail(s)
                &&& rebuilt.generations.contains_key(g)
                &&& (g == key.first_gen || rebuilt.tail.hist().thread_view(s).contains(eg.fixed@.key.initial))
                &&& (g == key.first_gen || eg.successor.is_none()
                    || (eg.successor.unwrap().get_timestamp(rebuilt.tail.hist().thread_view(s)) matches Some(f)
                        && eg.fixed@.successor_empty <= f))
            } by {
                assert(orig.tails@.positions().contains_key(s));
                let g = rebuilt.ledger@.generation_at(s);
                assert(GenEntry::from_parts(rebuilt.generations[g]).fixed == GenEntry::from_parts(orig.generations[g]).fixed);
                assert(GenEntry::from_parts(rebuilt.generations[g]).successor == GenEntry::from_parts(orig.generations[g]).successor);
            };
        };
        assert(epoch_reuse_valid(key, rebuilt));
        assert(logs_valid(key, rebuilt));
        assert(cycle_valid(key, rebuilt));
        assert(observer_valid(key, rebuilt));
    };
    (life, link_point, (state, fixed, entry_inst, successor, consumer_start, link_handoff))
}

/// Closes generation `generation` after `publish_claimed_word` updated a single claimed slot.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn close_generation<T, S: SlotStorage<T>>(
    key: LiveKey<T, S>,
    generation: nat,
    tracked life: LiveSlots<T, S>,
    link_point: Option<AtomicPointsTo<Marker<S>>>,
    before: LiveSlots<T, S>,
    tracked rest: LiveRest<T, S>,
) -> (tracked out: LiveState<T, S>)
    requires
        rest_matches_gen(key, generation, before, link_point, rest),
        key.observer.is_none() || key.cursor_only,
        life.valid_with_link(link_point),
        life.key == before.key,
        life.instance == before.instance,
        life.consumed == before.consumed,
        life.end == before.end,
        life.frozen == before.frozen,
        life.floor == before.floor,
        life.vacated == before.vacated,
        life.link_view == before.link_view,
        life.reader@ == before.reader@,
    ensures
        live_inv(key, out),
{
    reveal(live_inv);
    let tracked (mut state, fixed, instance, successor, consumer_start, link_handoff) = rest;
    let ghost prior_entry: GenEntryParts<T, S> = (
        (fixed, instance),
        ((before.spec_pack(), Ghost(link_point)), (successor, (consumer_start, link_handoff))),
    );
    before.from_parts_spec_pack();
    let ghost prior = LiveState { generations: state.generations.insert(generation, prior_entry), ..state };
    assert(live_inv(key, prior));
    let tracked new_entry = GenEntry {
        fixed, instance, life: life.pack(), link_point: Ghost(link_point), successor, consumer_start, link_handoff,
    };
    state.generations.tracked_insert(generation, new_entry.pack());
    assert(state.generations.dom() =~= prior.generations.dom());
    assert(gen_fixed_map(state.generations) =~= gen_fixed_map(prior.generations));
    assert(words_valid(key, state));
    assert(phase_valid(key, state));
    assert(consumer_valid(key, state));
    assert forall |g: nat| #[trigger] state.generations.contains_key(g) implies gen_entry_valid(key, state, g) by {
        if g != generation {
            assert(prior.generations.contains_key(g));
            assert(state.generations[g] == prior.generations[g]);
            assert(gen_entry_valid(key, prior, g));
        } else {
            assert(gen_entry_valid(key, prior, generation));
        }
    };
    assert(active_gen_valid(key, state));
    assert(tail_views_valid(key, state)) by {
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
    assert(logs_valid(key, state));
    assert(cycle_valid(key, state));
    assert(observer_valid(key, state));
    state
}

} // verus!
