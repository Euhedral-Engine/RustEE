// verus: proven
//! Initial queue-word and slot permissions for Core activation.

#[cfg(verus_keep_ghost)]
pub(in crate::queues) mod handles;
pub(in crate::queues) mod physical;
#[cfg(verus_keep_ghost)]
pub(in crate::queues) use handles::{
    BoundedActors, BoundedHandleStart, bounded_slot_namespace, initial_producer_state,
};

use super::mp_protocol::MpStartBundle;
use super::{Config, Core, FirstChunkBinding, FirstChunkSlots, QueueWord, RecyclerStart};
use crate::queues::WriterLease;
use crate::queues::chunk::bounded_mp_slot::LinkWord;
use crate::queues::chunk::empty_slots::sealed::Sealed;
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::consumer_claim::{Checkout, McIdle};
use crate::queues::consumer_reader::ReaderLease;
use crate::queues::core::assembly::arc_adoption::Unpublished;
use crate::queues::core::initial_chunk::{CoreIdentity, InitialChunk};
use crate::queues::core::storage::PointsTo;
use crate::queues::queue_utils::RESIZING;
use crate::queues::role_access::RoleRight;
use crate::queues::sp_access::verus::multi_producer::{producer_state_start, ready_for_mp};
use crate::queues::sp_access::verus::{
    ChunkGenerations, EntryCache, EntryRight, HeadRight, MpEpochHistory, MpQueueWords,
    MpTailHistory, ProducerTickets, producer_state, state_later,
};
use crate::queues::verus::bounded_physical::ReaderProgress;
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::sp_credit::sees_latest;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen, group_thread_view_axioms};
use std::ptr;
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

pub(in crate::queues) type UnpackedInitialSlots<S> = (
    Map<usize, ViewAt<<S as Sealed>::LinkCell>>,
    Map<usize, AtomicPointsTo<<S as LinkWord>::MarkerWord>>,
    Ghost<Map<usize, nat>>,
    ViewSeen,
);

pub(in crate::queues) open spec fn unpacked_slots_valid<S: Sealed>(
    slots: Seq<S>, unpacked: UnpackedInitialSlots<S>,
) -> bool {
    &&& slots.len() <= usize::MAX
    &&& S::slots_unpacked(slots, unpacked.0, unpacked.1, unpacked.2@, unpacked.3@)
    &&& forall|i: usize| #[trigger] unpacked.0.contains_key(i) <==> i < slots.len()
    &&& forall|i: usize| #[trigger] unpacked.1.contains_key(i) <==> i < slots.len()
    &&& forall|i: usize| #[trigger] unpacked.2@.contains_key(i) <==> i < slots.len()
    &&& forall|i: usize| #![trigger unpacked.0[i]] #![trigger unpacked.1[i]] i < slots.len() ==> {
        &&& S::link_cell_vacant(slots, i, unpacked.0[i].value())
        &&& unpacked.3@.contains(unpacked.0[i].thread_view())
        &&& unpacked.1[i].loc() == slots[i as int].link_location()
        &&& unpacked.1[i].hist().is_singleton(unpacked.2@[i], (S::link_vacancy(), unpacked.1[i].hist().thread_view(unpacked.2@[i])))
        &&& unpacked.1[i].get_timestamp(unpacked.3@) matches Some(seen) && unpacked.2@[i] <= seen
        &&& unpacked.3@.contains(unpacked.1[i].hist().thread_view(unpacked.2@[i]))
        &&& unpacked.1[i].hist().is_max_timestamp(unpacked.2@[i])
        &&& unpacked.1[i].get_timestamp(unpacked.1[i].hist().thread_view(unpacked.2@[i])) matches Some(ts) && unpacked.2@[i] <= ts
    }
}

#[allow(dead_code, reason = "the queue-word permissions are erased from the native constructor")]
pub(in crate::queues) tracked struct InitialQueueWords {
    pub(super) tracked producer: ProducerTickets,
    pub(super) tracked head: HeadRight,
    pub(super) tracked entry: EntryCache,
    pub(super) tracked seen: ViewSeen,
}

/// Detached startup permissions returned when a growing Core is not attached to SPSC.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct GrowingDetached<T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked slots: FirstChunkSlots<T, S>,
    pub(in crate::queues) tracked owner: InitialChunk<T, S>,
    pub(in crate::queues) tracked words: InitialQueueWords,
    pub(in crate::queues) tracked entry: (EntryRight, PointsTo<bool>),
    pub(in crate::queues) tracked recycler: RecyclerStart<T, S>,
}

/// Independent permissions left after adopting a growing Core.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct GrowingStart<T, S: SlotStorage<T>> {
    pub(in crate::queues) tracked detached: Option<GrowingDetached<T, S>>,
    pub(in crate::queues) tracked mp_bundle: Option<MpStartBundle<T, S>>,
    pub(in crate::queues) tracked identity: CoreIdentity,
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) open spec fn starts_growing_detached(
        &self, mp: bool, max: usize, start: GrowingDetached<T, S>,
    ) -> bool {
        &&& !self.configuration().bounded_mode()
        &&& self.configuration().valid_credit_window()
        &&& self.configuration().credit_window() == 2 * (self.ring_layout().slots() as int - 1)
        &&& self.owns_first_chunk_slots(start.slots)
        &&& self.has_growing_start_words(start.words)
        &&& self.growing_first_chunk_matches(start.slots.0@, start.owner)
        &&& start.owner.head_cell() == self.head_chunk_id()
        &&& initial_entry_matches(*self, start.words, start.entry)
        &&& start.owner.entry_location() == start.entry.0.word().loc()
        &&& self.starts_recycler(mp, max, start.recycler)
    }

    pub(in crate::queues) open spec fn starts_growing(
        &self, mp: bool, max: usize, start: GrowingStart<T, S>,
    ) -> bool {
        &&& start.identity.valid()
        &&& start.identity.id() == self.identity()
        &&& match start.detached {
            Some(detached) => start.mp_bundle.is_none() && self.starts_growing_detached(mp, max, detached),
            None => if mp {
                &&& self.growing_mp_ready(max)
                &&& start.mp_bundle matches Some(bundle)
                    && bundle.matches_protocol(self.mp_protocol_opt().unwrap())
            } else {
                &&& start.mp_bundle.is_none()
                &&& self.growing_spsc_ready(max)
            },
        }
    }
}

impl InitialQueueWords {
    pub(in crate::queues) closed spec fn snapshot(self) -> (ProducerTickets, HeadRight, EntryCache, ThreadView) {
        (self.producer, self.head, self.entry, self.seen@)
    }

    pub(super) proof fn expose_snapshot(&self)
        ensures self.snapshot() == (self.producer, self.head, self.entry, self.seen@),
    {}

    pub(super) open spec fn matches(
        &self, config: Config, tail: QueueWord, head: QueueWord, epoch: QueueWord,
    ) -> bool {
        &&& ready_for_mp(self.producer, self.head, self.seen@)
        &&& self.producer.valid()
        &&& self.producer.owns_tail()
        &&& self.head.valid()
        &&& self.head.word().loc() == head.loc()
        &&& self.head.positions()[self.head.tip()] == 0
        &&& sees_latest(self.head.word(), self.seen@, self.head.tip())
        &&& self.producer.tail_word().loc() == tail.loc()
        &&& self.producer.epoch_word().loc() == epoch.loc()
        &&& self.producer.positions().head == head.loc()
        &&& self.producer.positions().bounded == config.bounded_mode()
        &&& self.producer.positions().window == config.credit_window()
        &&& self.producer.positions().tail == 0
        &&& self.producer.positions().epoch == config.credit_window() as int
        &&& self.producer.visible(self.seen@)
        &&& self.entry.current_for(self.producer)
        &&& self.entry.entered(self.head)
        &&& self.entry.start() == 0
        &&& self.entry.floor() == Some(self.entry.origin())
        &&& self.entry.origin().position == 0
        &&& covers_head_message(self.head, self.entry.origin())
        &&& self.seen@.contains(self.entry.origin().seen)
    }

    pub(super) open spec fn epoch_view(&self) -> ThreadView {
        self.producer.epoch_word().hist().thread_view(self.producer.positions().epoch_stamp)
    }

    pub(super) open spec fn words_seen_view(&self) -> ThreadView {
        self.seen@
    }
}

pub(in crate::queues) open spec fn initial_entry_matches<T, S: SlotStorage<T>>(
    core: Core<T, S>, words: InitialQueueWords, entry: (EntryRight, PointsTo<bool>),
) -> bool {
    let (right, waiting) = entry;
    &&& waiting.id() == core.entry_cache_id()
    &&& *waiting.value() == false
    &&& right.valid()
    &&& right.owner() == Some(core.head_counter().loc())
    &&& right.initial_entered()
    &&& right.entry().is_none()
    &&& right.start() == 0
    &&& right.activation() == words.snapshot().0.active()
    &&& words.snapshot().3.contains(right.reset_seen())
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) closed spec fn has_growing_start_words(&self, words: InitialQueueWords) -> bool {
        &&& !self.configuration().bounded_mode()
        &&& words.matches(self.configuration(), self.tail_counter(), self.head_counter(), self.epoch_counter())
        &&& words.producer.positions().window == 2 * (self.ring_layout().slots() as int - 1)
    }

    pub(super) proof fn bind_growing_start_words(&self, words: InitialQueueWords)
        requires
            !self.configuration().bounded_mode(),
            words.matches(self.configuration(), self.tail_counter(), self.head_counter(), self.epoch_counter()),
            self.configuration().credit_window() == 2 * (self.ring_layout().slots() as int - 1),
        ensures self.has_growing_start_words(words),
    {}

    pub(in crate::queues) proof fn into_growing_start_words(
        &self, tracked words: InitialQueueWords,
    ) -> (tracked parts: (ProducerTickets, HeadRight, EntryCache, ViewSeen))
        requires self.has_growing_start_words(words),
        ensures
            (parts.0, parts.1, parts.2, parts.3@) == words.snapshot(),
            ready_for_mp(parts.0, parts.1, parts.3@),
            parts.0.valid(), parts.0.owns_tail(), parts.0.visible(parts.3@),
            parts.0.tail_word().loc() == self.tail_counter().loc(),
            parts.0.epoch_word().loc() == self.epoch_counter().loc(),
            parts.0.positions().head == self.head_counter().loc(),
            !parts.0.positions().bounded, parts.0.positions().tail == 0,
            parts.0.positions().epoch == parts.0.positions().window,
            parts.0.positions().window == 2 * (self.ring_layout().slots() as int - 1),
            parts.1.valid(), parts.1.word().loc() == self.head_counter().loc(),
            parts.1.positions()[parts.1.tip()] == 0,
            parts.2.current_for(parts.0), parts.2.entered(parts.1),
            parts.2.origin().position == 0, parts.3@.contains(parts.2.origin().seen),
    {
        let tracked InitialQueueWords { producer, head, entry, seen } = words;
        (producer, head, entry, seen)
    }
}

type MpCounters = (AtomicPointsTo<i64>, AtomicPointsTo<i64>, Ghost<MpQueueWords>, MpTailHistory, MpEpochHistory);
type MpCursors<T, S> = (
    ChunkLease<T, S>, PointsTo<*mut Chunk<T, S>>, AtomicPointsTo<*mut Chunk<T, S>>,
    AtomicPointsTo<*mut Chunk<T, S>>, Ghost<nat>,
);
pub(in crate::queues) type MpStart<T, S> = (MpCounters, MpCursors<T, S>, ChunkGenerations<T, S>, HeadRight, EntryCache, ViewSeen);

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) open spec fn mp_started(
        &self, first: FirstChunkSlots<T, S>, initial: InitialQueueWords, owner: InitialChunk<T, S>, start: MpStart<T, S>,
    ) -> bool {
        let ((tail, epoch, words, tails, epochs), (lease, front, chunk, next, vacant), ledger, head, entry, seen) = start;
        let (tickets, initial_head, marker, before) = initial.snapshot();
        let stamp = tickets.positions().tail_stamp;
        let limit = tickets.positions().epoch_stamp;
        &&& head == initial_head && entry == marker && entry.current_for(tickets) && entry.entered(head)
        &&& head.valid() && head.positions().contains_key(head.tip()) && head.positions()[head.tip()] == 0
        &&& tail == tickets.tail_word() && epoch == tickets.epoch_word()
        &&& tail.loc() == self.tail_counter().loc() && epoch.loc() == self.epoch_counter().loc()
        &&& head.word().loc() == self.head_counter().loc()
        &&& words@.tail() == tail.loc() && words@.epoch() == epoch.loc() && words@.head() == head.word().loc()
        &&& !words@.bounded() && words@.window() == self.configuration().credit_window()
        &&& tails.tip() == stamp && tails.positions() == Map::empty().insert(stamp, 0int)
        &&& epochs.tip() == limit && epochs.installed() == limit
        &&& epochs.positions() == Map::empty().insert(limit, words@.window() as int)
        &&& tail.hist().is_singleton(stamp, (0, tail.hist().thread_view(stamp)))
        &&& epoch.hist().is_singleton(limit, (words@.window(), epoch.hist().thread_view(limit)))
        &&& tail.get_timestamp(tail.hist().thread_view(stamp)) == Some(stamp)
        &&& epoch.get_timestamp(epoch.hist().thread_view(limit)) == Some(limit)
        &&& producer_state(tails, tail, epochs, epoch, head, words@.window() as int, seen@)
        &&& seen@.contains(before) && seen@.contains(lease.initialized_at())
        &&& lease.binds(first.0@.pointer()) && lease.chunk_value().slot_values() == first.0@.slot_values()
        &&& lease.chunk_value().entry_location() == owner.entry_location() && lease.chunk_value().terminal_empty()
        &&& lease.chunk_value().recycle_view().is_none()
        &&& front.id() == self.head_chunk_id() && *front.value() == first.0@.pointer()
        &&& next.loc() == lease.chunk_value().successor_location()
        &&& next.hist().is_singleton(vacant@, (ptr::null_mut::<Chunk<T, S>>(), next.hist().thread_view(vacant@)))
        &&& sees_latest(next, seen@, vacant@) && seen@.contains(next.hist().thread_view(vacant@))
        &&& next.get_timestamp(next.hist().thread_view(vacant@)) == Some(vacant@)
        &&& chunk.loc() == self.tail_chunk_loc()
        &&& sees_latest(chunk, seen@, ledger.generation_at(stamp))
        &&& sees_latest(tail, seen@, stamp) && sees_latest(epoch, seen@, limit)
        &&& sees_latest(head.word(), seen@, head.tip())
        &&& seen@.contains(tail.hist().thread_view(stamp))
        &&& seen@.contains(head.word().hist().thread_view(head.tip()))
        &&& ledger.valid(chunk, tail) && ledger.tail() == tail.loc() && ledger.chunk() == chunk.loc()
        &&& ledger.base() == seen@ && ledger.slots() == self.ring_layout().slots()
        &&& ledger.tip() == stamp && ledger.staged().is_none()
        &&& ledger.knows(ledger.generation_at(stamp)) && ledger.identity(ledger.generation_at(stamp)) == lease
        &&& chunk.hist().is_singleton(ledger.generation_at(stamp),
            (first.0@.pointer(), chunk.hist().thread_view(ledger.generation_at(stamp))))
    }

    /// Consume the original words and cursors once. Slot permissions, entry and recycler rights stay with the caller.
    pub(in crate::queues) proof fn start_mp(
        &self, first: FirstChunkSlots<T, S>, tracked initial: InitialQueueWords, tracked owner: InitialChunk<T, S>,
    ) -> (tracked start: MpStart<T, S>)
        requires
            self.owns_first_chunk_slots(first), self.has_growing_start_words(initial),
            self.growing_first_chunk_matches(first.0@, owner),
        ensures self.mp_started(first, initial, owner, start),
    {
        broadcast use {group_view_history, group_thread_view_axioms};
        self.first_slot_custody(first);
        let pointer = first.0@.pointer();
        let tracked (lease, ready, front, chunk, published, Ghost(chunk_stamp), next, empty, vacant) =
            owner.into_cursors(self.head_chunk_id(), self.tail_chunk_loc(), pointer, first.0@.slot_values());
        let tracked (tickets, head, entry, before) = self.into_growing_start_words(initial);
        let tracked counters = producer_state_start(tickets, head, before@);
        let tracked seen = before.join(ready).join(published).join(empty);
        let (tail, epoch, words, tails, epochs) = counters;
        state_later(tails, tail, epochs, epoch, head, words@.window() as int, before@, seen@);
        let stamp = tickets.positions().tail_stamp;
        assert(tail.hist().value(stamp) == 0);
        assert(0i64 & RESIZING == 0) by (compute);
        let tracked ledger = ChunkGenerations::start(chunk, tail, chunk_stamp, stamp, pointer, published@, seen@, &lease);
        next.get_timestamp_monotonic(seen@, empty@);
        chunk.get_timestamp_monotonic(seen@, published@);
        tail.get_timestamp_monotonic(seen@, before@);
        epoch.get_timestamp_monotonic(seen@, before@);
        head.word().get_timestamp_monotonic(seen@, before@);
        ThreadView::contains_trans(seen@, ready@, lease.initialized_at());
        ThreadView::contains_trans(seen@, before@, head.word().hist().thread_view(head.tip()));
        ThreadView::contains_trans(seen@, head.word().hist().thread_view(head.tip()), tail.hist().thread_view(stamp));
        (counters, (lease, front, chunk, next, vacant), ledger, head, entry, seen)
    }

    /// Consume the initial words and slots of a bounded multi-producer Core while the Core retains
    /// its stationary first chunk.
    pub(in crate::queues) proof fn start_bounded_mp(
        &self, capacity: u64, tracked start: BoundedStart<T, S>,
    ) -> (tracked out: (
        FirstChunkSlots<T, S>,
        MpCounters,
        ChunkGenerations<T, S>,
        HeadRight,
        EntryCache,
        ViewSeen,
    ))
        requires self.starts_bounded(capacity, start) || self.starts_bounded_unpacked(capacity, start),
        ensures
            ({
                let (slots, (tail, epoch, words, tails, epochs), ledger, head, entry, seen) = out;
                let stamp = tails.tip();
                let limit = epochs.tip();
                let lease = self.bounded_lease();
                let chunk = self.bounded_tail_word();
                let generation = self.bounded_tail_stamp();
                &&& self.has_bounded_chunk()
                &&& self.owns_first_chunk_slots(slots)
                &&& slots.0@ == start.binding()
                &&& self.retains_first_chunk(slots.0@.pointer(), slots.0@.slot_values())
                &&& lease.binds(slots.0@.pointer())
                &&& lease.chunk_value().slot_values() == slots.0@.slot_values()
                &&& tail.loc() == self.tail_counter().loc() && epoch.loc() == self.epoch_counter().loc()
                &&& head.word().loc() == self.head_counter().loc()
                &&& words@.tail() == tail.loc() && words@.epoch() == epoch.loc() && words@.head() == head.word().loc()
                &&& words@.bounded() && self.configuration().bounded_mode()
                &&& self.configuration().valid_credit_window()
                &&& words@.window() == self.configuration().credit_window()
                &&& words@.window() as int == 2 * capacity as int
                &&& words@.window() as int <= 2 * (self.ring_layout().slots() as int - 1)
                &&& self.ring_layout().slots() == crate::queues::queue_utils::rounded_slots((capacity + 1) as u64)
                &&& chunk.loc() == self.tail_chunk_loc()
                &&& tails.positions() == Map::empty().insert(stamp, 0int)
                &&& epochs.installed() == limit && epochs.positions() == Map::empty().insert(limit, words@.window() as int)
                &&& tail.hist().is_singleton(stamp, (0, tail.hist().thread_view(stamp)))
                &&& epoch.hist().is_singleton(limit, (words@.window(), epoch.hist().thread_view(limit)))
                &&& tail.get_timestamp(tail.hist().thread_view(stamp)) == Some(stamp)
                &&& epoch.get_timestamp(epoch.hist().thread_view(limit)) == Some(limit)
                &&& head.valid() && head.positions().contains_key(head.tip()) && head.positions()[head.tip()] == 0
                &&& producer_state(tails, tail, epochs, epoch, head, words@.window() as int, seen@)
                &&& seen@.contains(lease.initialized_at())
                &&& seen@.contains(self.bounded_tail_view())
                &&& sees_latest(chunk, seen@, generation)
                &&& sees_latest(tail, seen@, stamp) && sees_latest(epoch, seen@, limit)
                &&& sees_latest(head.word(), seen@, head.tip())
                &&& seen@.contains(tail.hist().thread_view(stamp))
                &&& seen@.contains(head.word().hist().thread_view(head.tip()))
                &&& ledger.valid(chunk, tail) && ledger.tail() == tail.loc() && ledger.chunk() == chunk.loc()
                &&& ledger.base() == seen@ && ledger.slots() == self.ring_layout().slots()
                &&& ledger.tip() == stamp && ledger.staged().is_none()
                &&& ledger.generation_at(stamp) == generation
                &&& ledger.knows(generation) && ledger.identity(generation) == lease
                &&& chunk.hist().is_singleton(generation, (slots.0@.pointer(), chunk.hist().thread_view(generation)))
            }),
    {
        broadcast use {group_view_history, group_thread_view_axioms};
        let tracked (slots, tickets, head, entry, words_seen, alloc_seen, tail_view) =
            self.into_bounded_start_with_tail_view(capacity, start);
        self.first_slot_custody(slots);
        let pointer = slots.0@.pointer();
        self.expose_bounded_tail(pointer, slots.0@.slot_values());
        let ghost lease = self.bounded_lease();
        let ghost chunk = self.bounded_tail_word();
        let ghost chunk_stamp = self.bounded_tail_stamp();
        let tracked counters = producer_state_start(tickets, head, words_seen@);
        let tracked seen = words_seen.join(alloc_seen).join(tail_view);
        let (tail, epoch, words, tails, epochs) = counters;
        state_later(tails, tail, epochs, epoch, head, words@.window() as int, words_seen@, seen@);
        let stamp = tickets.positions().tail_stamp;
        assert(tail.hist().value(stamp) == 0);
        assert(0i64 & RESIZING == 0) by (compute);
        ThreadView::contains_trans(seen@, alloc_seen@, lease.initialized_at());
        let tracked ledger = ChunkGenerations::start_ghost(chunk, tail, chunk_stamp, stamp, pointer, tail_view@, seen@, lease);
        chunk.get_timestamp_monotonic(seen@, tail_view@);
        tail.get_timestamp_monotonic(seen@, words_seen@);
        epoch.get_timestamp_monotonic(seen@, words_seen@);
        head.word().get_timestamp_monotonic(seen@, words_seen@);
        ThreadView::contains_trans(seen@, words_seen@, head.word().hist().thread_view(head.tip()));
        ThreadView::contains_trans(seen@, head.word().hist().thread_view(head.tip()), tail.hist().thread_view(stamp));
        (slots, counters, ledger, head, entry, seen)
    }
}

/// The original activation permissions for one bounded queue.
#[allow(dead_code, reason = "bounded activation is erased from the native constructor")]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct BoundedStart<T, S: SlotStorage<T>> {
    pub(super) ghost binding: FirstChunkBinding<T, S>,
    pub(super) tracked raw_init: Option<S::Initialization>,
    pub(super) tracked unpacked: Option<UnpackedInitialSlots<S>>,
    pub(super) tracked words: InitialQueueWords,
    pub(super) tracked allocation_seen: ViewSeen,
    pub(in crate::queues) tracked reader_auth: Option<GhostVarAuth<ReaderProgress>>,
    pub(super) tracked tail_view: ViewSeen,
}

impl<T, S: SlotStorage<T>> BoundedStart<T, S> {
    pub(in crate::queues) closed spec fn binding(&self) -> super::FirstChunkBinding<T, S> {
        self.binding
    }

    pub(in crate::queues) closed spec fn has_unpacked_slots(&self) -> bool {
        self.unpacked.is_some()
    }

    pub(in crate::queues) closed spec fn entry_cache(&self) -> EntryCache { self.words.entry }

    pub(in crate::queues) closed spec fn words_seen(&self) -> ThreadView { self.words.seen@ }

    pub(in crate::queues) closed spec fn reader_authority(&self) -> Option<GhostVarAuth<ReaderProgress>> {
        self.reader_auth
    }

    pub(super) proof fn entry_is_original(&self)
        ensures
            self.entry_cache() == self.words.entry,
            self.binding() == self.binding,
            self.has_unpacked_slots() == self.unpacked.is_some(),
            self.words_seen() == self.words.seen@,
            self.reader_authority() == self.reader_auth,
    {}
}


pub(super) type GrowingBuildOut<T, S> = (
    Tracked<Option<RoleRight>>,
    Tracked<ViewSeen>,
    Tracked<Option<RoleRight>>,
    Tracked<ViewSeen>,
    Tracked<Option<ReaderLease>>,
    Tracked<Option<WriterLease>>,
    Tracked<GrowingStart<T, S>>,
    Tracked<Unpublished>,
    Tracked<Checkout>,
    Tracked<Option<McIdle>>,
);

pub(super) type RawBuildDetached<T, S> = (
    Ghost<FirstChunkBinding<T, S>>,
    Option<<S as Sealed>::Initialization>,
    Option<UnpackedInitialSlots<S>>,
    InitialQueueWords,
    Option<InitialChunk<T, S>>,
    (EntryRight, PointsTo<bool>),
    RecyclerStart<T, S>,
    Option<GhostVarAuth<ReaderProgress>>,
);

pub(super) type BuildOut<T, S> = (
    Tracked<Option<RoleRight>>,
    Tracked<ViewSeen>,
    Tracked<Option<RoleRight>>,
    Tracked<ViewSeen>,
    Tracked<Option<ReaderLease>>,
    Tracked<Option<WriterLease>>,
    Tracked<Option<RawBuildDetached<T, S>>>,
    Tracked<Option<MpStartBundle<T, S>>>,
    Tracked<ViewSeen>,
    Tracked<Unpublished>,
    Tracked<Checkout>,
    Tracked<CoreIdentity>,
    Tracked<Option<McIdle>>,
);

} // verus!
