// verus: proven
//! Which chunk each tail generation names.
//!
//! A generation is the run of tail writes between two reopenings. The ledger records
//! the identity of each chunk write while its unique lease follows the chunk. Only a
//! winning claim ties a relaxed pointer read to its generation. A borrow also needs
//! the matching live lease.

use crate::queues::verus::growing_physical::life::{Life, LifeKey, PosState, SlotRight};
use crate::queues::verus::growing_physical::loan;
use crate::queues::verus::growing_physical::shares::{Guarded, guarded_key, remaining};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, StoreData, UpdateData, group_view_history, store_insert_history, store_relaxed,
    update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use std::sync::atomic::Ordering;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;
use vstd::tokens::ElementToken;

use super::{ResizeClaim, ResizeSample, TailReservation};
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::queue_utils::RESIZING;

verus! {

broadcast use group_view_history;

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub(in crate::queues) tracked struct ChunkGenerations<T, S: SlotStorage<T>> {
    ghost tail: CellId,
    ghost chunk: CellId,
    ghost slots: nat,
    ghost base: ThreadView,
    ghost first: nat,
    ghost start: nat,
    ghost tip: nat,
    ghost generation: Map<nat, nat>,
    ghost staged: Option<nat>,
    ghost identities: Map<nat, ChunkLease<T, S>>,
}

/// Only the successful slot withdrawal can pair the live allocation share with its FIFO right.
#[verifier::reject_recursive_types(A)]
pub(in crate::queues) tracked struct SlotGrant<A> {
    tracked right: SlotRight,
    tracked share: Frac<A>,
    ghost winner: TailReservation,
    ghost generation: nat,
}

impl<A> SlotGrant<A> {
    pub(in crate::queues) closed spec fn right(self) -> SlotRight { self.right }

    pub(in crate::queues) closed spec fn share(self) -> Frac<A> { self.share }

    pub(in crate::queues) closed spec fn issued_for(self, winner: TailReservation, generation: nat) -> bool {
        self.winner == winner && self.generation == generation
    }

    pub(in crate::queues) proof fn slot(tracked &self) -> (tracked right: &SlotRight)
        ensures *right == self.right(),
    {
        &self.right
    }

    pub(in crate::queues) proof fn into_parts(tracked self) -> (tracked parts: (SlotRight, Frac<A>))
        ensures parts.0 == self.right(), parts.1 == self.share(),
    {
        (self.right, self.share)
    }
}

pub(in crate::queues) proof fn resizing_is_set(ticket: i64)
    ensures (ticket | RESIZING) & RESIZING != 0,
{
    assert(RESIZING == 1) by (compute);
    assert((ticket | 1i64) & 1i64 != 0) by (bit_vector);
}

/// The facts a native tail update leaves in the history, for the strong orderings.
pub(in crate::queues) proof fn update_facts(
    prior: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>, before: ThreadView, after_view: ThreadView,
    loaded: i64, stored: i64, event: UpdateData,
)
    requires update_success(prior, after, before, after_view, loaded, stored, Ordering::AcqRel, event),
    ensures
        store_insert_history(prior, after, stored, event.load_timestamp + 1, event.store_message_view),
        prior.hist().get(event.load_timestamp) == Some((loaded, event.load_message_view)),
        event.store_message_view.contains(event.load_message_view),
{
    ThreadView::contains_strict_contains(event.store_message_view, event.load_message_view);
}

/// The facts a native tail update leaves in the history for the Release ordering. The store
/// message carries everything the updater had seen.
pub(in crate::queues) proof fn release_update_facts(
    prior: AtomicPointsTo<i64>, after: AtomicPointsTo<i64>, before: ThreadView, after_view: ThreadView,
    loaded: i64, stored: i64, event: UpdateData,
)
    requires update_success(prior, after, before, after_view, loaded, stored, Ordering::Release, event),
    ensures
        store_insert_history(prior, after, stored, event.load_timestamp + 1, event.store_message_view),
        prior.hist().get(event.load_timestamp) == Some((loaded, event.load_message_view)),
        event.store_message_view.contains(before),
        after_view.contains(before),
{
    ThreadView::contains_strict_contains(event.store_message_view, event.load_message_view);
    ThreadView::contains_strict_contains(after_view, event.intermediate_thread_view);
    ThreadView::contains_trans(event.store_message_view, after_view, event.intermediate_thread_view);
    ThreadView::contains_trans(event.store_message_view, event.intermediate_thread_view, before);
    ThreadView::contains_trans(after_view, event.intermediate_thread_view, before);
}

impl<T, S: SlotStorage<T>> ChunkGenerations<T, S> {
    /// Reconstitute just the identity table alongside the unique current tail word.
    /// The table has only ghost fields. No slot, pointer or allocation permission is recreated.
    pub(in crate::queues::sp_access) proof fn unpack_ledger(
        tracked record: Ghost<Self>,
    ) -> (tracked out: Self)
        ensures out == record@,
    {
        let value = record@;
        Self {
            tail: value.tail, chunk: value.chunk, slots: value.slots, base: value.base,
            first: value.first, start: value.start, tip: value.tip, generation: value.generation,
            staged: value.staged, identities: value.identities,
        }
    }

    pub(in crate::queues::sp_access) proof fn with_tail(
        tracked record: Ghost<Self>, chunk: AtomicPointsTo<*mut Chunk<T, S>>, tracked tail: &AtomicPointsTo<i64>,
    ) -> (tracked out: Self)
        requires record@.valid(chunk, *tail),
        ensures out == record@,
    {
        let value = record@;
        Self {
            tail: value.tail, chunk: value.chunk, slots: value.slots, base: value.base,
            first: value.first, start: value.start, tip: value.tip, generation: value.generation,
            staged: value.staged, identities: value.identities,
        }
    }

    pub(in crate::queues) closed spec fn tail(self) -> CellId { self.tail }

    pub(in crate::queues) closed spec fn chunk(self) -> CellId { self.chunk }

    pub(in crate::queues) closed spec fn slots(self) -> nat { self.slots }

    /// A view every producer holds from the queue's publication.
    pub(in crate::queues) closed spec fn base(self) -> ThreadView { self.base }

    pub(in crate::queues) closed spec fn tip(self) -> nat { self.tip }

    /// The chunk write a tail write's generation owns.
    pub(in crate::queues) closed spec fn generation_at(self, stamp: nat) -> nat { self.generation[stamp] }

    pub(in crate::queues) closed spec fn has_tail(self, stamp: nat) -> bool { self.generation.contains_key(stamp) }

    pub(in crate::queues) closed spec fn staged(self) -> Option<nat> { self.staged }

    pub(in crate::queues) closed spec fn knows(self, stamp: nat) -> bool { self.identities.contains_key(stamp) }

    pub(in crate::queues) closed spec fn identity(self, stamp: nat) -> ChunkLease<T, S> { self.identities[stamp] }

    /// Every earlier reservation still names the same generation and allocation.
    pub(in crate::queues) open spec fn extends(self, prior: Self) -> bool {
        &&& forall |at: nat| prior.has_tail(at) ==> #[trigger] self.has_tail(at)
            && self.generation_at(at) == prior.generation_at(at)
        &&& forall |at: nat| prior.knows(at) ==> #[trigger] self.knows(at)
            && self.identity(at) == prior.identity(at)
    }

    pub(in crate::queues) proof fn extends_transitive(self, prior: Self, middle: Self)
        requires self.extends(middle), middle.extends(prior),
        ensures self.extends(prior),
    {
        assert forall |at: nat| prior.has_tail(at) implies #[trigger] self.has_tail(at)
            && self.generation_at(at) == prior.generation_at(at) by {
            assert(middle.has_tail(at));
            assert(self.has_tail(at));
            assert(middle.generation_at(at) == prior.generation_at(at));
            assert(self.generation_at(at) == middle.generation_at(at));
        };
        assert forall |at: nat| prior.knows(at) implies #[trigger] self.knows(at)
            && self.identity(at) == prior.identity(at) by {
            assert(middle.knows(at));
            assert(self.knows(at));
            assert(middle.identity(at) == prior.identity(at));
            assert(self.identity(at) == middle.identity(at));
        };
    }

    pub(in crate::queues) proof fn tip_has_tail(
        &self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>,
    )
        requires self.valid(chunk, tail),
        ensures self.has_tail(self.tip()),
    {
        assert(self.start <= self.tip);
    }

    pub(in crate::queues) closed spec fn same_words(self, other: Self) -> bool {
        &&& self.tail == other.tail
        &&& self.chunk == other.chunk
        &&& self.slots == other.slots
        &&& self.base == other.base
        &&& self.first == other.first
        &&& self.start == other.start
    }

    closed spec fn frozen_tip(self, tail: AtomicPointsTo<i64>) -> bool {
        tail.hist().value(self.tip) & RESIZING != 0
    }

    /// The tail write's own message carries its generation's chunk write and initialization.
    closed spec fn publishes(
        self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>, stamp: nat,
    ) -> bool {
        let owned = self.generation[stamp];
        let message = tail.hist().thread_view(stamp);
        &&& message.contains(self.identities[owned].initialized_at())
        &&& chunk.get_timestamp(message) matches Some(floor) && owned <= floor
    }

    closed spec fn tail_stamps(self, tail: AtomicPointsTo<i64>) -> bool {
        &&& tail.loc() == self.tail
        &&& self.start <= self.tip
        &&& forall |stamp: nat| #[trigger] tail.hist().contains_timestamp(stamp)
            <==> self.start <= stamp && stamp <= self.tip
        &&& forall |stamp: nat| #[trigger] self.generation.contains_key(stamp)
            <==> self.start <= stamp && stamp <= self.tip
    }

    closed spec fn chunks_owned(self, chunk: AtomicPointsTo<*mut Chunk<T, S>>) -> bool {
        &&& chunk.loc() == self.chunk
        &&& forall |at: nat| #![trigger chunk.hist().contains_timestamp(at)] #![trigger self.identities.contains_key(at)]
            chunk.hist().contains_timestamp(at) <==> self.identities.contains_key(at)
        &&& forall |at: nat| #[trigger] self.identities.contains_key(at) ==> {
            &&& self.identities[at].binds(chunk.hist().value(at))
            &&& self.identities[at].chunk_value().slot_values().len() == self.slots
        }
    }

    closed spec fn generations_owned(
        self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>,
    ) -> bool {
        &&& self.generation[self.start] == self.first
        &&& self.identities.contains_key(self.first)
        &&& self.base.contains(self.identities[self.first].initialized_at())
        &&& chunk.get_timestamp(self.base) matches Some(floor) && self.first <= floor
        &&& forall |stamp: nat| #[trigger] self.generation.contains_key(stamp) ==> {
            &&& self.first <= self.generation[stamp]
            &&& self.identities.contains_key(self.generation[stamp])
            &&& self.generation[stamp] == self.first || self.publishes(chunk, tail, stamp)
        }
    }

    /// Every chunk write belongs to the tip's generation, except the one a resizer has staged
    /// while the tail is frozen.
    closed spec fn chunk_writes_settled(
        self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>,
    ) -> bool {
        &&& forall |stamp: nat| #[trigger] self.generation.contains_key(stamp)
            ==> self.generation[stamp] <= self.generation[self.tip]
        &&& forall |at: nat| #[trigger] chunk.hist().contains_timestamp(at) ==> {
            at <= self.generation[self.tip] || (self.staged == Some(at) && self.frozen_tip(tail))
        }
        &&& match self.staged {
            Some(at) => {
                &&& self.frozen_tip(tail)
                &&& self.identities.contains_key(at)
                &&& self.generation[self.tip] < at
            },
            None => true,
        }
    }

    pub(in crate::queues) closed spec fn valid(
        self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>,
    ) -> bool {
        &&& self.tail_stamps(tail)
        &&& self.chunks_owned(chunk)
        &&& self.generations_owned(chunk, tail)
        &&& self.chunk_writes_settled(chunk, tail)
    }

    /// Starts the ledger at the queue's first chunk and tail write. The base view is the
    /// one every producer holds from the queue's publication.
    pub(in crate::queues) proof fn start(
        chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>, chunk_stamp: nat, tail_stamp: nat,
        pointer: *mut Chunk<T, S>, chunk_view: ThreadView, base: ThreadView, tracked lease: &ChunkLease<T, S>,
    ) -> (tracked ledger: Self)
        requires
            chunk.hist().is_singleton(chunk_stamp, (pointer, chunk_view)),
            chunk.get_timestamp(chunk_view) == Some(chunk_stamp),
            tail.hist().is_singleton(tail_stamp, (tail.hist().value(tail_stamp), tail.hist().thread_view(tail_stamp))),
            lease.binds(pointer),
            tail.hist().value(tail_stamp) & RESIZING == 0,
            base.contains(lease.initialized_at()),
            base.contains(chunk_view),
        ensures
            ledger.valid(chunk, tail),
            ledger.tail() == tail.loc(), ledger.chunk() == chunk.loc(), ledger.base() == base,
            ledger.slots() == lease.chunk_value().slot_values().len(),
            ledger.tip() == tail_stamp, ledger.generation_at(tail_stamp) == chunk_stamp,
            ledger.staged().is_none(), ledger.knows(chunk_stamp), ledger.identity(chunk_stamp) == *lease,
    {
        chunk.get_timestamp_monotonic(base, chunk_view);
        let identities = Map::<nat, ChunkLease<T, S>>::empty().insert(chunk_stamp, *lease);
        let tracked ledger = Self {
            tail: tail.loc(), chunk: chunk.loc(), slots: identities[chunk_stamp].chunk_value().slot_values().len() as nat,
            base, first: chunk_stamp, start: tail_stamp, tip: tail_stamp,
            generation: Map::empty().insert(tail_stamp, chunk_stamp), staged: None, identities,
        };
        assert forall |stamp: nat| #[trigger] tail.hist().contains_timestamp(stamp)
            <==> ledger.start <= stamp && stamp <= ledger.tip by {};
        assert forall |stamp: nat| #[trigger] ledger.generation.contains_key(stamp)
            <==> ledger.start <= stamp && stamp <= ledger.tip by {};
        assert forall |at: nat| #![trigger chunk.hist().contains_timestamp(at)] #![trigger ledger.identities.contains_key(at)]
            chunk.hist().contains_timestamp(at) <==> ledger.identities.contains_key(at) by {};
        assert forall |at: nat| #[trigger] chunk.hist().contains_timestamp(at)
            implies at <= ledger.generation[ledger.tip] by {};
        ledger
    }

    /// Starts the ledger from a ghost allocation identity (for bounded stationary chunks
    /// retained inside `Core`).
    pub(in crate::queues) proof fn start_ghost(
        chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>, chunk_stamp: nat, tail_stamp: nat,
        pointer: *mut Chunk<T, S>, chunk_view: ThreadView, base: ThreadView, lease: ChunkLease<T, S>,
    ) -> (tracked ledger: Self)
        requires
            chunk.hist().is_singleton(chunk_stamp, (pointer, chunk_view)),
            chunk.get_timestamp(chunk_view) == Some(chunk_stamp),
            tail.hist().is_singleton(tail_stamp, (tail.hist().value(tail_stamp), tail.hist().thread_view(tail_stamp))),
            lease.binds(pointer),
            tail.hist().value(tail_stamp) & RESIZING == 0,
            base.contains(lease.initialized_at()),
            base.contains(chunk_view),
        ensures
            ledger.valid(chunk, tail),
            ledger.tail() == tail.loc(), ledger.chunk() == chunk.loc(), ledger.base() == base,
            ledger.slots() == lease.chunk_value().slot_values().len(),
            ledger.tip() == tail_stamp, ledger.generation_at(tail_stamp) == chunk_stamp,
            ledger.staged().is_none(), ledger.knows(chunk_stamp), ledger.identity(chunk_stamp) == lease,
    {
        chunk.get_timestamp_monotonic(base, chunk_view);
        let identities = Map::<nat, ChunkLease<T, S>>::empty().insert(chunk_stamp, lease);
        let tracked ledger = Self {
            tail: tail.loc(), chunk: chunk.loc(), slots: identities[chunk_stamp].chunk_value().slot_values().len() as nat,
            base, first: chunk_stamp, start: tail_stamp, tip: tail_stamp,
            generation: Map::empty().insert(tail_stamp, chunk_stamp), staged: None, identities,
        };
        assert forall |stamp: nat| #[trigger] tail.hist().contains_timestamp(stamp)
            <==> ledger.start <= stamp && stamp <= ledger.tip by {};
        assert forall |stamp: nat| #[trigger] ledger.generation.contains_key(stamp)
            <==> ledger.start <= stamp && stamp <= ledger.tip by {};
        assert forall |at: nat| #![trigger chunk.hist().contains_timestamp(at)] #![trigger ledger.identities.contains_key(at)]
            chunk.hist().contains_timestamp(at) <==> ledger.identities.contains_key(at) by {};
        assert forall |at: nat| #[trigger] chunk.hist().contains_timestamp(at)
            implies at <= ledger.generation[ledger.tip] by {};
        ledger
    }

    /// One tail update that loaded an open value: a reservation or the freeze. The tip's
    /// generation carries over, and nothing is staged.
    pub(in crate::queues) proof fn advance(
        tracked &mut self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, prior: AtomicPointsTo<i64>,
        after: AtomicPointsTo<i64>, before: ThreadView, after_view: ThreadView, loaded: i64, stored: i64,
        event: UpdateData,
    )
        requires
            old(self).valid(chunk, prior),
            update_success(prior, after, before, after_view, loaded, stored, Ordering::AcqRel, event),
            loaded & RESIZING == 0,
        ensures
            final(self).valid(chunk, after),
            final(self).same_words(*old(self)), final(self).extends(*old(self)),
            final(self).tail() == old(self).tail(),
            final(self).chunk() == old(self).chunk(),
            event.load_timestamp == old(self).tip(),
            final(self).slots() == old(self).slots(),
            final(self).base() == old(self).base(),
            final(self).tip() == old(self).tip() + 1, final(self).has_tail(final(self).tip()),
            final(self).generation_at(final(self).tip()) == old(self).generation_at(old(self).tip()),
            final(self).staged().is_none(),
    {
        update_facts(prior, after, before, after_view, loaded, stored, event);
        let stamp = event.load_timestamp;
        assert(prior.hist().contains_timestamp(stamp));
        assert(stamp <= self.tip);
        assert(!prior.hist().contains_timestamp(stamp + 1));
        assert(stamp + 1 > self.tip);
        assert(stamp == self.tip);
        assert(self.staged.is_none());
        let old_self = *self;
        let write = stamp + 1;
        let carried = self.generation[self.tip];
        self.generation = self.generation.insert(write, carried);
        self.tip = write;
        assert forall |at: nat| #[trigger] after.hist().contains_timestamp(at)
            <==> self.start <= at && at <= self.tip by {
            if at != write {
                assert(prior.hist().contains_timestamp(at) <==> after.hist().contains_timestamp(at));
            }
        };
        assert forall |at: nat| #[trigger] self.generation.contains_key(at)
            <==> self.start <= at && at <= self.tip by {};
        assert forall |at: nat| #[trigger] self.generation.contains_key(at) implies {
            &&& self.first <= self.generation[at]
            &&& self.identities.contains_key(self.generation[at])
            &&& self.generation[at] == self.first || self.publishes(chunk, after, at)
        } by {
            if at != write {
                assert(old_self.generation.contains_key(at));
                assert(after.hist().thread_view(at) == prior.hist().thread_view(at));
            } else {
                let owned = carried;
                assert(old_self.generation.contains_key(stamp));
                if owned != self.first {
                    let message = after.hist().thread_view(write);
                    assert(message == event.store_message_view);
                    assert(prior.hist().thread_view(stamp) == event.load_message_view);
                    ThreadView::contains_trans(message, event.load_message_view, self.identities[owned].initialized_at());
                    chunk.get_timestamp_monotonic(message, event.load_message_view);
                }
            }
        };
        assert forall |at: nat| #[trigger] chunk.hist().contains_timestamp(at) implies at <= self.generation[self.tip] by {
            assert(at <= old_self.generation[old_self.tip]);
        };
    }

    /// The resizer's relaxed chunk write while the tail is frozen. The chunk stamp lies above
    /// every earlier chunk write, so no earlier generation can mistake it for its own.
    pub(in crate::queues) proof fn stage_chunk(
        tracked &mut self, tracked lease: &ChunkLease<T, S>, tracked claim: &ResizeClaim,
        tail: AtomicPointsTo<i64>, chunk: AtomicPointsTo<*mut Chunk<T, S>>,
        chunk_after: AtomicPointsTo<*mut Chunk<T, S>>, before: ThreadView, after_view: ThreadView,
        pointer: *mut Chunk<T, S>, write: StoreData,
    )
        requires
            old(self).valid(chunk, tail),
            old(self).staged().is_none(),
            claim.frozen(tail, before),
            before.contains(old(self).base()),
            before.contains(lease.initialized_at()),
            store_relaxed(chunk, chunk_after, before, after_view, pointer, write.timestamp, write.message_view),
            lease.binds(pointer),
            lease.chunk_value().slot_values().len() == old(self).slots(),
        ensures
            final(self).valid(chunk_after, tail),
            final(self).same_words(*old(self)), final(self).extends(*old(self)),
            final(self).tail() == old(self).tail(),
            final(self).chunk() == old(self).chunk(),
            final(self).tip() == old(self).tip(),
            final(self).staged() == Some(write.timestamp),
            final(self).knows(write.timestamp),
            final(self).identity(write.timestamp) == *lease,
            final(self).slots() == old(self).slots(), final(self).base() == old(self).base(),
            old(self).generation_at(old(self).tip()) < write.timestamp,
            final(self).generation_at(final(self).tip()) == old(self).generation_at(old(self).tip()),
    {
        let freeze = claim.freeze();
        let frozen_at = freeze.load_timestamp + 1;
        assert(tail.hist().is_max_timestamp(frozen_at));
        assert(tail.hist().contains_timestamp(self.tip));
        assert(self.tip <= frozen_at);
        assert(frozen_at <= self.tip);
        assert(frozen_at == self.tip);
        resizing_is_set(claim.sample().ticket);
        assert(self.frozen_tip(tail));
        let held = self.generation[self.tip];
        let message = tail.hist().thread_view(self.tip);
        assert(message == freeze.store_message_view);
        assert(held <= chunk.get_timestamp(before).unwrap()) by {
            if held == self.first {
                chunk.get_timestamp_monotonic(before, self.base);
            } else {
                assert(self.generation.contains_key(self.tip));
                assert(self.publishes(chunk, tail, self.tip));
                assert(before.contains(message));
                chunk.get_timestamp_monotonic(before, message);
            }
        };
        assert(held < write.timestamp);
        assert(!chunk.hist().contains_timestamp(write.timestamp)) by {
            if chunk.hist().contains_timestamp(write.timestamp) {
                assert(write.timestamp <= held);
            }
        };
        let old_self = *self;
        self.identities = self.identities.insert(write.timestamp, *lease);
        self.staged = Some(write.timestamp);
        assert forall |at: nat| #![trigger chunk_after.hist().contains_timestamp(at)] #![trigger self.identities.contains_key(at)]
            chunk_after.hist().contains_timestamp(at) <==> self.identities.contains_key(at) by {
            if at != write.timestamp {
                assert(chunk.hist().contains_timestamp(at) <==> chunk_after.hist().contains_timestamp(at));
            }
        };
        assert forall |at: nat| #[trigger] self.identities.contains_key(at) implies {
            &&& self.identities[at].binds(chunk_after.hist().value(at))
            &&& self.identities[at].chunk_value().slot_values().len() == self.slots
        } by {
            if at != write.timestamp {
                assert(old_self.identities.contains_key(at));
                assert(chunk_after.hist().value(at) == chunk.hist().value(at));
            }
        };
        assert forall |stamp: nat| #[trigger] self.generation.contains_key(stamp) implies {
            &&& self.first <= self.generation[stamp]
            &&& self.identities.contains_key(self.generation[stamp])
            &&& self.generation[stamp] == self.first || self.publishes(chunk_after, tail, stamp)
        } by {
            assert(old_self.generation.contains_key(stamp));
            let owned = self.generation[stamp];
            assert(owned != write.timestamp) by {
                assert(owned <= held) by {
                    assert(old_self.generation[stamp] <= old_self.generation[old_self.tip]) by {
                        assert(chunk.hist().contains_timestamp(owned));
                    };
                };
            };
            if owned != self.first {
                chunk.get_timestamp_loc(chunk_after, tail.hist().thread_view(stamp));
            }
        };
        chunk.get_timestamp_loc(chunk_after, self.base);
        assert forall |at: nat| #[trigger] chunk_after.hist().contains_timestamp(at) implies {
            at <= self.generation[self.tip] || (self.staged == Some(at) && self.frozen_tip(tail))
        } by {
            if at != write.timestamp {
                assert(chunk.hist().contains_timestamp(at));
            }
        };
    }

    /// The tail is frozen exactly while a chunk write is staged, and a frozen tail's current
    /// write holds a frozen value. A peer's update loads the current write, so no peer whose
    /// loaded value is open can have its update applied.
    pub(in crate::queues) proof fn frozen_tail_rejects_open_update(
        tracked &self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>, loaded: i64,
        load_timestamp: nat,
    )
        requires
            self.valid(chunk, tail),
            self.staged().is_some(),
            tail.hist().is_max_timestamp(load_timestamp),
            tail.hist().value(load_timestamp) == loaded,
        ensures loaded & RESIZING != 0,
    {
        assert(tail.hist().contains_timestamp(self.tip));
        assert(load_timestamp == self.tip);
    }

    /// The reopening store: the Release update of the frozen write by the resizer. The staged
    /// chunk write becomes the new generation's chunk, and the tail write that reopens carries
    /// it.
    pub(in crate::queues) proof fn reopen(
        tracked &mut self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, prior: AtomicPointsTo<i64>,
        after: AtomicPointsTo<i64>, before: ThreadView, after_view: ThreadView, loaded: i64, stored: i64,
        event: UpdateData,
    )
        requires
            old(self).valid(chunk, prior),
            old(self).staged().is_some(),
            old(self).knows(old(self).staged().unwrap()),
            before.contains(old(self).identity(old(self).staged().unwrap()).initialized_at()),
            chunk.get_timestamp(before) matches Some(floor) && old(self).staged().unwrap() <= floor,
            update_success(prior, after, before, after_view, loaded, stored, Ordering::Release, event),
            loaded & RESIZING != 0,
        ensures
            final(self).valid(chunk, after),
            final(self).same_words(*old(self)), final(self).extends(*old(self)),
            final(self).tail() == old(self).tail(),
            final(self).chunk() == old(self).chunk(),
            event.load_timestamp == old(self).tip(),
            final(self).slots() == old(self).slots(),
            final(self).base() == old(self).base(),
            final(self).tip() == old(self).tip() + 1, final(self).has_tail(final(self).tip()),
            final(self).generation_at(final(self).tip()) == old(self).staged().unwrap(),
            final(self).staged().is_none(),
            after_view.contains(before),
    {
        release_update_facts(prior, after, before, after_view, loaded, stored, event);
        let stamp = event.load_timestamp;
        assert(prior.hist().contains_timestamp(stamp));
        assert(stamp <= self.tip);
        assert(!prior.hist().contains_timestamp(stamp + 1));
        assert(stamp + 1 > self.tip);
        assert(stamp == self.tip);
        let old_self = *self;
        let write = stamp + 1;
        let staged = self.staged.unwrap();
        self.generation = self.generation.insert(write, staged);
        self.tip = write;
        self.staged = None;
        let message = event.store_message_view;
        ThreadView::contains_trans(message, before, self.identities[staged].initialized_at());
        chunk.get_timestamp_monotonic(message, before);
        assert forall |at: nat| #[trigger] after.hist().contains_timestamp(at)
            <==> self.start <= at && at <= self.tip by {
            if at != write {
                assert(prior.hist().contains_timestamp(at) <==> after.hist().contains_timestamp(at));
            }
        };
        assert forall |at: nat| #[trigger] self.generation.contains_key(at)
            <==> self.start <= at && at <= self.tip by {};
        assert forall |at: nat| #[trigger] self.generation.contains_key(at) implies {
            &&& self.first <= self.generation[at]
            &&& self.identities.contains_key(self.generation[at])
            &&& self.generation[at] == self.first || self.publishes(chunk, after, at)
        } by {
            if at != write {
                assert(old_self.generation.contains_key(at));
                assert(after.hist().thread_view(at) == prior.hist().thread_view(at));
                assert(old_self.generation[at] <= old_self.generation[old_self.tip]) by {
                    assert(old_self.identities.contains_key(old_self.generation[at]));
                    assert(chunk.hist().contains_timestamp(old_self.generation[at]));
                };
            } else {
                assert(old_self.generation.contains_key(old_self.tip));
                assert(self.first <= old_self.generation[old_self.tip]);
                assert(after.hist().thread_view(write) == message);
                if staged != self.first {
                    assert(self.publishes(chunk, after, write));
                }
            }
        };
        assert forall |at: nat| #[trigger] chunk.hist().contains_timestamp(at) implies at <= self.generation[self.tip] by {
            assert(at <= old_self.generation[old_self.tip] || old_self.staged == Some(at));
        };
    }

    /// The resize sample for the generation a producer's tail write belongs to. The LINK slot
    /// is the generation's chunk slot at the frozen ticket and the successor cell is that
    /// chunk's own.
    pub(in crate::queues) closed spec fn resize_sample(
        self, epoch: CellId, tail_stamp: nat, epoch_stamp: nat, ticket: i64, logical_tail: int, window: i64,
    ) -> ResizeSample {
        let chunk = self.identities[self.generation[tail_stamp]].chunk_value();
        ResizeSample {
            tail: self.tail, epoch, tail_stamp, epoch_stamp, ticket, logical_tail, window,
            link_slot: S::physical_cell(chunk.slot_values()[(ticket as int / 2) % self.slots as int]),
            successor_cell: chunk.successor_location(),
        }
    }

    /// A sample built by the ledger names the LINK slot and successor cell of the chunk its
    /// tail write's generation owns.
    pub(in crate::queues) proof fn sample_names_generation(
        tracked &self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>, epoch: CellId,
        tail_stamp: nat, epoch_stamp: nat, ticket: i64, logical_tail: int, window: i64,
    )
        requires
            self.valid(chunk, tail),
            tail.hist().contains_timestamp(tail_stamp),
            0 < self.slots(),
        ensures
            ({
                let sample = self.resize_sample(epoch, tail_stamp, epoch_stamp, ticket, logical_tail, window);
                let owned = self.generation_at(tail_stamp);
                let index = (ticket as int / 2) % self.slots() as int;
                &&& self.knows(owned)
                &&& 0 <= index < self.identity(owned).chunk_value().slot_values().len()
                &&& sample.tail == self.tail()
                &&& sample.tail_stamp == tail_stamp
                &&& sample.epoch == epoch && sample.epoch_stamp == epoch_stamp && sample.ticket == ticket
                &&& sample.logical_tail == logical_tail && sample.window == window
                &&& sample.link_slot == S::physical_cell(self.identity(owned).chunk_value().slot_values()[index])
                &&& sample.successor_cell == self.identity(owned).chunk_value().successor_location()
            }),
    {
        assert(self.generation.contains_key(tail_stamp));
        let owned = self.generation[tail_stamp];
        assert(self.identities.contains_key(owned));
    }

    /// Lend the next FIFO cell and its live allocation share only inside a winning interval.
    /// In growing mode `owner.0 == Some(owner.1@)`; in bounded mode `owner.0.is_none()` and `Core` retains the lease.
    pub(in crate::queues) proof fn claim_live_slot<R, E, V>(
        tracked &self, tracked winner: &TailReservation, stamp: nat,
        owner: (Option<ChunkLease<T, S>>, Ghost<ChunkLease<T, S>>),
        tracked life: &mut Life<
            Guarded<R, (Option<ChunkLease<T, S>>, Ghost<ChunkLease<T, S>>)>,
            Guarded<E, (Option<ChunkLease<T, S>>, Ghost<ChunkLease<T, S>>)>,
            V,
        >,
        key: LifeKey<R, E, V>, id: Loc, tracked seen: ViewSeen,
    ) -> (tracked out: (SlotGrant<(Option<ChunkLease<T, S>>, Ghost<ChunkLease<T, S>>)>, E))
        requires
            winner.interval().0 == self.tail(), self.has_tail(winner.interval().1),
            self.generation_at(winner.interval().1) == stamp, self.knows(stamp),
            owner.1@ == self.identity(stamp),
            winner.interval().2 <= 2 * old(life).end,
            2 * old(life).end + 2 <= winner.interval().3,
            old(life).valid(), old(life).frozen.is_none(),
            old(life).key == guarded_key(key, owner, id),
            old(life).end - old(life).consumed < key.slots(),
            seen@.contains(old(life).next_seen()),
            key.slots() == self.identity(stamp).chunk_value().slot_values().len(),
            key.cells[key.index(old(life).end) as int] ==
                S::physical_cell(self.identity(stamp).chunk_value().slot_values()[key.index(old(life).end) as int]),
        ensures
            final(life).valid(), final(life).key == old(life).key, final(life).instance == old(life).instance,
            final(life).loaned_word == old(life).loaned_word,
            final(life).consumed == old(life).consumed, final(life).end == old(life).end + 1, final(life).frozen.is_none(),
            final(life).points == old(life).points, final(life).empties == old(life).empties,
            final(life).messages == old(life).messages,
            final(life).records == old(life).records,
            final(life).vacated == old(life).vacated,
            final(life).floor == old(life).floor,
            final(life).link_view == old(life).link_view,
            final(life).reader@ == old(life).reader@,
            final(life).vacant == old(life).vacant.remove(key.index(old(life).end)),
            final(life).marks.dom() == old(life).marks.dom().insert(old(life).end),
            forall |p: int| old(life).marks.contains_key(p) ==> #[trigger] final(life).marks[p] == old(life).marks[p],
            final(life).marks[out.0.right().position].id() == out.0.right().mark.id(),
            final(life).marks[out.0.right().position]@ == out.0.right().mark@,
            out.0.issued_for(*winner, stamp),
            out.0.right().position == old(life).end, out.0.right().ticket.instance_id() == key.registry,
            out.0.right().mark@.seen == old(life).next_seen(), out.0.right().mark@.granted == seen@,
            (key.vacant)(key.index(out.0.right().position), out.1, out.0.right().mark@.seen),
            out.0.share().resource() == owner, out.0.share().valid(id, remaining((key.index(out.0.right().position) + 1) as nat)),
            final(life).state(out.0.right().position) == PosState::Claimed,
    {
        let tracked (right, (payload, guard)) = life.claim(seen@);
        ThreadView::contains_trans(seen@, right.mark@.seen, guard.0.thread_view());
        let tracked grant = SlotGrant {
            right,
            share: loan::receive(guard, seen),
            winner: *winner,
            generation: stamp,
        };
        (grant, payload)
    }

    /// Lend the next FIFO cell and its allocation share only inside a winning interval.
    pub(in crate::queues) proof fn claim_slot<R, E, V>(
        tracked &self, tracked winner: &TailReservation, stamp: nat,
        tracked life: &mut Life<Guarded<R, ChunkLease<T, S>>, Guarded<E, ChunkLease<T, S>>, V>,
        key: LifeKey<R, E, V>, id: Loc, tracked seen: ViewSeen,
    ) -> (tracked out: (SlotGrant<ChunkLease<T, S>>, E))
        requires
            winner.interval().0 == self.tail(), self.has_tail(winner.interval().1),
            self.generation_at(winner.interval().1) == stamp, self.knows(stamp),
            winner.interval().2 <= 2 * old(life).end,
            2 * old(life).end + 2 <= winner.interval().3,
            old(life).valid(), old(life).frozen.is_none(),
            old(life).key == guarded_key(key, self.identity(stamp), id),
            old(life).end - old(life).consumed < key.slots(),
            seen@.contains(old(life).next_seen()),
            key.slots() == self.identity(stamp).chunk_value().slot_values().len(),
            key.cells[key.index(old(life).end) as int] ==
                S::physical_cell(self.identity(stamp).chunk_value().slot_values()[key.index(old(life).end) as int]),
        ensures
            final(life).valid(), final(life).key == old(life).key, final(life).instance == old(life).instance,
            final(life).loaned_word == old(life).loaned_word,
            final(life).consumed == old(life).consumed, final(life).end == old(life).end + 1, final(life).frozen.is_none(),
            final(life).points == old(life).points, final(life).empties == old(life).empties,
            final(life).messages == old(life).messages,
            final(life).records == old(life).records,
            final(life).vacated == old(life).vacated,
            final(life).floor == old(life).floor,
            final(life).link_view == old(life).link_view,
            final(life).reader@ == old(life).reader@,
            final(life).vacant == old(life).vacant.remove(key.index(old(life).end)),
            final(life).marks.dom() == old(life).marks.dom().insert(old(life).end),
            forall |p: int| old(life).marks.contains_key(p) ==> #[trigger] final(life).marks[p] == old(life).marks[p],
            final(life).marks[out.0.right().position].id() == out.0.right().mark.id(),
            final(life).marks[out.0.right().position]@ == out.0.right().mark@,
            out.0.issued_for(*winner, stamp),
            out.0.right().position == old(life).end, out.0.right().ticket.instance_id() == key.registry,
            out.0.right().mark@.seen == old(life).next_seen(), out.0.right().mark@.granted == seen@,
            (key.vacant)(key.index(out.0.right().position), out.1, out.0.right().mark@.seen),
            out.0.share().resource() == self.identity(stamp), out.0.share().valid(id, remaining((key.index(out.0.right().position) + 1) as nat)),
            final(life).state(out.0.right().position) == PosState::Claimed,
    {
        let tracked (right, (payload, guard)) = life.claim(seen@);
        ThreadView::contains_trans(seen@, right.mark@.seen, guard.0.thread_view());
        let tracked grant = SlotGrant {
            right,
            share: loan::receive(guard, seen),
            winner: *winner,
            generation: stamp,
        };
        (grant, payload)
    }

    /// A historical mapping alone cannot lend the allocation.
    pub(in crate::queues) proof fn borrow_for_claim<'a>(
        tracked &self, tracked winner: &TailReservation,
        tracked grant: &'a SlotGrant<ChunkLease<T, S>>, stamp: nat,
    ) -> (tracked lease: &'a ChunkLease<T, S>)
        requires
            winner.interval().0 == self.tail(), self.has_tail(winner.interval().1),
            self.generation_at(winner.interval().1) == stamp,
            self.knows(stamp), self.identity(stamp) == grant.share().resource(),
            grant.issued_for(*winner, stamp),
            winner.interval().2 <= 2 * grant.right().position, 2 * grant.right().position + 2 <= winner.interval().3,
        ensures *lease == self.identity(stamp),
    {
        grant.share.borrow()
    }

    /// A successful CAS at the unfrozen tail identifies the relaxed pointer read
    /// and establishes visibility of the chunk initialization.
    pub(in crate::queues) proof fn sampled_generation(
        tracked &self, chunk: AtomicPointsTo<*mut Chunk<T, S>>, tail: AtomicPointsTo<i64>,
        sampled: nat, read_view: ThreadView, read_stamp: nat, pointer: *mut Chunk<T, S>,
    )
        requires
            self.valid(chunk, tail),
            tail.hist().is_max_timestamp(sampled),
            tail.hist().value(sampled) & RESIZING == 0,
            read_view.contains(tail.hist().thread_view(sampled)),
            read_view.contains(self.base()),
            chunk.hist().get_value(read_stamp) == Some(pointer),
            chunk.get_timestamp(read_view) matches Some(floor) ==> floor <= read_stamp,
        ensures
            sampled == self.tip(),
            read_stamp == self.generation_at(sampled),
            self.knows(read_stamp),
            self.identity(read_stamp).binds(pointer),
            self.identity(read_stamp).chunk_value().slot_values().len() == self.slots(),
            read_view.contains(self.identity(read_stamp).initialized_at()),
    {
        assert(tail.hist().contains_timestamp(self.tip));
        assert(sampled == self.tip);
        assert(chunk.hist().contains_timestamp(read_stamp));
        let owned = self.generation[sampled];
        assert(read_stamp <= owned);
        assert(self.identities.contains_key(read_stamp));
        let message = tail.hist().thread_view(sampled);
        if owned == self.first {
            chunk.get_timestamp_monotonic(read_view, self.base);
            ThreadView::contains_trans(read_view, self.base, self.identities[owned].initialized_at());
        } else {
            assert(self.generation.contains_key(sampled));
            assert(self.publishes(chunk, tail, sampled));
            chunk.get_timestamp_monotonic(read_view, message);
            ThreadView::contains_trans(read_view, message, self.identities[owned].initialized_at());
        }
        assert(owned <= read_stamp);
    }
}

} // verus!
