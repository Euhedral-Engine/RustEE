// verus: proven
//! Each producer keeps a receipt for its own Acquire. A later tail write preserves that evidence.

use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::queue_utils::RESIZING;
use crate::queues::sp_access::verus::{MpTailHistory, TicketEvidence};
use crate::queues::verus::growing_physical::tickets::{Ticket, TicketInstance, TicketNext};
use euhedral_weak_memory::atomic_weak::{
    AtomicPointsTo, UpdateData, group_view_history, store_insert_history, update_success,
};
use euhedral_weak_memory::thread_view::{ThreadView, group_thread_view_axioms};
use std::sync::atomic::Ordering;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::ElementToken;
use vstd::tokens::UniqueElementToken;
use vstd::tokens::ValueToken;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Entry = (TicketEvidence, int);
type Stored = (Ticket, GhostVarAuth<Entry>);
pub(in crate::queues) type ReadLog = (TicketNext, Map<int, Stored>);
pub(in crate::queues) type TailRead = (Ticket, GhostVar<Entry>);

/// A release reopens a frozen tail one stamp after its read. The writer
/// observes that stamp even when it does not acquire the release sequence.
pub(in crate::queues) closed spec fn reopened(read: TailRead) -> bool {
    let obs = read.1@.0.observation();
    exists |pt: AtomicPointsTo<i64>| pt.loc() == obs.word
        && (#[trigger] pt.get_timestamp(obs.seen) matches Some(t) && obs.stamp < t)
}

pub(in crate::queues) proof fn record_reopening(read: TailRead, pt: AtomicPointsTo<i64>)
    requires
        pt.loc() == read.1@.0.observation().word,
        pt.get_timestamp(read.1@.0.observation().seen) matches Some(t) && read.1@.0.observation().stamp < t,
    ensures reopened(read),
{}

pub(in crate::queues) proof fn reopening_stamp(
    read: TailRead, pt: AtomicPointsTo<i64>, before: ThreadView,
)
    requires
        reopened(read),
        pt.loc() == read.1@.0.observation().word,
        before.contains(read.1@.0.observation().seen),
    ensures
        pt.get_timestamp(before) matches Some(t) && read.1@.0.observation().stamp < t,
{
    let obs = read.1@.0.observation();
    let recorded = choose |prior: AtomicPointsTo<i64>| prior.loc() == obs.word
        && (#[trigger] prior.get_timestamp(obs.seen) matches Some(t) && obs.stamp < t);
    pt.get_timestamp_loc(recorded, obs.seen);
    pt.get_timestamp_monotonic(before, obs.seen);
}

pub(in crate::queues) open spec fn reached(read: TailRead, end: int) -> bool {
    read.1@.1 == end || (read.1@.1 + 1 == end && reopened(read))
}

pub(in crate::queues) open spec fn issued(receipt: TailRead, log: TicketInstance) -> bool {
    &&& receipt.0.instance_id() == log.id()
    &&& receipt.0.element().1@ == receipt.1.id()
}

pub(in crate::queues) open spec fn stored_at(
    value: Stored, index: int, log: TicketInstance, tail: AtomicPointsTo<i64>, positions: MpTailHistory,
) -> bool {
    let (read, position) = value.1@;
    let stamp = read.observation().stamp;
    &&& value.0.instance_id() == log.id() && value.0.element() == (index, Ghost(value.1.id()))
    &&& read.recorded(tail, read.observation().seen)
    &&& positions.positions().contains_key(stamp)
    &&& positions.positions()[stamp] == position
}

pub(in crate::queues) open spec fn recorded(
    entries: ReadLog, log: TicketInstance, tail: AtomicPointsTo<i64>, positions: MpTailHistory,
) -> bool {
    &&& entries.0.instance_id() == log.id()
    &&& forall |i: int| log.first() <= i < entries.0.value() ==>
        #[trigger] entries.1.contains_key(i) && stored_at(entries.1[i], i, log, tail, positions)
}

pub(in crate::queues) proof fn register(
    tracked entries: &mut ReadLog, tracked log: &TicketInstance,
    tail: AtomicPointsTo<i64>, positions: MpTailHistory, read: TicketEvidence,
) -> (tracked out: TailRead)
    requires
        recorded(*old(entries), *log, tail, positions),
        read.recorded(tail, read.observation().seen),
        positions.positions().contains_key(read.observation().stamp),
    ensures
        recorded(*final(entries), *log, tail, positions),
        issued(out, *log), out.1@ == (read, positions.positions()[read.observation().stamp]),
{
    let i = entries.0.value();
    let tracked (auth, entry) = GhostVarAuth::new((read, positions.positions()[read.observation().stamp]));
    let tracked ticket = log.append(i, Ghost(auth.id()), &mut entries.0);
    entries.1.tracked_insert(i, (ticket, auth));
    assert forall |j: int| log.first() <= j < entries.0.value() implies
        #[trigger] entries.1.contains_key(j) && stored_at(entries.1[j], j, *log, tail, positions) by {
        if i != j { assert(old(entries).1.contains_key(j)); }
    };
    (ticket, entry)
}

pub(in crate::queues) proof fn authenticate(
    tracked entries: &mut ReadLog, tracked log: &TicketInstance, tracked receipt: &TailRead,
    tail: AtomicPointsTo<i64>, positions: MpTailHistory, seen: ThreadView,
)
    requires
        recorded(*old(entries), *log, tail, positions), issued(*receipt, *log),
        seen.contains(receipt.1@.0.observation().seen),
    ensures
        recorded(*final(entries), *log, tail, positions),
        receipt.1@.0.recorded(tail, seen),
        positions.positions().contains_key(receipt.1@.0.observation().stamp),
        positions.positions()[receipt.1@.0.observation().stamp] == receipt.1@.1,
{
    let index = receipt.0.element().0;
    log.observe(receipt.0.element(), &mut entries.0, &receipt.0);
    assert(entries.1.contains_key(index));
    let tracked stored = entries.1.tracked_borrow(index);
    log.agrees(receipt.0.element(), stored.0.element(), &receipt.0, &stored.0);
    stored.1.agree(&receipt.1);
    tail.get_timestamp_monotonic(seen, receipt.1@.0.observation().seen);
}

pub(in crate::queues) proof fn preserve(
    entries: ReadLog, log: TicketInstance, before: AtomicPointsTo<i64>, prior: MpTailHistory,
    after: AtomicPointsTo<i64>, current: MpTailHistory, view: ThreadView, seen: ThreadView,
    ticket: i64, next: i64, operation: UpdateData, position: int,
)
    requires
        recorded(entries, log, before, prior), prior.valid(before),
        prior.tip() == operation.load_timestamp,
        current.positions() == prior.positions().insert(operation.load_timestamp + 1, position),
        update_success(before, after, view, seen, ticket, next, Ordering::AcqRel, operation),
    ensures recorded(entries, log, after, current),
{
    prior.positions_cover(before);
    assert forall |i: int| log.first() <= i < entries.0.value() implies
        #[trigger] entries.1.contains_key(i) && stored_at(entries.1[i], i, log, after, current) by {
        assert(entries.1.contains_key(i));
        let (sample, _) = entries.1[i].1@;
        let read = sample.observation();
        assert(before.hist().contains_timestamp(read.stamp));
        assert(read.stamp <= prior.tip());
        assert(before.hist().get(read.stamp) == after.hist().get(read.stamp));
        assert(sample.recorded(after, read.seen));
    };
}

/// General word-read authentication for any counter history (`tail`, `epoch`, or `head`).
pub(in crate::queues) open spec fn stored_map_at(
    value: Stored, index: int, log: TicketInstance, word: AtomicPointsTo<i64>, positions: Map<nat, int>,
) -> bool {
    let (read, position) = value.1@;
    let stamp = read.observation().stamp;
    &&& value.0.instance_id() == log.id() && value.0.element() == (index, Ghost(value.1.id()))
    &&& read.recorded(word, read.observation().seen)
    &&& positions.contains_key(stamp)
    &&& positions[stamp] == position
}

pub(in crate::queues) open spec fn recorded_map(
    entries: ReadLog, log: TicketInstance, word: AtomicPointsTo<i64>, positions: Map<nat, int>,
) -> bool {
    &&& entries.0.instance_id() == log.id()
    &&& forall |i: int| log.first() <= i < entries.0.value() ==>
        #[trigger] entries.1.contains_key(i) && stored_map_at(entries.1[i], i, log, word, positions)
}

pub(in crate::queues) proof fn register_word(
    tracked entries: &mut ReadLog, tracked log: &TicketInstance,
    word: AtomicPointsTo<i64>, positions: Map<nat, int>, read: TicketEvidence,
) -> (tracked out: TailRead)
    requires
        recorded_map(*old(entries), *log, word, positions),
        read.recorded(word, read.observation().seen),
        positions.contains_key(read.observation().stamp),
    ensures
        recorded_map(*final(entries), *log, word, positions),
        issued(out, *log), out.1@ == (read, positions[read.observation().stamp]),
{
    let i = entries.0.value();
    let tracked (auth, entry) = GhostVarAuth::new((read, positions[read.observation().stamp]));
    let tracked ticket = log.append(i, Ghost(auth.id()), &mut entries.0);
    entries.1.tracked_insert(i, (ticket, auth));
    assert forall |j: int| log.first() <= j < entries.0.value() implies
        #[trigger] entries.1.contains_key(j) && stored_map_at(entries.1[j], j, *log, word, positions) by {
        if i != j { assert(old(entries).1.contains_key(j)); }
    };
    (ticket, entry)
}

pub(in crate::queues) proof fn authenticate_word(
    tracked entries: &ReadLog, tracked log: &TicketInstance, tracked receipt: &TailRead,
    word: AtomicPointsTo<i64>, positions: Map<nat, int>, seen: ThreadView,
)
    requires
        recorded_map(*entries, *log, word, positions), issued(*receipt, *log),
        seen.contains(receipt.1@.0.observation().seen),
    ensures
        receipt.1@.0.recorded(word, seen),
        positions.contains_key(receipt.1@.0.observation().stamp),
        positions[receipt.1@.0.observation().stamp] == receipt.1@.1,
{
    let index = receipt.0.element().0;
    log.in_range(receipt.0.element(), &entries.0, &receipt.0);
    assert(entries.1.contains_key(index));
    let tracked stored = entries.1.tracked_borrow(index);
    log.agrees(receipt.0.element(), stored.0.element(), &receipt.0, &stored.0);
    stored.1.agree(&receipt.1);
    word.get_timestamp_monotonic(seen, receipt.1@.0.observation().seen);
}

pub(in crate::queues) proof fn preserve_word(
    entries: ReadLog, log: TicketInstance, before: AtomicPointsTo<i64>, prior: Map<nat, int>,
    after: AtomicPointsTo<i64>, current: Map<nat, int>, stored: i64, write: nat, message: ThreadView,
    position: int,
)
    requires
        recorded_map(entries, log, before, prior),
        store_insert_history(before, after, stored, write, message),
        current == prior.insert(write, position),
    ensures recorded_map(entries, log, after, current),
{
    assert forall |i: int| log.first() <= i < entries.0.value() implies
        #[trigger] entries.1.contains_key(i) && stored_map_at(entries.1[i], i, log, after, current) by {
        assert(entries.1.contains_key(i));
        let (sample, _) = entries.1[i].1@;
        let read = sample.observation();
        assert(before.hist().contains_timestamp(read.stamp));
        assert(read.stamp != write);
        assert(before.hist().get(read.stamp) == after.hist().get(read.stamp));
        before.get_timestamp_loc(after, read.seen);
        assert(sample.recorded(after, read.seen));
    };
}

/// Authenticated relaxed chunk-pointer observations (`(stamp, pointer, before_view)`).
pub(in crate::queues) type ChunkEntry<T, S> = (nat, *mut Chunk<T, S>, ThreadView);
pub(in crate::queues) type ChunkStored<T, S> = (Ticket, GhostVarAuth<ChunkEntry<T, S>>);
pub(in crate::queues) type ChunkReadLog<T, S> = (TicketNext, Map<int, ChunkStored<T, S>>);
pub(in crate::queues) type ChunkRead<T, S> = (Ticket, GhostVar<ChunkEntry<T, S>>);

pub(in crate::queues) open spec fn chunk_issued<T, S: SlotStorage<T>>(
    receipt: ChunkRead<T, S>, log: TicketInstance,
) -> bool {
    &&& receipt.0.instance_id() == log.id()
    &&& receipt.0.element().1@ == receipt.1.id()
}

pub(in crate::queues) open spec fn chunk_stored_at<T, S: SlotStorage<T>>(
    value: ChunkStored<T, S>, index: int, log: TicketInstance, chunk: AtomicPointsTo<*mut Chunk<T, S>>,
) -> bool {
    let (stamp, pointer, before) = value.1@;
    &&& value.0.instance_id() == log.id() && value.0.element() == (index, Ghost(value.1.id()))
    &&& chunk.hist().get_value(stamp) == Some(pointer)
    &&& chunk.get_timestamp(before) matches Some(floor) ==> floor <= stamp
}

pub(in crate::queues) open spec fn chunk_recorded<T, S: SlotStorage<T>>(
    entries: ChunkReadLog<T, S>, log: TicketInstance, chunk: AtomicPointsTo<*mut Chunk<T, S>>,
) -> bool {
    &&& entries.0.instance_id() == log.id()
    &&& forall |i: int| log.first() <= i < entries.0.value() ==>
        #[trigger] entries.1.contains_key(i) && chunk_stored_at(entries.1[i], i, log, chunk)
}

pub(in crate::queues) proof fn register_chunk<T, S: SlotStorage<T>>(
    tracked entries: &mut ChunkReadLog<T, S>, tracked log: &TicketInstance,
    chunk: AtomicPointsTo<*mut Chunk<T, S>>, stamp: nat, pointer: *mut Chunk<T, S>, before: ThreadView,
) -> (tracked out: ChunkRead<T, S>)
    requires
        chunk_recorded(*old(entries), *log, chunk),
        chunk.hist().get_value(stamp) == Some(pointer),
        chunk.get_timestamp(before) matches Some(floor) ==> floor <= stamp,
    ensures
        chunk_recorded(*final(entries), *log, chunk),
        chunk_issued(out, *log), out.1@ == (stamp, pointer, before),
{
    let i = entries.0.value();
    let tracked (auth, entry) = GhostVarAuth::new((stamp, pointer, before));
    let tracked ticket = log.append(i, Ghost(auth.id()), &mut entries.0);
    entries.1.tracked_insert(i, (ticket, auth));
    assert forall |j: int| log.first() <= j < entries.0.value() implies
        #[trigger] entries.1.contains_key(j) && chunk_stored_at(entries.1[j], j, *log, chunk) by {
        if i != j { assert(old(entries).1.contains_key(j)); }
    };
    (ticket, entry)
}

pub(in crate::queues) proof fn authenticate_chunk<T, S: SlotStorage<T>>(
    tracked entries: &ChunkReadLog<T, S>, tracked log: &TicketInstance,
    tracked receipt: &ChunkRead<T, S>, chunk: AtomicPointsTo<*mut Chunk<T, S>>,
)
    requires chunk_recorded(*entries, *log, chunk), chunk_issued(*receipt, *log),
    ensures
        chunk.hist().get_value(receipt.1@.0) == Some(receipt.1@.1),
        chunk.get_timestamp(receipt.1@.2) matches Some(floor) ==> floor <= receipt.1@.0,
{
    let index = receipt.0.element().0;
    log.in_range(receipt.0.element(), &entries.0, &receipt.0);
    assert(entries.1.contains_key(index));
    let tracked stored = entries.1.tracked_borrow(index);
    log.agrees(receipt.0.element(), stored.0.element(), &receipt.0, &stored.0);
    stored.1.agree(&receipt.1);
}

pub(in crate::queues) proof fn preserve_chunk<T, S: SlotStorage<T>>(
    entries: ChunkReadLog<T, S>, log: TicketInstance,
    before: AtomicPointsTo<*mut Chunk<T, S>>, after: AtomicPointsTo<*mut Chunk<T, S>>,
    stored: *mut Chunk<T, S>, write: nat, message: ThreadView,
)
    requires
        chunk_recorded(entries, log, before),
        store_insert_history(before, after, stored, write, message),
    ensures chunk_recorded(entries, log, after),
{
    assert forall |i: int| log.first() <= i < entries.0.value() implies
        #[trigger] entries.1.contains_key(i) && chunk_stored_at(entries.1[i], i, log, after) by {
        assert(entries.1.contains_key(i));
        let (stamp, _, view) = entries.1[i].1@;
        assert(before.hist().contains_timestamp(stamp));
        assert(stamp != write);
        assert(before.hist().get(stamp) == after.hist().get(stamp));
        before.get_timestamp_loc(after, view);
    };
}

/// Persistent registration log for immutable per-generation metadata.
pub(in crate::queues) type GenStored<E> = (Ticket, GhostVarAuth<(nat, E)>);
pub(in crate::queues) type GenLog<E> = (TicketNext, Map<int, GenStored<E>>);
pub(in crate::queues) type GenReceipt<E> = (Ticket, GhostVar<(nat, E)>);

pub(in crate::queues) open spec fn gen_issued<E>(receipt: GenReceipt<E>, log: TicketInstance) -> bool {
    &&& receipt.0.instance_id() == log.id()
    &&& receipt.0.element().1@ == receipt.1.id()
}

pub(in crate::queues) open spec fn gen_stored_at<E>(
    value: GenStored<E>, index: int, log: TicketInstance, table: Map<nat, E>,
) -> bool {
    let (generation, meta) = value.1@;
    &&& value.0.instance_id() == log.id() && value.0.element() == (index, Ghost(value.1.id()))
    &&& table.contains_key(generation) && table[generation] == meta
}

pub(in crate::queues) open spec fn gen_recorded<E>(
    entries: GenLog<E>, log: TicketInstance, table: Map<nat, E>,
) -> bool {
    &&& entries.0.instance_id() == log.id()
    &&& forall |i: int| log.first() <= i < entries.0.value() ==>
        #[trigger] entries.1.contains_key(i) && gen_stored_at(entries.1[i], i, log, table)
}

pub(in crate::queues) proof fn register_gen<E>(
    tracked entries: &mut GenLog<E>, tracked log: &TicketInstance,
    table: Map<nat, E>, generation: nat, meta: E,
) -> (tracked out: GenReceipt<E>)
    requires
        gen_recorded(*old(entries), *log, table),
        table.contains_key(generation), table[generation] == meta,
    ensures
        gen_recorded(*final(entries), *log, table),
        gen_issued(out, *log), out.1@ == (generation, meta),
{
    let i = entries.0.value();
    let tracked (auth, entry) = GhostVarAuth::new((generation, meta));
    let tracked ticket = log.append(i, Ghost(auth.id()), &mut entries.0);
    entries.1.tracked_insert(i, (ticket, auth));
    assert forall |j: int| log.first() <= j < entries.0.value() implies
        #[trigger] entries.1.contains_key(j) && gen_stored_at(entries.1[j], j, *log, table) by {
        if i != j { assert(old(entries).1.contains_key(j)); }
    };
    (ticket, entry)
}

pub(in crate::queues) proof fn authenticate_gen<E>(
    tracked entries: &GenLog<E>, tracked log: &TicketInstance,
    tracked receipt: &GenReceipt<E>, table: Map<nat, E>,
)
    requires gen_recorded(*entries, *log, table), gen_issued(*receipt, *log),
    ensures
        table.contains_key(receipt.1@.0),
        table[receipt.1@.0] == receipt.1@.1,
{
    let index = receipt.0.element().0;
    log.in_range(receipt.0.element(), &entries.0, &receipt.0);
    assert(entries.1.contains_key(index));
    let tracked stored = entries.1.tracked_borrow(index);
    log.agrees(receipt.0.element(), stored.0.element(), &receipt.0, &stored.0);
    stored.1.agree(&receipt.1);
}

pub(in crate::queues) proof fn preserve_gen<E>(
    entries: GenLog<E>, log: TicketInstance, prior: Map<nat, E>, generation: nat, meta: E,
)
    requires gen_recorded(entries, log, prior), !prior.contains_key(generation),
    ensures gen_recorded(entries, log, prior.insert(generation, meta)),
{
    let after = prior.insert(generation, meta);
    assert forall |i: int| log.first() <= i < entries.0.value() implies
        #[trigger] entries.1.contains_key(i) && gen_stored_at(entries.1[i], i, log, after) by {
        assert(entries.1.contains_key(i));
        let (g, m) = entries.1[i].1@;
        assert(prior.contains_key(g));
        assert(prior[g] == m);
        assert(g != generation);
        assert(after.contains_key(g));
        assert(after[g] == m);
    };
}

// Linear uniqueness registry for published logical slot positions across all generations.
tokenized_state_machine! { pub_slots {
    fields {
        /// Map from globally unique logical slot position (`>= 0`) to `(generation, mark_id)`.
        #[sharding(variable)]
        pub entries: Map<int, (nat, Loc)>,

        /// One linear uniqueness token per published logical slot position.
        #[sharding(set)]
        pub claimed: Set<int>,
    }

    #[invariant]
    pub fn inv(&self) -> bool {
        &&& self.entries.dom() =~= self.claimed
        &&& forall |p: int| #[trigger] self.entries.contains_key(p) ==> 0 <= p
    }

    init! {
        initialize() {
            init entries = Map::empty();
            init claimed = Set::empty();
        }
    }

    transition! {
        record(pos: int, generation: nat, mark_id: Loc) {
            require(0 <= pos);
            require(!pre.entries.contains_key(pos));
            update entries = pre.entries.insert(pos, (generation, mark_id));
            add claimed += set { pos };
        }
    }

    transition! {
        check_distinct(p1: int, p2: int) {
            remove claimed -= set { p1 };
            have claimed >= set { p2 };
            add claimed += set { p1 };
            assert(p1 != p2);
        }
    }

    property! {
        agrees(pos: int) {
            have claimed >= set { pos };
            assert(0 <= pos);
            assert(pre.entries.contains_key(pos));
        }
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self) {}

    #[inductive(record)]
    fn record_inductive(pre: Self, post: Self, pos: int, generation: nat, mark_id: Loc) {}

    #[inductive(check_distinct)]
    fn check_distinct_inductive(pre: Self, post: Self, p1: int, p2: int) {
        assert(post.claimed =~= pre.claimed);
    }
}}

pub(in crate::queues) type PubSlotsInstance = pub_slots::Instance;
pub(in crate::queues) type PubSlotsMap = pub_slots::entries;
pub(in crate::queues) type PubPosTok = pub_slots::claimed;

pub(in crate::queues) proof fn start_pub_slots() -> (tracked out: (PubSlotsInstance, PubSlotsMap))
    ensures
        out.1.instance_id() == out.0.id(),
        out.1.value() == Map::<int, (nat, Loc)>::empty(),
{
    let tracked (Tracked(inst), Tracked(entries), _) = pub_slots::Instance::initialize();
    (inst, entries)
}

/// Append-only authenticated publication log binding `(position, generation, mark_id, item, pub_view)` to `LiveState`.
pub(in crate::queues) type PubEntry<T> = (int, nat, Loc, T, ThreadView);
pub(in crate::queues) type PubStored<T> = (Ticket, GhostVarAuth<PubEntry<T>>);
pub(in crate::queues) type PubLog<T> = (TicketNext, Map<int, PubStored<T>>);
pub(in crate::queues) type PubReceipt<T> = (Ticket, GhostVar<PubEntry<T>>);

pub(in crate::queues) open spec fn pub_issued<T>(receipt: PubReceipt<T>, log: TicketInstance) -> bool {
    &&& receipt.0.instance_id() == log.id()
    &&& receipt.0.element().1@ == receipt.1.id()
}

pub(in crate::queues) open spec fn pub_stored_at<T>(
    value: PubStored<T>, index: int, log: TicketInstance, table: Map<int, (nat, Loc, T, ThreadView)>,
) -> bool {
    let (pos, generation, mark_id, item, pub_view) = value.1@;
    &&& value.0.instance_id() == log.id() && value.0.element() == (index, Ghost(value.1.id()))
    &&& 0 <= pos
    &&& table.contains_key(pos) && table[pos] == (generation, mark_id, item, pub_view)
}

pub(in crate::queues) open spec fn pub_recorded<T>(
    entries: PubLog<T>, log: TicketInstance, table: Map<int, (nat, Loc, T, ThreadView)>,
) -> bool {
    &&& entries.0.instance_id() == log.id()
    &&& forall |i: int| log.first() <= i < entries.0.value() ==>
        #[trigger] entries.1.contains_key(i) && pub_stored_at(entries.1[i], i, log, table)
}

pub(in crate::queues) proof fn register_pub<T>(
    tracked entries: &mut PubLog<T>, tracked log: &TicketInstance,
    table: Map<int, (nat, Loc, T, ThreadView)>, pos: int, generation: nat, mark_id: Loc, item: T,
    pub_view: ThreadView,
) -> (tracked out: PubReceipt<T>)
    requires
        pub_recorded(*old(entries), *log, table),
        0 <= pos,
        table.contains_key(pos),
        table[pos] == (generation, mark_id, item, pub_view),
    ensures
        pub_recorded(*final(entries), *log, table),
        pub_issued(out, *log),
        out.1@ == (pos, generation, mark_id, item, pub_view),
{
    let i = entries.0.value();
    let tracked (auth, entry) = GhostVarAuth::new((pos, generation, mark_id, item, pub_view));
    let tracked ticket = log.append(i, Ghost(auth.id()), &mut entries.0);
    entries.1.tracked_insert(i, (ticket, auth));
    assert forall |j: int| log.first() <= j < entries.0.value() implies
        #[trigger] entries.1.contains_key(j) && pub_stored_at(entries.1[j], j, *log, table) by {
        if i != j { assert(old(entries).1.contains_key(j)); }
    };
    (ticket, entry)
}

pub(in crate::queues) proof fn authenticate_pub<T>(
    tracked entries: &PubLog<T>, tracked log: &TicketInstance,
    tracked receipt: &PubReceipt<T>, table: Map<int, (nat, Loc, T, ThreadView)>,
)
    requires pub_recorded(*entries, *log, table), pub_issued(*receipt, *log),
    ensures
        0 <= receipt.1@.0,
        table.contains_key(receipt.1@.0),
        table[receipt.1@.0] == (receipt.1@.1, receipt.1@.2, receipt.1@.3, receipt.1@.4),
{
    let index = receipt.0.element().0;
    log.in_range(receipt.0.element(), &entries.0, &receipt.0);
    assert(entries.1.contains_key(index));
    let tracked stored = entries.1.tracked_borrow(index);
    log.agrees(receipt.0.element(), stored.0.element(), &receipt.0, &stored.0);
    stored.1.agree(&receipt.1);
}

pub(in crate::queues) proof fn preserve_pub<T>(
    entries: PubLog<T>, log: TicketInstance, prior: Map<int, (nat, Loc, T, ThreadView)>,
    pos: int, generation: nat, mark_id: Loc, item: T, pub_view: ThreadView,
)
    requires pub_recorded(entries, log, prior), !prior.contains_key(pos),
    ensures pub_recorded(entries, log, prior.insert(pos, (generation, mark_id, item, pub_view))),
{
    let after = prior.insert(pos, (generation, mark_id, item, pub_view));
    assert forall |i: int| log.first() <= i < entries.0.value() implies
        #[trigger] entries.1.contains_key(i) && pub_stored_at(entries.1[i], i, log, after) by {
        assert(entries.1.contains_key(i));
        let (p, g, m, it, pv) = entries.1[i].1@;
        assert(prior.contains_key(p));
        assert(p != pos);
        assert(after.contains_key(p));
        assert(after[p] == (g, m, it, pv));
    };
}

/// Authenticated call-start lower bound `(call_start_view, load_ts, 2 * first_pos)` for inter-call FIFO ordering.
pub(in crate::queues) type StartBoundEntry = (ThreadView, nat, int);
pub(in crate::queues) type StartBoundStored = (Ticket, GhostVarAuth<StartBoundEntry>);
pub(in crate::queues) type StartBoundLog = (TicketNext, Map<int, StartBoundStored>);
pub(in crate::queues) type StartBound = (Ticket, GhostVar<StartBoundEntry>);

pub(in crate::queues) open spec fn start_bound_issued(receipt: StartBound, log: TicketInstance) -> bool {
    &&& receipt.0.instance_id() == log.id()
    &&& receipt.0.element().1@ == receipt.1.id()
}

pub(in crate::queues) open spec fn start_bound_stored_at(
    value: StartBoundStored, index: int, log: TicketInstance,
    tail: AtomicPointsTo<i64>, positions: Map<nat, int>,
) -> bool {
    let (start_view, load_ts, pos) = value.1@;
    &&& value.0.instance_id() == log.id() && value.0.element() == (index, Ghost(value.1.id()))
    &&& tail.get_timestamp(start_view) matches Some(floor) && floor <= load_ts
    &&& tail.hist().contains_timestamp(load_ts)
    &&& positions.contains_key(load_ts)
    &&& positions[load_ts] == pos
    &&& tail.hist().value(load_ts) & RESIZING == 0
}

pub(in crate::queues) open spec fn start_bound_recorded(
    entries: StartBoundLog, log: TicketInstance,
    tail: AtomicPointsTo<i64>, positions: Map<nat, int>,
) -> bool {
    &&& entries.0.instance_id() == log.id()
    &&& forall |i: int| log.first() <= i < entries.0.value() ==>
        #[trigger] entries.1.contains_key(i) && start_bound_stored_at(entries.1[i], i, log, tail, positions)
}

pub(in crate::queues) proof fn register_start_bound(
    tracked entries: &mut StartBoundLog, tracked log: &TicketInstance,
    tail: AtomicPointsTo<i64>, positions: Map<nat, int>,
    start_view: ThreadView, load_ts: nat, pos: int,
) -> (tracked out: StartBound)
    requires
        start_bound_recorded(*old(entries), *log, tail, positions),
        tail.get_timestamp(start_view) matches Some(floor) && floor <= load_ts,
        tail.hist().contains_timestamp(load_ts),
        positions.contains_key(load_ts),
        positions[load_ts] == pos,
        tail.hist().value(load_ts) & RESIZING == 0,
    ensures
        start_bound_recorded(*final(entries), *log, tail, positions),
        start_bound_issued(out, *log),
        out.1@ == (start_view, load_ts, pos),
{
    let i = entries.0.value();
    let tracked (auth, entry) = GhostVarAuth::new((start_view, load_ts, pos));
    let tracked ticket = log.append(i, Ghost(auth.id()), &mut entries.0);
    entries.1.tracked_insert(i, (ticket, auth));
    assert forall |j: int| log.first() <= j < entries.0.value() implies
        #[trigger] entries.1.contains_key(j) && start_bound_stored_at(entries.1[j], j, *log, tail, positions) by {
        if i != j { assert(old(entries).1.contains_key(j)); }
    };
    (ticket, entry)
}

pub(in crate::queues) proof fn authenticate_start_bound(
    tracked entries: &StartBoundLog, tracked log: &TicketInstance,
    tracked receipt: &StartBound, tail: AtomicPointsTo<i64>, positions: Map<nat, int>,
)
    requires start_bound_recorded(*entries, *log, tail, positions), start_bound_issued(*receipt, *log),
    ensures
        tail.get_timestamp(receipt.1@.0) matches Some(floor) && floor <= receipt.1@.1,
        tail.hist().contains_timestamp(receipt.1@.1),
        positions.contains_key(receipt.1@.1),
        positions[receipt.1@.1] == receipt.1@.2,
        tail.hist().value(receipt.1@.1) & RESIZING == 0,
{
    let index = receipt.0.element().0;
    log.in_range(receipt.0.element(), &entries.0, &receipt.0);
    assert(entries.1.contains_key(index));
    let tracked stored = entries.1.tracked_borrow(index);
    log.agrees(receipt.0.element(), stored.0.element(), &receipt.0, &stored.0);
    stored.1.agree(&receipt.1);
}

pub(in crate::queues) proof fn preserve_start_bound(
    entries: StartBoundLog, log: TicketInstance,
    before: AtomicPointsTo<i64>, prior: Map<nat, int>,
    after: AtomicPointsTo<i64>, current: Map<nat, int>,
    stored: i64, write: nat, message: ThreadView, position: int,
)
    requires
        start_bound_recorded(entries, log, before, prior),
        store_insert_history(before, after, stored, write, message),
        current == prior.insert(write, position),
    ensures start_bound_recorded(entries, log, after, current),
{
    assert forall |i: int| log.first() <= i < entries.0.value() implies
        #[trigger] entries.1.contains_key(i) && start_bound_stored_at(entries.1[i], i, log, after, current) by {
        assert(entries.1.contains_key(i));
        let (sv, ts, _) = entries.1[i].1@;
        assert(before.hist().contains_timestamp(ts));
        assert(ts != write);
        assert(before.hist().get(ts) == after.hist().get(ts));
        before.get_timestamp_loc(after, sv);
    };
}

} // verus!

mod pub_slots_tokens {
    use super::pub_slots;

    euhedral_weak_memory::objective_tokens!(pub_slots {
        Instance,
        entries,
        claimed
    });
}
