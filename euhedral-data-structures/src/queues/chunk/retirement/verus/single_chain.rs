// verus: proven
//! Recover the consumer's remaining single-producer chain in physical order.

use super::super::sealed::SlotRetirement;
use super::generation::ChainWord;
use super::single::{Front, SingleFinal, accepts, front_valid};
use crate::queues::chunk::front_selection::{FrontWord, Marker};
use crate::queues::chunk::raw_owner::ChunkLease;
use crate::queues::chunk::spsc_ops_types::SpscTicketInstance;
use crate::queues::chunk::successor::verus::{LinkPublicationParts, StagedShare};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::consumer_claim::teardown::FreeRoles;
use crate::queues::core::assembly::HeadChunkPointsTo;
use crate::queues::core::assembly::growing_protocol::consumer_cursor::withdraw_consumer;
use crate::queues::core::assembly::growing_protocol::cursor::{ProducerCursor, withdraw_producer};
use crate::queues::core::assembly::growing_protocol::{
    GrowingHandoffExtra, GrowingSpscProtocol, entry_marker_namespace, growing_handoff_entry_valid,
};
use crate::queues::core::{ConsumerState, Core};
use crate::queues::verus::bounded_physical::{FrontClaim, PhysicalReader};
use crate::queues::verus::growing_physical::life::Life;
use crate::queues::verus::growing_physical::loan::{self, Released};
use crate::queues::verus::growing_spsc::cleanup::{
    self, finishable, idle, limit, marker_right, parked,
};
use crate::queues::verus::growing_spsc::handoff::open_handoff_table;
use crate::queues::verus::growing_spsc::{
    GrowingLifeEntry, GrowingSpscKey, GrowingSpscParts, growing_life_valid, handoff_meta_matches,
    life_of,
};
use crate::queues::verus::producer_writer::WriterState;
use crate::queues::verus::publication_registry::{
    EnqueuedPublication, StoredPublication, stored_agrees_with,
};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use std::ptr;
use vstd::prelude::*;
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

type Key<S> = GrowingSpscKey<<S as FrontWord>::Record, Marker<S>>;
type Ledger<S> = GrowingSpscParts<
    <S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>,
>;
type Generation<S> = GrowingLifeEntry<
    <S as FrontWord>::Record, <S as FrontWord>::Vacancy, Marker<S>,
>;
type Link<T, S> = (
    (GrowingHandoffExtra<T, S>, LinkPublicationParts<Chunk<T, S>, Marker<S>>),
    Released<Frac<ChunkLease<T, S>>>,
);
type Half<T, S> = Frac<ChunkLease<T, S>>;
type Packet<S> = (<S as SlotRetirement>::Terminal, ViewSeen);
pub(in crate::queues) type Suffix<T, S> = (Map<int, ChainWord<T, S>>, Map<int, Packet<S>>, ViewSeen);
pub(in crate::queues) type Offer<S> = EnqueuedPublication<<S as FrontWord>::Record, Marker<S>>;

spec fn holds<T, S: SlotStorage<T>>(
    key: Key<S>, parts: Ledger<S>, g: nat, half: Half<T, S>, seen: ThreadView,
) -> bool {
    let lease = half.resource();
    let slots = lease.chunk_value().slot_values();
    &&& half.id() == parts.lives[g].1.0@.1
    &&& half.frac() == (1 as real) / (2 as real)
    &&& lease.binds(lease.pointer())
    &&& lease.chunk_value().terminal_empty()
    &&& slots.len() == key.slots
    &&& accepts(slots, life_of(parts, g))
    &&& seen.contains(lease.initialized_at())
}

spec fn linked<T, S: SlotStorage<T>>(
    key: Key<S>, parts: Ledger<S>, g: nat, link: Link<T, S>,
) -> bool {
    let ((extra, record), released) = link;
    (growing_handoff_entry_valid::<T, S>(key.head, key.slots, entry_marker_namespace()))(
        g, parts.handoff_meta@[g], extra, record, released,
    )
}

spec fn targets<T, S: SlotStorage<T>>(
    word: ChainWord<T, S>, target: *mut Chunk<T, S>, seen: ThreadView,
) -> bool {
    let (lease, point, stamp) = word;
    &&& point.loc() == lease.chunk_value().successor_location()
    &&& point.hist().is_max_timestamp(stamp@)
    &&& point.hist().value(stamp@) == target
    &&& point.get_timestamp(seen) matches Some(t) && stamp@ <= t
}

spec fn current<T, S: SlotStorage<T>>(
    parts: Ledger<S>, writer: ProducerCursor<T, S>, seen: ThreadView,
) -> bool {
    let g = parts.writer_meta@.generation;
    let active = writer.share.resource();
    &&& writer.share.id() == parts.lives[g].1.0@.1
    &&& writer.share.frac() == (1 as real) / (2 as real)
    &&& targets((active, writer.next_word, Ghost(writer.next_stamp)), ptr::null_mut::<Chunk<T, S>>(), seen)
}

/// Before crossing a committed link, the writer's old half lives in
/// the handoff. The same handoff supplies the next reader half.
#[verifier::spinoff_prover]
proof fn join_predecessor<T, S: SingleFinal<T>>(
    key: Key<S>, parts: Ledger<S>, g: nat, tracked mut reader: Half<T, S>,
    tracked link: Link<T, S>, tracked seen: ViewSeen,
) -> (tracked out: (ChainWord<T, S>, S::Vacancy, Half<T, S>, SpscTicketInstance))
    requires
        idle(key, parts, seen@),
        parts.reader_meta@.generation <= g < parts.writer_meta@.generation,
        holds(key, parts, g, reader, seen@), linked(key, parts, g, link),
    ensures
        out.0.0 == reader.resource(),
        targets(out.0, out.2.resource().pointer(), seen@),
        marker_right(life_of(parts, g), Some(out.1), seen@),
        holds(key, parts, (g + 1) as nat, out.2, seen@),
        out.3 == parts.lives[(g + 1) as nat].1.0@.0,
{
    finishable(key, parts, g, seen@);
    let n = (g + 1) as nat;
    let meta = parts.handoff_meta@[g];
    assert(handoff_meta_matches(key, parts, g, meta));
    assert(growing_life_valid(key, parts, g));
    assert(growing_life_valid(key, parts, n));
    let tracked ((extra, _record), released) = link;
    let tracked ((stage, point), ((_, vacancy), wrapped)) = extra;
    let tracked staged = StagedShare::<T, S>::unpack(stage);
    let stored = staged.write().cell.stored_at();
    let stamp = staged.write().cell.stamp();
    ThreadView::contains_trans(seen@, meta.link_view, released.0.thread_view());
    ThreadView::contains_trans(seen@, meta.link_view, stored);
    ThreadView::contains_trans(seen@, meta.link_view, wrapped.thread_view());
    ThreadView::contains_trans(seen@, meta.link_view, staged.custody().resource().initialized_at());
    let tracked (_, (_, instance)) = wrapped.into_inner(seen);
    let tracked writer = loan::receive(released, seen);
    reader.combine(writer);
    let tracked (lease, _) = reader.take_resource();
    let tracked next = staged.into_share(point, seen);
    point.get_timestamp_monotonic(seen@, stored);
    let life = life_of(parts, g);
    let i = life.key.index(meta.position);
    assert((life.key.vacant)(i, vacancy, meta.link_view));
    assert((life.key.vacant)(i, vacancy, seen@));
    assert(accepts(next.resource().chunk_value().slot_values(), life_of(parts, n)));
    ((lease, point, Ghost(stamp)), vacancy, next, instance)
}

type Pending<S> = Map<int, StoredPublication<<S as FrontWord>::Record, Marker<S>>>;

spec fn format<T, S: SlotStorage<T>>(key: Key<S>) -> bool {
    &&& key.vacancy == S::link_vacancy()
    &&& key.link == S::spsc_link_word()
    &&& key.payload == S::spsc_payload_word()
    &&& key.claim_history == S::spsc_claim_history()
    &&& key.same_item == S::spsc_same_item()
    &&& key.registry.is_some()
}

spec fn ready_chunk<T, S: SingleFinal<T>>(
    lease: ChunkLease<T, S>, packet: Packet<S>, start: int, end: int,
    offer: Option<&Offer<S>>,
) -> bool {
    let chunk = lease.chunk_value();
    let items = S::items(packet.0);
    &&& lease.binds(lease.pointer())
    &&& chunk.terminal_empty()
    &&& chunk.slot_values().len() <= usize::MAX
    &&& S::suffix(chunk.slot_values(), packet.0, 0, packet.1@)
    &&& forall |t: int| #[trigger] items.contains_key(t) <==> start <= t < end
    &&& offer matches Some(o) ==> items.contains_key(o.record().ticket) ==>
        items[o.record().ticket] == S::item(o.record().payload)
}

/// Carry an arbitrary successful offer through the parked or stored path.
/// A transfer refusal may have published a new record for the same ticket.
#[verifier::spinoff_prover]
proof fn prepare_packet<T, S: SingleFinal<T>>(
    key: Key<S>, parts: Ledger<S>, g: nat, owner: Half<T, S>,
    tracked instance: SpscTicketInstance, tracked generation: Generation<S>, tracked vacancy: Option<S::Vacancy>,
    tracked front: Option<Front<S>>, claim: Option<(int, FrontClaim)>,
    tracked pending: &Pending<S>, tracked offer: Option<&Offer<S>>, tracked seen: ViewSeen,
) -> (tracked out: Packet<S>)
    requires
        idle(key, parts, seen@), format::<T, S>(key),
        parts.reader_meta@.generation <= g <= parts.writer_meta@.generation,
        holds(key, parts, g, owner, seen@),
        instance == parts.lives[g].1.0@.0,
        generation == parts.lives[g], *pending == parts.journal.1,
        marker_right(life_of(parts, g), vacancy, seen@),
        front_valid(owner.resource().chunk_value().slot_values(), life_of(parts, g), front, claim, key.registry.unwrap(), seen@),
        offer matches Some(o) ==> Some(o.registry()) == key.registry,
    ensures
        out.1@.contains(seen@),
        ready_chunk(owner.resource(), out, life_of(parts, g).consumed, limit(life_of(parts, g)), offer),
{
    finishable(key, parts, g, seen@);
    assert(growing_life_valid(key, parts, g));
    let slots = owner.resource().chunk_value().slot_values();
    let tracked life = Life::unpack(generation.0, instance);
    assert(life == life_of(parts, g));
    if let Some(o) = offer {
        let t = o.record().ticket;
        if life.consumed <= t < limit(life) {
            assert(life.live(t));
            assert(life.marks.contains_key(t));
            if parked(life) == Some(t) {
                let tracked e = front.tracked_borrow();
                S::spsc_parked_front_facts(slots, key.registry.unwrap(), claim.unwrap().1, seen@, *e);
                e.claim.agrees_with(o);
                assert(e.ticket == t);
            } else {
                assert(life.state(t) is Published);
                assert(life.records.contains_key(t));
                assert(parts.journal.1.contains_key(t));
                stored_agrees_with(pending.tracked_borrow(t), o);
                S::spsc_same_item_eq(o.record().payload, life.records[t].unwrap());
                assert(S::item(o.record().payload) == S::item(life.records[t].unwrap()));
            }
        }
    }
    S::finish_single(slots, life, vacancy, front, claim, key.registry.unwrap(), seen@, seen)
}

spec fn count<S: FrontWord>(parts: Ledger<S>) -> int {
    parts.writer_meta@.generation - parts.reader_meta@.generation + 1
}

spec fn offset<S: FrontWord>(parts: Ledger<S>, g: nat) -> int {
    g - parts.reader_meta@.generation
}

spec fn generation<S: FrontWord>(parts: Ledger<S>, i: int) -> nat {
    (parts.reader_meta@.generation + i) as nat
}

spec fn suffix_ready<T, S: SingleFinal<T>>(
    parts: Ledger<S>, first: nat, suffix: Suffix<T, S>, seen: ThreadView,
    offer: Option<&Offer<S>>,
) -> bool {
    let (words, packets, view) = suffix;
    let index = offset::<S>(parts, first);
    let end = count::<S>(parts);
    &&& 0 <= index < end
    &&& view@.contains(seen)
    &&& forall |i: int| #[trigger] words.contains_key(i) <==> index <= i < end
    &&& packets.dom() == words.dom()
    &&& forall |i: int| index <= i < end ==> {
        let packet = #[trigger] packets[i];
        let word = words[i];
        let life = life_of(parts, generation::<S>(parts, i));
        let next = if i + 1 < end { words[i + 1].0.pointer() } else { ptr::null_mut::<Chunk<T, S>>() };
        &&& ready_chunk(word.0, packet, life.consumed, limit(life), offer)
        &&& seen.contains(word.0.initialized_at())
        &&& view@.contains(packet.1@)
        &&& targets(word, next, seen)
    }
}

/// Each recursive step removes one generation and, except at the end,
/// the handoff that points into the next one.
#[verifier::spinoff_prover]
proof fn gather<T, S: SingleFinal<T>>(
    key: Key<S>, parts: Ledger<S>, g: nat, tracked mut reader: Half<T, S>,
    tracked instance: SpscTicketInstance, tracked writer: ProducerCursor<T, S>,
    tracked mut lives: Map<nat, Generation<S>>, tracked mut table: Map<nat, Link<T, S>>,
    tracked front: Option<Front<S>>, claim: Option<(int, FrontClaim)>,
    tracked pending: &Pending<S>, tracked offer: Option<&Offer<S>>, tracked seen: ViewSeen,
) -> (tracked out: Suffix<T, S>)
    requires
        idle(key, parts, seen@), format::<T, S>(key),
        parts.reader_meta@.generation <= g <= parts.writer_meta@.generation,
        instance == parts.lives[g].1.0@.0,
        holds(key, parts, g, reader, seen@), current(parts, writer, seen@),
        forall |j: nat| g <= j <= parts.writer_meta@.generation ==>
            #[trigger] lives.contains_key(j) && lives[j] == parts.lives[j],
        forall |j: nat| g <= j < parts.writer_meta@.generation ==>
            #[trigger] table.contains_key(j) && linked(key, parts, j, table[j]),
        front_valid(reader.resource().chunk_value().slot_values(), life_of(parts, g), front, claim, key.registry.unwrap(), seen@),
        *pending == parts.journal.1,
        offer matches Some(o) ==> Some(o.registry()) == key.registry,
    ensures
        suffix_ready(parts, g, out, seen@, offer),
        out.0[offset::<S>(parts, g)].0 == reader.resource(),
    decreases parts.writer_meta@.generation - g,
{
    let ghost index = offset::<S>(parts, g);
    let ghost end = count::<S>(parts);
    let ghost origin = reader;
    assert(lives.contains_key(g));
    assert(lives[g] == parts.lives[g]);
    let tracked generation_entry = lives.tracked_remove(g);
    let tracked mut words;
    let tracked mut packets;
    let tracked word;
    let tracked vacancy;
    let tracked prior;
    if g < parts.writer_meta@.generation {
        assert(table.contains_key(g));
        assert(linked(key, parts, g, table[g]));
        let tracked link = table.tracked_remove(g);
        let tracked (here, empty, next, successor) = join_predecessor(key, parts, g, reader, link, seen);
        let n = (g + 1) as nat;
        finishable(key, parts, n, seen@);
        let tracked rest = gather(key, parts, n, next, successor, writer, lives, table, None, None, pending, offer, seen);
        words = rest.0;
        packets = rest.1;
        prior = rest.2;
        word = here;
        vacancy = Some(empty);
        assert(targets(word, words[index + 1].0.pointer(), seen@));
    } else {
        reader.combine(writer.share);
        let tracked (lease, _) = reader.take_resource();
        word = (lease, writer.next_word, Ghost(writer.next_stamp));
        finishable(key, parts, g, seen@);
        words = Map::tracked_empty();
        packets = Map::tracked_empty();
        vacancy = None;
        prior = seen;
        assert(targets(word, ptr::null_mut::<Chunk<T, S>>(), seen@));
    }
    let tracked packet = prepare_packet(
        key, parts, g, origin, instance, generation_entry, vacancy, front, claim, pending, offer, seen,
    );
    let tracked combined = prior.join(packet.1);
    let ghost old_packets = packets;
    let ghost old_words = words;
    packets.tracked_insert(index, packet);
    words.tracked_insert(index, word);
    assert(packets.dom() =~= words.dom());
    assert forall |i: int| index <= i < end implies {
        let p = #[trigger] packets[i];
        let w = words[i];
        let life = life_of(parts, generation::<S>(parts, i));
        let next = if i + 1 < end { words[i + 1].0.pointer() } else { ptr::null_mut::<Chunk<T, S>>() };
        &&& ready_chunk(w.0, p, life.consumed, limit(life), offer)
        &&& seen@.contains(w.0.initialized_at())
        &&& combined@.contains(p.1@)
        &&& targets(w, next, seen@)
    } by {
        if i + 1 < end {
            assert(words[i + 1] == old_words[i + 1]);
        }
        if index == i {
            assert(generation::<S>(parts, i) == g);
        } else {
            assert(packets[i] == old_packets[i]);
            assert(words[i] == old_words[i]);
            ThreadView::contains_trans(combined@, prior@, packets[i].1@);
        }
    };
    ThreadView::contains_trans(combined@, packet.1@, seen@);
    (words, packets, combined)
}


/// Cover the exact interval between the returned reader and writer.
/// The optional receipt names any offer on this instance. Its result
/// follows by ticket even if other tickets carry an equal payload.
pub(in crate::queues) open spec fn exact_unread<T, S: SingleFinal<T>>(
    first: int, end: int, n: int, packets: Map<int, Packet<S>>, offer: Option<&Offer<S>>,
) -> bool {
    &&& 0 <= first <= end
    &&& forall |p: int| #[trigger] in_range(first, p, end) ==> exists |i: int| 0 <= i < n && #[trigger] S::items(packets[i].0).contains_key(p)
    &&& forall |i: int, p: int| 0 <= i < n && #[trigger] S::items(packets[i].0).contains_key(p) ==> {
        &&& first <= p < end
        &&& forall |j: int| 0 <= j < n && #[trigger] S::items(packets[j].0).contains_key(p) ==> i == j
        &&& offer matches Some(o) ==> o.record().ticket == p ==> S::items(packets[i].0)[p] == S::item(o.record().payload)
    }
}

pub(in crate::queues) open spec fn in_range(first: int, p: int, end: int) -> bool {
    first <= p < end
}

#[verifier::spinoff_prover]
proof fn cover_unread<T, S: SingleFinal<T>>(
    key: Key<S>, parts: Ledger<S>, suffix: Suffix<T, S>, seen: ThreadView, offer: Option<&Offer<S>>,
)
    requires idle(key, parts, seen), suffix_ready(parts, parts.reader_meta@.generation, suffix, seen, offer),
    ensures exact_unread::<T, S>(parts.reader@.published, parts.writer@.end, count::<S>(parts), suffix.1, offer),
{
    let first = parts.reader@.published;
    let end = parts.writer@.end;
    let n = count::<S>(parts);
    let packets = suffix.1;
    let r = parts.reader_meta@.generation;
    finishable(key, parts, r, seen);
    cleanup::bounds(key, parts, r, seen);
    assert forall |p: int| #[trigger] in_range(first, p, end) implies {
        exists |i: int| 0 <= i < n && #[trigger] S::items(packets[i].0).contains_key(p)
    } by {
        let g = cleanup::owner(key, parts, r, p, seen);
        let i = offset::<S>(parts, g);
        assert(generation::<S>(parts, i) == g);
        assert(S::items(packets[i].0).contains_key(p));
    };
    assert forall |i: int, p: int| 0 <= i < n && #[trigger] S::items(packets[i].0).contains_key(p) implies {
        &&& first <= p < end
        &&& forall |j: int| 0 <= j < n && #[trigger] S::items(packets[j].0).contains_key(p) ==> i == j
        &&& offer matches Some(o) ==> o.record().ticket == p ==> S::items(packets[i].0)[p] == S::item(o.record().payload)
    } by {
        let g = generation::<S>(parts, i);
        cleanup::bounds(key, parts, g, seen);
        assert(life_of(parts, g).consumed <= p < limit(life_of(parts, g)));
        assert forall |j: int| 0 <= j < n && #[trigger] S::items(packets[j].0).contains_key(p) implies i == j by {
            let h = generation::<S>(parts, j);
            assert(life_of(parts, h).consumed <= p < limit(life_of(parts, h)));
            if i < j {
                cleanup::ordered(key, parts, g, h, seen);
            } else if j < i {
                cleanup::ordered(key, parts, h, g, seen);
            }
        };
    };
}

pub(in crate::queues) open spec fn prepared<T, S: SingleFinal<T>>(
    order: Seq<*mut Chunk<T, S>>, suffix: Suffix<T, S>, seen: ThreadView,
    first: int, end: int, offer: Option<&Offer<S>>,
) -> bool {
    let (words, packets, view) = suffix;
    &&& 0 < order.len()
    &&& view@.contains(seen)
    &&& ConsumerState::<Chunk<T, S>>::remaining_chain(order, 0, words, view@)
    &&& packets.dom() == words.dom()
    &&& forall |i: int| 0 <= i < order.len() ==> {
        let recovered = #[trigger] words[i].0.chunk_value();
        &&& recovered.terminal_empty()
        &&& recovered.slot_values().len() <= usize::MAX
        &&& view@.contains(packets[i].1@)
        &&& S::suffix(recovered.slot_values(), packets[i].0, 0, packets[i].1@)
    }
    &&& exact_unread::<T, S>(first, end, order.len() as int, packets, offer)
}

/// The owner can follow these links using Relaxed loads. Each link's
/// latest stamp was already visible when both idle roles came back.
#[verifier::spinoff_prover]
proof fn materialize<T, S: SingleFinal<T>>(
    key: Key<S>, parts: Ledger<S>, suffix: Suffix<T, S>, seen: ThreadView, offer: Option<&Offer<S>>,
) -> (order: Seq<*mut Chunk<T, S>>)
    requires idle(key, parts, seen), suffix_ready(parts, parts.reader_meta@.generation, suffix, seen, offer),
    ensures
        prepared(order, suffix, seen, parts.reader@.published, parts.writer@.end, offer),
        order[0] == suffix.0[0].0.pointer(),
        order.len() == 1 ==> parts.writer@.end - parts.reader@.published <= key.slots,
        parts.reader@.front_parked ==> S::items(suffix.1[0].0).contains_key(parts.reader@.published),
        forall |p: int| #[trigger] S::items(suffix.1[0].0).contains_key(p) ==>
            p - parts.reader@.published < key.slots,
{
    cover_unread(key, parts, suffix, seen, offer);
    let (words, packets, view) = suffix;
    let g = parts.reader_meta@.generation;
    finishable(key, parts, g, seen);
    assert(growing_life_valid(key, parts, g));
    let life = life_of(parts, g);
    assert(life.end - life.consumed <= life.key.slots());
    assert(ready_chunk(words[0].0, packets[0], life.consumed, limit(life), offer));
    if parts.reader@.front_parked {
        assert(life.hold() is Loaned);
        assert(life.live(life.consumed));
        assert(life.frozen != Some(life.consumed));
        assert(S::items(packets[0].0).contains_key(life.consumed));
    }
    let order = Seq::new(count::<S>(parts) as nat, |i: int| words[i].0.pointer());
    assert forall |i: int| 0 <= i < order.len() implies {
        let (lease, next, stamp) = #[trigger] words[i];
        &&& lease.binds(order[i])
        &&& view@.contains(lease.initialized_at())
        &&& next.loc() == lease.chunk_value().successor_location()
        &&& next.hist().is_max_timestamp(stamp@)
        &&& next.hist().value(stamp@) == ConsumerState::<Chunk<T, S>>::cursor_at(order, i + 1)
        &&& next.get_timestamp(view@) matches Some(t) && stamp@ <= t
    } by {
        let (lease, next, stamp) = words[i];
        let life = life_of(parts, generation::<S>(parts, i));
        assert(ready_chunk(lease, packets[i], life.consumed, limit(life), offer));
        ThreadView::contains_trans(view@, seen, lease.initialized_at());
        if i + 1 < order.len() {
            assert(order[i + 1] == words[i + 1].0.pointer());
        }
        next.get_timestamp_monotonic(view@, seen);
    };
    assert forall |i: int| 0 <= i < order.len() implies {
        let recovered = #[trigger] words[i].0.chunk_value();
        &&& recovered.terminal_empty()
        &&& recovered.slot_values().len() <= usize::MAX
        &&& view@.contains(packets[i].1@)
        &&& S::suffix(recovered.slot_values(), packets[i].0, 0, packets[i].1@)
    } by {
        let life = life_of(parts, generation::<S>(parts, i));
        assert(ready_chunk(words[i].0, packets[i], life.consumed, limit(life), offer));
    };
    order
}

#[verifier::spinoff_prover]
pub(in crate::queues) proof fn withdraw_active<T, S: SingleFinal<T>>(
    core: &Core<T, S>, tracked proto: GrowingSpscProtocol<T, S>,
    tracked w: WriterState, tracked r: PhysicalReader, tracked seen: ViewSeen,
    tracked offer: Option<&Offer<S>>,
) -> (tracked out: (HeadChunkPointsTo<*mut Chunk<T, S>>, Suffix<T, S>, Ghost<Seq<*mut Chunk<T, S>>>))
    requires
        proto.matches_core(core),
        w.valid(), w.writer().id() == proto.writer_id, seen@.contains(w.required_view()),
        r.id() == proto.reader_id, r@.at_published_head(), seen@.contains(r@.seen),
        offer matches Some(o) ==> o.registry() == proto.registry.id(),
    ensures
        out.0.id() == core.head_chunk_id(),
        *out.0.value() == out.2@[0],
        prepared(out.2@, out.1, seen@, r@.published, w.writer()@.end, offer),
        out.2@.len() == 1 ==> w.writer()@.end - r@.published <= proto.slots,
        r@.front_parked ==> S::items(out.1.1[0].0).contains_key(r@.published),
        forall |p: int| #[trigger] S::items(out.1.1[0].0).contains_key(p) ==> p - r@.published < proto.slots,
    opens_invariants [
        proto.shared.namespace(), proto.consumer_park.namespace(),
        proto.cursor_park.namespace(), proto.handoff.namespace(),
    ]
{
    let key = proto.shared.growing_key();
    let tracked state = proto.shared.into_growing();
    let base = w.writer()@.seen.join(w.startup());
    if w.cursor_park().is_some() {
        ThreadView::contains_trans(w.required_view(), base, w.writer()@.seen);
    }
    ThreadView::contains_trans(seen@, w.required_view(), w.writer()@.seen);
    state.writer.agree(w.borrow_writer());
    state.reader.agree(&r);
    assert(idle(key, state, seen@));
    let tracked (_, _, token) = w.into_parts_with_cursor();
    ThreadView::contains_trans(seen@, w.required_view(), token.unwrap()@.unwrap().0);
    let tracked writer = withdraw_producer(proto.cursor_park, token.tracked_unwrap(), seen);
    let ghost parts = state;
    let pv = parts.consumer_park_token@.unwrap().0;
    let claim = parts.consumer_park_token@.unwrap().1;
    ThreadView::contains_trans(seen@, r@.seen, pv);
    let tracked (cursor, front) = withdraw_consumer(proto.consumer_park, state.consumer_park_token, seen);
    state.writer_meta.agree(&writer.wmeta);
    state.reader_meta.agree(&cursor.rmeta);
    let g = parts.reader_meta@.generation;
    let end = parts.writer_meta@.generation;
    assert(growing_life_valid(key, parts, g));
    writer.next_word.get_timestamp_monotonic(seen@, writer.seen);
    assert(current(parts, writer, seen@));
    let slots = cursor.share.resource().chunk_value().slot_values();
    ThreadView::contains_trans(seen@, cursor.seen, cursor.share.resource().initialized_at());
    assert(holds(key, parts, g, cursor.share, seen@));
    assert(front_valid(slots, life_of(parts, g), front, claim, key.registry.unwrap(), seen@));
    let tracked (auth, table) = open_handoff_table(proto.handoff.constant(), proto.handoff.into_inner());
    auth.agree(&state.handoff_meta);
    assert forall |j: nat| g <= j < end implies
        #[trigger] table.contains_key(j) && linked(key, parts, j, table[j]) by {
        assert(parts.handoff_meta@.contains_key(j));
    };
    let tracked suffix = gather(
        key, parts, g, cursor.share, cursor.instance, writer, state.lives, table, front, claim, &state.journal.1, offer, seen,
    );
    let order = materialize(key, parts, suffix, seen@, offer);
    (cursor.head_chunk, suffix, Ghost(order))
}

/// Both free flags must belong to this protocol. A unified peek can
/// leave a borrowed front with the cursor while the reader flag is free.
pub(in crate::queues) open spec fn returned<T, S: SlotStorage<T>>(
    proto: GrowingSpscProtocol<T, S>, producer: FreeRoles, consumer: FreeRoles,
    seen: ThreadView, offer: Option<&Offer<S>>,
) -> bool {
    &&& !producer.locked() && producer.holds_writer_role() && producer.visible_in(seen)
    &&& producer.writer_id() == proto.writer_id
    &&& !consumer.locked() && consumer.holds_reader_role() && consumer.visible_in(seen)
    &&& consumer.reader_unparked()
    &&& consumer.reader_id() == proto.reader_id
    &&& offer matches Some(o) ==> o.registry() == proto.registry.id()
}

#[verifier::spinoff_prover]
pub(in crate::queues) proof fn withdraw_chain<T, S: SingleFinal<T>>(
    core: &Core<T, S>, tracked proto: GrowingSpscProtocol<T, S>,
    tracked producer: FreeRoles, tracked consumer: FreeRoles, tracked seen: ViewSeen,
    tracked offer: Option<&Offer<S>>,
) -> (tracked out: (HeadChunkPointsTo<*mut Chunk<T, S>>, Suffix<T, S>, Ghost<Seq<*mut Chunk<T, S>>>))
    requires
        proto.matches_core(core), returned(proto, producer, consumer, seen@, offer),
    ensures
        out.0.id() == core.head_chunk_id(),
        *out.0.value() == out.2@[0],
        prepared(out.2@, out.1, seen@, consumer.first(), producer.writer_end(), offer),
    opens_invariants [
        proto.shared.namespace(), proto.consumer_park.namespace(),
        proto.cursor_park.namespace(), proto.handoff.namespace(),
    ]
{
    let tracked w = producer.into_writer_state(seen);
    let tracked r = consumer.into_reader(seen);
    withdraw_active(core, proto, w, r, seen, offer)
}

} // verus!
