// verus: proven
//! Reunite live allocation and per-ticket permissions in successor order.

use super::super::sealed::SlotRetirement;
use super::generation::{
    ChainWord, FinalSlot, complete_entry, entry, final_access, finish_generation, next_generation,
    share_ready, tip,
};
use crate::queues::chunk::{Chunk, SlotStorage};
use crate::queues::core::ConsumerState;
use crate::queues::core::assembly::HeadChunkPointsTo;
use crate::queues::sp_access::verus::multi_producer::live::{
    ConsumerCursor, GenEntryParts, LiveKey, LiveLease, LiveState, all_gen_fixed_map,
    gen_entry_valid, gen_entry_valid_fields, gen_frozen, gen_intervals_valid, live_inv, pub_valid,
};
use crate::queues::sp_access::verus::multi_producer::observations;
use crate::queues::verus::growing_physical::life::Life;
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use group_view_history;

pub(in crate::queues) type Suffix<T, S> = (
    Map<int, ChainWord<T, S>>, Map<int, (<S as SlotRetirement>::Terminal, ViewSeen)>,
    Ghost<Map<int, nat>>, Ghost<int>,
);

/// Absolute chain indices are independent of the generation numbers.
/// The physical LINK in one generation names the next retained allocation.
pub(in crate::queues) open spec fn collected<T, S: FinalSlot<T>>(
    state: LiveState<T, S>, first: nat, index: int, suffix: Suffix<T, S>, seen: ThreadView,
) -> bool {
    let (words, packets, generations, end) = suffix;
    &&& 0 <= index < end@
    &&& generations@[index] == first
    &&& forall |i: int| #[trigger] words.contains_key(i) <==> index <= i < end@
    &&& packets.dom() == words.dom()
    &&& generations@.dom() == words.dom()
    &&& forall |i: int| index <= i < end@ ==> {
        let g = generations@[i];
        &&& first <= g
        &&& state.generations.contains_key(g)
        &&& complete_entry(state, g, (words[i], (#[trigger] packets[i]).0, Ghost(next_generation(state, g))), seen)
        &&& packets[i].1@ == seen
        &&& next_generation(state, g) == if i + 1 < end@ { Some(generations@[i + 1]) } else { None }
    }
    &&& forall |i: int, j: int| index <= i < j < end@ ==>
        #[trigger] generations@[i] < #[trigger] generations@[j]
    &&& forall |g: nat| #[trigger] state.generations.contains_key(g) && first <= g ==>
        exists |i: int| index <= i < end@ && #[trigger] generations@[i] == g
}

#[verifier::spinoff_prover]
proof fn last_generation<T, S: SlotStorage<T>>(key: LiveKey<T, S>, state: LiveState<T, S>)
    requires live_inv(key, state),
    ensures forall |j: nat| #[trigger] state.generations.contains_key(j) ==> j <= tip(state),
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    assert forall |j: nat| #[trigger] state.generations.contains_key(j) implies j <= tip(state) by {
        assert(gen_entry_valid(key, state, j));
    };
}

#[verifier::spinoff_prover]
proof fn gather<T, S: FinalSlot<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, index: int,
    tracked mut remaining: Map<nat, GenEntryParts<T, S>>,
    tracked current: Option<Frac<LiveLease<T, S>>>, tracked seen: ViewSeen,
) -> (tracked suffix: Suffix<T, S>)
    requires
        final_access(key, state, seen@), 0 <= index,
        state.generations.contains_key(g), state.consumer_auth@.gen_stamp <= g,
        share_ready(state, g, current),
        forall |j: nat| #[trigger] state.generations.contains_key(j) && g <= j ==>
            remaining.contains_key(j) && remaining[j] == state.generations[j],
    ensures collected(state, g, index, suffix, seen@),
    decreases tip(state) - g,
{
    last_generation(key, state);
    assert(g <= tip(state));
    let tracked parts = remaining.tracked_remove(g);
    let tracked (word, packet, next) = finish_generation(key, state, g, parts, current, seen);
    let tracked mut words;
    let tracked mut packets;
    let ghost mut generations;
    let ghost end;
    if let Some(n) = next@ {
        assert(g < n);
        assert(share_ready(state, n, None));
        assert forall |j: nat| #[trigger] state.generations.contains_key(j) && n <= j implies
            remaining.contains_key(j) && remaining[j] == state.generations[j] by {};
        let tracked rest = gather(key, state, n, index + 1, remaining, None, seen);
        words = rest.0;
        packets = rest.1;
        generations = rest.2@;
        end = rest.3@;
        assert forall |j: nat| #[trigger] state.generations.contains_key(j) && g < j implies
            exists |i: int| index < i < end && #[trigger] generations[i] == j by {
            assert(n <= j);
        };
    } else {
        assert(g == tip(state));
        words = Map::tracked_empty();
        packets = Map::tracked_empty();
        generations = Map::empty();
        end = index + 1;
    }
    let ghost before = packets;
    words.tracked_insert(index, word);
    packets.tracked_insert(index, (packet, seen));
    let map = generations.insert(index, g);
    assert forall |i: int, j: int| index <= i < j < end implies
        #[trigger] map[i] < #[trigger] map[j] by {
        assert(map[j] == generations[j]);
        if index < i { assert(map[i] == generations[i]); }
    };
    assert forall |i: int| index <= i < end implies {
        let gi = map[i];
        &&& g <= gi
        &&& state.generations.contains_key(gi)
        &&& complete_entry(state, gi, (words[i], (#[trigger] packets[i]).0, Ghost(next_generation(state, gi))), seen@)
        &&& packets[i].1@ == seen@
        &&& next_generation(state, gi) == if i + 1 < end { Some(map[i + 1]) } else { None }
    } by {
        if index < i {
            assert(map[i] == generations[i]);
            assert(packets[i] == before[i]);
            assert(map[i + 1] == generations[i + 1]);
        } else if index + 1 < end {
            assert(next@ == Some(generations[index + 1]));
        } else {
            assert(next@ == None);
        }
    };
    assert(packets.dom() =~= words.dom());
    assert(map.dom() =~= words.dom());
    assert forall |j: nat| #[trigger] state.generations.contains_key(j) && g <= j implies
        exists |i: int| index <= i < end && #[trigger] map[i] == j by {
        if j == g {
            assert(map[index] == j);
        } else {
            let i = choose |i: int| index < i < end && #[trigger] generations[i] == j;
            assert(map[i] == j);
        }
    };
    (words, packets, Ghost(map), Ghost(end))
}

/// A ticket still belongs to its publication's own generation, even if
/// equal values are waiting on both sides of the boundary.
#[verifier::spinoff_prover]
proof fn ticket_owner<T, S: FinalSlot<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, g: nat, packet: S::Terminal, p: int,
    seen: ThreadView,
)
    requires
        final_access(key, state, seen), state.generations.contains_key(g),
        state.consumer_auth@.gen_stamp <= g,
        ({
            let e = entry(state, g);
            let life = Life::from_parts(e.life.unwrap());
            &&& (g > state.consumer_auth@.gen_stamp ==> life.consumed == e.fixed@.key.first)
            &&& (life.live(p) && life.frozen != Some(p) ==> life.state(p) is Published)
            &&& S::items(packet).dom() == life.records.dom()
            &&& (life.records.contains_key(p) ==> S::items(packet)[p] == S::item(life.records[p].0))
        }),
    ensures
        S::items(packet).contains_key(p) <==> state.pub_table@.contains_key(p)
            && state.pub_table@[p].0 == g && state.consumer_auth@.gen_consumed <= p,
        S::items(packet).contains_key(p) ==> S::items(packet)[p] == state.pub_table@[p].2,
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    reveal(gen_intervals_valid);
    reveal(pub_valid);
    let c = state.consumer_auth@;
    let e = entry(state, g);
    let life = Life::from_parts(e.life.unwrap());
    let full = life.with_link_word(e.link_point@);
    assert(gen_entry_valid(key, state, g));
    assert(state.generations.contains_key(c.gen_stamp));
    assert(gen_entry_valid(key, state, c.gen_stamp));
    assert(full.valid());
    assert(life.key.first == e.fixed@.key.first);
    let ce = entry(state, c.gen_stamp);
    let front = Life::from_parts(ce.life.unwrap()).with_link_word(ce.link_point@);
    assert(front.valid());
    assert(c.gen_consumed == front.consumed);
    if c.gen_stamp < g {
        assert(gen_frozen(ce) matches Some(fr) && c.gen_consumed <= fr <= e.fixed@.key.first);
    }
    assert(c.gen_consumed <= life.consumed);
    if S::items(packet).contains_key(p) {
        assert(full.records.contains_key(p));
        assert(life.marks.contains_key(p));
        assert(life.state(p) is Published);
        assert(life.live(p));
        assert(life.frozen matches Some(fr) ==> p < fr);
        assert(state.pub_table@.contains_key(p));
        let owner = state.pub_table@[p].0;
        assert(state.generations.contains_key(owner));
        let other = entry(state, owner);
        assert(other.fixed@.key.first <= p);
        assert(gen_frozen(other) matches Some(fr) ==> p < fr);
        if owner < g {
            assert(gen_frozen(other) matches Some(fr) && fr <= e.fixed@.key.first);
        }
        if g < owner {
            assert(gen_frozen(e) matches Some(fr) && fr <= other.fixed@.key.first);
        }
        assert(g == owner);
    }
    if state.pub_table@.contains_key(p) && state.pub_table@[p].0 == g && c.gen_consumed <= p {
        assert(e.fixed@.key.first <= p < life.end);
        assert(life.frozen != Some(p));
        assert(life.live(p));
        assert(life.state(p) is Published);
        assert(full.marks.contains_key(p));
        assert(full.records.contains_key(p));
    }
}

/// The remaining packets cover every unread publication exactly once.
/// Ticket positions are logical positions, unaffected by signed wrap.
pub(in crate::queues) open spec fn exact_unread<T, S: FinalSlot<T>>(
    state: LiveState<T, S>, suffix: Suffix<T, S>,
) -> bool {
    let packets = suffix.1;
    let end = suffix.3@;
    &&& forall |p: int| #[trigger] state.pub_table@.contains_key(p)
        && state.consumer_auth@.gen_consumed <= p ==> {
        exists |i: int| 0 <= i < end && #[trigger] S::items(packets[i].0).contains_key(p)
    }
    &&& forall |i: int, p: int| 0 <= i < end && #[trigger] S::items(packets[i].0).contains_key(p) ==> {
        &&& state.pub_table@.contains_key(p)
        &&& state.consumer_auth@.gen_consumed <= p
        &&& state.pub_table@[p].0 == suffix.2@[i]
        &&& state.pub_table@[p].2 == S::items(packets[i].0)[p]
        &&& forall |j: int| 0 <= j < end && #[trigger] S::items(packets[j].0).contains_key(p) ==> j == i
    }
}

/// A chunk older than the consumer's chunk ends before any unread
/// position. This only depends on the live reservation history.
#[verifier::spinoff_prover]
proof fn unread_generation<T, S: FinalSlot<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, p: int,
)
    requires
        live_inv(key, state), state.pub_table@.contains_key(p),
        state.generations.contains_key(state.consumer_auth@.gen_stamp),
        state.consumer_auth@.gen_consumed <= p,
    ensures
        state.generations.contains_key(state.pub_table@[p].0),
        state.consumer_auth@.gen_stamp <= state.pub_table@[p].0,
{
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    reveal(gen_intervals_valid);
    reveal(pub_valid);
    let c = state.consumer_auth@;
    let owner = state.pub_table@[p].0;
    assert(state.generations.contains_key(owner));
    if owner < c.gen_stamp {
        let ce = entry(state, c.gen_stamp);
        let front = Life::from_parts(ce.life.unwrap()).with_link_word(ce.link_point@);
        assert(state.generations.contains_key(c.gen_stamp));
        assert(gen_entry_valid(key, state, c.gen_stamp));
        assert(front.valid());
        assert(ce.fixed@.key.first <= c.gen_consumed);
        assert(gen_frozen(entry(state, owner)) matches Some(fr) && fr <= ce.fixed@.key.first);
        assert(p < gen_frozen(entry(state, owner)).unwrap());
        assert(false);
    }
}

#[verifier::spinoff_prover]
proof fn cover_unread<T, S: FinalSlot<T>>(
    key: LiveKey<T, S>, state: LiveState<T, S>, suffix: Suffix<T, S>, seen: ThreadView,
)
    requires
        final_access(key, state, seen),
        collected(state, state.consumer_auth@.gen_stamp, 0, suffix, seen),
    ensures exact_unread(state, suffix),
{
    reveal(complete_entry);
    let c = state.consumer_auth@;
    let packets = suffix.1;
    let end = suffix.3@;
    assert forall |p: int| #[trigger] state.pub_table@.contains_key(p)
        && c.gen_consumed <= p implies {
        exists |i: int| 0 <= i < end && #[trigger] S::items(packets[i].0).contains_key(p)
    } by {
        let owner = state.pub_table@[p].0;
        unread_generation(key, state, p);
        let i = choose |i: int| 0 <= i < end && #[trigger] suffix.2@[i] == owner;
        ticket_owner(key, state, owner, packets[i].0, p, seen);
        assert(S::items(packets[i].0).contains_key(p));
    };
    assert forall |i: int, p: int| 0 <= i < end && #[trigger] S::items(packets[i].0).contains_key(p) implies {
        &&& state.pub_table@.contains_key(p)
        &&& c.gen_consumed <= p
        &&& state.pub_table@[p].0 == suffix.2@[i]
        &&& state.pub_table@[p].2 == S::items(packets[i].0)[p]
        &&& forall |j: int| 0 <= j < end && #[trigger] S::items(packets[j].0).contains_key(p) ==> j == i
    } by {
        ticket_owner(key, state, suffix.2@[i], packets[i].0, p, seen);
        assert forall |j: int| 0 <= j < end && #[trigger] S::items(packets[j].0).contains_key(p) implies j == i by {
            ticket_owner(key, state, suffix.2@[j], packets[j].0, p, seen);
            assert(suffix.2@[i] == suffix.2@[j]);
        };
    };
}

/// Join the consumer's current allocation and the parked successor rights.
/// No predecessor that the consumer has already retired enters this chain.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn withdraw_chain<T, S: FinalSlot<T>>(
    key: LiveKey<T, S>, tracked state: LiveState<T, S>,
    tracked cursor: ConsumerCursor<T, S>, tracked seen: ViewSeen,
) -> (tracked out: (HeadChunkPointsTo<*mut Chunk<T, S>>, Suffix<T, S>, Ghost<Seq<*mut Chunk<T, S>>>))
    requires final_access(key, state, seen@), key.consumer_cursor_ready(cursor, seen@),
    ensures
        Some(out.0) == cursor.head_chunk,
        exact_unread(state, out.1),
        *out.0.value() == ConsumerState::<Chunk<T, S>>::cursor_at(out.2@, 0),
        out.2@.len() == out.1.3@,
        collected(state, state.consumer_auth@.gen_stamp, 0, out.1, seen@),
        ConsumerState::<Chunk<T, S>>::remaining_chain(out.2@, 0, out.1.0, seen@),
        forall |i: int| 0 <= i < out.2@.len() ==>
            #[trigger] out.2@[i] == entry(state, out.1.2@[i]).fixed@.pointer,
{
    reveal(complete_entry);
    reveal(live_inv);
    reveal(gen_entry_valid_fields);
    state.consumer_auth.agree(&cursor.head_tok);
    observations::authenticate_gen(
        &state.gen_log, &state.gen_log_inst, &cursor.gen_receipt,
        all_gen_fixed_map(state.generations, state.staged_next),
    );
    let g = state.consumer_auth@.gen_stamp;
    assert(state.staged_next.is_none());
    assert(state.generations.contains_key(g));
    assert(entry(state, g).fixed@ == cursor.gen_receipt.1@.1);
    assert(gen_entry_valid(key, state, g));
    assert(share_ready(state, g, cursor.share));
    let ghost orig = state;
    let tracked suffix = gather(key, orig, g, 0, state.generations, cursor.share, seen);
    cover_unread(key, orig, suffix, seen@);
    let order = Seq::new(suffix.3@ as nat, |i: int| entry(orig, suffix.2@[i]).fixed@.pointer);
    assert(ConsumerState::<Chunk<T, S>>::remaining_chain(order, 0, suffix.0, seen@)) by {
        assert forall |i: int| 0 <= i < order.len() implies {
            let (lease, next, stamp) = #[trigger] suffix.0[i];
            &&& lease.binds(order[i])
            &&& seen@.contains(lease.initialized_at())
            &&& next.loc() == lease.chunk_value().successor_location()
            &&& next.hist().is_max_timestamp(stamp@)
            &&& next.hist().value(stamp@) == ConsumerState::<Chunk<T, S>>::cursor_at(order, i + 1)
            &&& next.get_timestamp(seen@) matches Some(t) && stamp@ <= t
        } by {
            let gi = suffix.2@[i];
            assert(complete_entry(orig, gi, (
                suffix.0[i], suffix.1[i].0, Ghost(next_generation(orig, gi)),
            ), seen@));
            if i + 1 < order.len() {
                assert(order[i + 1] == entry(orig, suffix.2@[i + 1]).fixed@.pointer);
            }
        };
    };
    (cursor.head_chunk.tracked_unwrap(), suffix, Ghost(order))
}

} // verus!
