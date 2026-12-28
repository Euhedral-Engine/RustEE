// verus: proven
//! Convert each settled single-producer generation to the scanner's exact cell layout.

use super::super::bounded_physical::terminal::{
    TerminalParts, held_cell, scannable, scannable_cell,
};
use super::super::bounded_physical::{Cells, PhysicalKey, Publications};
use super::super::front_history::FrontMessage;
use super::super::growing_physical::cleanup::{names_ticket, position};
use super::super::growing_physical::life::{Hold, Life, PosState};
use super::{
    GrowingSpscKey, GrowingSpscParts, chain_link_views_monotone, growing_life_valid,
    growing_spsc_valid, handoff_meta_matches, life_of,
};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{Objective, ThreadView, group_thread_view_axioms};
use vstd::prelude::*;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) type SingleLife<R, E, V> = Life<Option<R>, E, V>;

/// The marker is a boundary. Its ticket holds the first payload in the next chunk.
pub(in crate::queues) open spec fn limit<R, E, V>(life: SingleLife<R, E, V>) -> int {
    match life.frozen { Some(p) => p, None => life.end }
}

pub(in crate::queues) open spec fn parked<R, E, V>(life: SingleLife<R, E, V>) -> Option<int> {
    if life.hold() is Loaned { Some(life.consumed) } else { None }
}

pub(in crate::queues) open spec fn settled<R, E, V>(life: SingleLife<R, E, V>, seen: ThreadView) -> bool {
    &&& life.valid()
    &&& life.loaned_word.is_none()
    &&& seen.contains(life.floor)
    &&& forall |t: int| #[trigger] life.live(t) ==> {
        &&& life.message(t) matches Some(msg) && seen.contains(msg.message)
        &&& if life.frozen == Some(t) {
            life.state(t) is Linked
        } else if parked(life) == Some(t) {
            life.state(t) is Loaned
        } else {
            life.state(t) is Published
        }
    }
}

pub(in crate::queues) open spec fn same_layout<R, E, V>(
    life: SingleLife<R, E, V>, scan: PhysicalKey<R, E, V>, marker: spec_fn(V) -> bool,
) -> bool {
    &&& scan.window.cells == life.key.cells && scan.vacancy == life.key.empty
    &&& scan.vacant == life.key.vacant
    &&& scan.payload == life.key.full && marker(life.key.link)
    &&& forall |i: usize, r: Option<R>, point: AtomicPointsTo<V>, msg: FrontMessage<V>|
        #[trigger] (life.key.records)(i, r, point, msg) <==>
            (r matches Some(item) && (scan.records)(i, item, point, msg))
}

pub(in crate::queues) open spec fn marker_right<R, E, V>(
    life: SingleLife<R, E, V>, vacancy: Option<E>, seen: ThreadView,
) -> bool {
    match life.frozen {
        Some(f) => vacancy matches Some(empty) && (life.key.vacant)(life.key.index(f), empty, seen),
        None => vacancy.is_none(),
    }
}

spec fn populated<R, E, V>(life: SingleLife<R, E, V>, i: usize) -> bool {
    life.occupied(i) && position(life, i) < limit(life)
}

spec fn publications<R, E, V>(life: SingleLife<R, E, V>) -> Publications<V> {
    Map::new(
        life.empties.dom().filter(|i: usize| populated(life, i)),
        |i: usize| (position(life, i), life.messages[i].unwrap()),
    )
}

spec fn last<R, E, V>(life: SingleLife<R, E, V>, i: usize) -> nat {
    if life.frozen matches Some(f) && life.key.index(f) == i {
        life.messages[i].unwrap().stamp
    } else {
        life.empties[i]
    }
}

/// Pair each exclusive word with its last vacant or marker stamp.
proof fn stamp_words<V>(
    n: nat, stamp: spec_fn(usize) -> nat, seen: ThreadView,
    tracked mut words: Map<usize, AtomicPointsTo<V>>,
) -> (tracked cells: Cells<V>)
    requires n <= usize::MAX, forall |i: usize| i < n ==> #[trigger] words.contains_key(i),
    ensures
        forall |i: usize| #[trigger] cells.contains_key(i) <==> i < n,
        forall |i: usize| i < n ==> #[trigger] cells[i] == (words[i], Ghost((stamp(i), seen))),
    decreases n,
{
    if n == 0 { return Map::tracked_empty(); }
    let i = (n - 1) as usize;
    assert(i < n);
    let tracked word = words.tracked_remove(i);
    let tracked mut cells = stamp_words(i as nat, stamp, seen, words);
    cells.tracked_insert(i, (word, Ghost((stamp(i), seen))));
    cells
}

/// A handoff may contain a vacant slot. A published item always contains a record.
proof fn stamp_items<R>(
    first: int, end: int, stamp: spec_fn(int) -> nat,
    tracked mut records: Map<int, Option<R>>,
) -> (tracked items: Map<int, (R, Ghost<nat>)>)
    requires
        first <= end,
        forall |p: int| first <= p < end ==> #[trigger] records.contains_key(p) && records[p].is_some(),
    ensures
        forall |p: int| #[trigger] items.contains_key(p) <==> first <= p < end,
        forall |p: int| first <= p < end ==> #[trigger] items[p] == (records[p].unwrap(), Ghost(stamp(p))),
    decreases end - first,
{
    if first == end { return Map::tracked_empty(); }
    let tracked item = records.tracked_remove(end - 1).tracked_unwrap();
    let tracked mut items = stamp_items(first, end - 1, stamp, records);
    items.tracked_insert(end - 1, (item, Ghost(stamp(end - 1))));
    items
}

spec fn first_stored<R, E, V>(life: SingleLife<R, E, V>) -> int {
    life.consumed + if parked(life).is_some() { 1int } else { 0int }
}

/// A peek may have moved the first record to the parked reader. No
/// other pending ticket is missing from the publication records.
#[verifier::spinoff_prover]
proof fn interval<R, E, V>(
    life: SingleLife<R, E, V>, scan: PhysicalKey<R, E, V>,
    marker: spec_fn(V) -> bool, seen: ThreadView,
)
    requires settled(life, seen), same_layout(life, scan, marker),
    ensures
        first_stored(life) <= limit(life),
        forall |p: int| #[trigger] life.records.contains_key(p) <==> first_stored(life) <= p < limit(life),
        forall |p: int| #[trigger] life.records.contains_key(p) ==> life.records[p].is_some(),
{
    if life.hold() is Loaned {
        assert(life.live(life.consumed));
        assert(life.frozen != Some(life.consumed));
    }
    assert forall |p: int| #[trigger] life.records.contains_key(p) <==>
        first_stored(life) <= p < limit(life) by {
        if life.records.contains_key(p) {
            assert(life.marks.contains_key(p));
            assert(life.live(p));
            assert(life.state(p) is Published);
        } else if first_stored(life) <= p < limit(life) {
            assert(life.live(p));
            assert(life.state(p) is Published);
            assert(life.marks.contains_key(p));
        }
    };
    assert forall |p: int| #[trigger] life.records.contains_key(p) implies life.records[p].is_some() by {
        let i = life.key.index(p);
        assert((life.key.records)(i, life.records[p], life.all_points()[i], life.message(p).unwrap()));
    };
}

spec fn converted<R, E, V>(
    life: SingleLife<R, E, V>, state: TerminalParts<R, E, V>, seen: ThreadView,
) -> bool {
    &&& state.3@ == (publications(life), |_: usize| seen)
    &&& forall |i: usize| #[trigger] state.0.contains_key(i) <==> i < life.key.slots()
    &&& forall |i: usize| i < life.key.slots() ==>
        #[trigger] state.0[i] == (life.points[i], Ghost((last(life, i), seen)))
    &&& forall |p: int| #[trigger] state.1.contains_key(p) <==> first_stored(life) <= p < limit(life)
    &&& forall |p: int| first_stored(life) <= p < limit(life) ==>
        #[trigger] state.1[p] == (life.records[p].unwrap(), Ghost(life.stamp(p)))
    &&& forall |i: usize| #[trigger] state.2.contains_key(i) <==>
        i < life.key.slots() && !populated(life, i)
    &&& forall |i: usize| #[trigger] state.2.contains_key(i) ==>
        (life.key.vacant)(i, state.2[i], seen)
}

/// Replace a LINK with its handoff's vacant payload permission. Keep
/// the LINK store as the last word, so it must be visible at teardown.
proof fn vacancies<R, E, V>(
    life: SingleLife<R, E, V>, seen: ThreadView,
    tracked mut vacant: Map<usize, E>, tracked marker: Option<E>,
) -> (tracked out: Map<usize, E>)
    requires settled(life, seen), vacant == life.vacant, marker_right(life, marker, seen),
    ensures
        forall |i: usize| #[trigger] out.contains_key(i) <==> i < life.key.slots() && !populated(life, i),
        forall |i: usize| #[trigger] out.contains_key(i) ==> (life.key.vacant)(i, out[i], seen),
{
    if let Some(f) = life.frozen {
        names_ticket(life, f);
        life.key.index_is_mod(f);
        vacant.tracked_insert(life.key.index(f), marker.tracked_unwrap());
    }
    assert forall |i: usize| #[trigger] vacant.contains_key(i) <==> i < life.key.slots() && !populated(life, i) by {
        if life.occupied(i) {
            let p = position(life, i);
            assert(life.live(p));
            assert(life.key.index(p) == i);
            assert(!life.vacant.contains_key(i));
            if let Some(f) = life.frozen {
                if life.key.index(f) == i { assert(p == f); }
            }
        } else {
            assert(life.vacant.contains_key(i) == (i < life.key.slots()));
        }
    };
    assert forall |i: usize| #[trigger] vacant.contains_key(i) implies
        (life.key.vacant)(i, vacant[i], seen) by {
        if !life.occupied(i) {
            life.slot_words(i);
            assert(life.vacant.contains_key(i));
            assert(life.vacant[i] == vacant[i]);
            ThreadView::contains_trans(seen, life.floor, life.vacated[i].seen);
        }
    };
    vacant
}

pub(in crate::queues) open spec fn ready<R, E, V>(
    life: SingleLife<R, E, V>, scan: PhysicalKey<R, E, V>,
    state: TerminalParts<R, E, V>, seen: ThreadView, marker: spec_fn(V) -> bool,
) -> bool {
    &&& scannable(scan, state, seen, parked(life), marker)
    &&& scan.window.cells.len() <= usize::MAX
    &&& forall |i: usize| #[trigger] state.0.contains_key(i) <==> i < scan.window.cells.len()
    &&& forall |i: usize| #[trigger] state.2.contains_key(i) <==>
        state.0.contains_key(i) && !state.3@.0.contains_key(i)
    &&& forall |p: int| #[trigger] state.1.contains_key(p) <==> {
        let i = scan.index(p);
        state.0.contains_key(i) && state.3@.0.contains_key(i) && state.3@.0[i].0 == p
            && parked(life) != Some(p)
    }
    &&& forall |p: int| #[trigger] state.1.contains_key(p) <==>
        life.consumed <= p < limit(life) && parked(life) != Some(p)
    &&& forall |p: int| #[trigger] state.1.contains_key(p) ==> life.records[p] == Some(state.1[p].0)
    &&& parked(life) matches Some(t) ==> {
        let i = scan.index(t);
        &&& life.consumed <= t < limit(life)
        &&& held_cell(scan, state, t)
        &&& state.0[i].0 == life.points[i]
        &&& state.3@.0[i].1 == life.message(t).unwrap()
    }
}

#[verifier::spinoff_prover]
proof fn complete<R, E, V>(
    life: SingleLife<R, E, V>, scan: PhysicalKey<R, E, V>,
    state: TerminalParts<R, E, V>, seen: ThreadView, marker: spec_fn(V) -> bool,
)
    requires settled(life, seen), same_layout(life, scan, marker), converted(life, state, seen),
    ensures ready(life, scan, state, seen, marker),
{
    interval(life, scan, marker, seen);
    let messages = state.3@.0;
    assert forall |i: usize| #[trigger] state.2.contains_key(i) <==>
        state.0.contains_key(i) && !messages.contains_key(i) by {
        assert(life.empties.contains_key(i) == (i < life.key.slots()));
    };
    assert forall |p: int| #[trigger] state.1.contains_key(p) implies
        life.records[p] == Some(state.1[p].0) by {
        assert(life.records.contains_key(p));
    };
    assert forall |p: int| #[trigger] state.1.contains_key(p) <==>
        life.consumed <= p < limit(life) && parked(life) != Some(p) by {};
    if let Some(t) = parked(life) {
        names_ticket(life, t);
        life.key.index_is_mod(t);
        life.slot_words(life.key.index(t));
        assert(populated(life, scan.index(t)));
        assert(held_cell(scan, state, t));
        assert(state.0[scan.index(t)].0 == life.points[scan.index(t)]);
        assert(messages[scan.index(t)].1 == life.message(t).unwrap());
    }
    assert forall |p: int| #[trigger] state.1.contains_key(p) <==> {
        let i = scan.index(p);
        state.0.contains_key(i) && messages.contains_key(i) && messages[i].0 == p
            && parked(life) != Some(p)
    } by {
        let i = scan.index(p);
        if state.1.contains_key(p) {
            assert(life.live(p));
            names_ticket(life, p);
            life.key.index_is_mod(p);
            assert(populated(life, i));
            assert(life.empties.contains_key(i));
        } else if state.0.contains_key(i) && messages.contains_key(i) && messages[i].0 == p {
            assert(life.occupied(i));
            assert(life.live(position(life, i)));
            assert(position(life, i) == p);
        }
    };
    assert forall |i: usize| #![trigger state.0[i]] state.0.contains_key(i) implies
        scannable_cell(scan, state, seen, parked(life), marker, i) by {
        life.slot_words(i);
        assert(state.0[i].0 == life.all_points()[i]);
        if life.occupied(i) {
            let t = position(life, i);
            assert(life.live(t));
            assert(life.marks.contains_key(t));
            assert(life.key.index(t) == i);
            assert(life.message(t).is_some());
            if t < limit(life) {
                assert(messages.contains_key(i));
                if parked(life) != Some(t) {
                    assert(life.records.contains_key(t));
                    assert(state.1.contains_key(t));
                    assert((life.key.records)(i, life.records[t], life.all_points()[i], life.message(t).unwrap()));
                    assert((scan.records)(i, state.1[t].0, state.0[i].0, messages[i].1));
                }
            } else {
                assert(life.frozen == Some(t));
                assert(life.state(t) is Linked);
                assert(state.2.contains_key(i));
                assert(state.0[i].1@.0 == life.message(t).unwrap().stamp);
            }
        } else {
            if let Some(t) = life.frozen { names_ticket(life, t); }
            assert(state.0[i].1@.0 == life.empties[i]);
            assert(life.vacant.contains_key(i));
            assert(life.messages[i].is_none());
            assert(state.2.contains_key(i));
        }
    };
}

/// Consume the actual slot and record maps. The parked ticket still
/// needs its separate readable permission before the scan can start.
pub(in crate::queues) proof fn withdraw<R, E, V>(
    tracked life: SingleLife<R, E, V>, tracked link: Option<E>,
    scan: PhysicalKey<R, E, V>, seen: ThreadView, marker: spec_fn(V) -> bool,
) -> (tracked state: TerminalParts<R, E, V>)
    requires settled(life, seen), same_layout(life, scan, marker), marker_right(life, link, seen),
    ensures ready(life, scan, state, seen, marker),
{
    let ghost prior = life;
    interval(prior, scan, marker, seen);
    let tracked words = stamp_words(
        prior.key.cells.len(), |i: usize| last(prior, i), seen, life.points,
    );
    let tracked items = stamp_items(first_stored(prior), limit(prior), |p: int| prior.stamp(p), life.records);
    let tracked empty = vacancies(prior, seen, life.vacant, link);
    let tracked state = (words, items, empty, Ghost((publications(prior), |_: usize| seen)));
    complete(prior, scan, state, seen, marker);
    state
}

/// Closing both roles preserves the consumer's clears and the writer's
/// publications. A refused transfer can leave a new front release in
/// the consumer's own view instead of the writer's view.
pub(in crate::queues) open spec fn idle<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>, seen: ThreadView,
) -> bool {
    &&& growing_spsc_valid(key, parts)
    &&& parts.reader@.at_published_head()
    &&& !parts.writer@.reserved
    &&& seen.contains(parts.reader@.seen)
    &&& seen.contains(parts.writer@.seen)
}

#[verifier::spinoff_prover]
proof fn link_seen<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>, g: nat, seen: ThreadView,
)
    requires idle(key, parts, seen), parts.reader_meta@.generation <= g < parts.writer_meta@.generation,
    ensures
        seen.contains(parts.handoff_meta@[g].link_view),
        seen.contains(life_of(parts, (g + 1) as nat).floor),
{
    let w = parts.writer_meta@.generation;
    let last = (w - 1) as nat;
    let view = parts.handoff_meta@[g].link_view;
    chain_link_views_monotone(key, parts, g, last);
    ThreadView::contains_trans(seen, parts.writer@.seen, parts.handoff_meta@[last].link_view);
    ThreadView::contains_trans(seen, parts.handoff_meta@[last].link_view, view);
    assert(handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]));
    let next = (g + 1) as nat;
    assert(growing_life_valid(key, parts, next));
    ThreadView::contains_trans(seen, view, life_of(parts, next).key.initial);
}

/// One or both roles cover each publication. With both roles back,
/// no separate visibility premise about any data slot is needed.
#[verifier::spinoff_prover]
pub(in crate::queues) proof fn finishable<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>, g: nat, seen: ThreadView,
)
    requires idle(key, parts, seen), parts.reader_meta@.generation <= g <= parts.writer_meta@.generation,
    ensures
        settled(life_of(parts, g), seen),
        g == parts.reader_meta@.generation ==> life_of(parts, g).consumed == parts.reader@.published,
        g > parts.reader_meta@.generation ==> life_of(parts, g).consumed == life_of(parts, g).key.first
            && parked(life_of(parts, g)).is_none(),
        g == parts.writer_meta@.generation ==> life_of(parts, g).frozen.is_none()
            && limit(life_of(parts, g)) == parts.writer@.end,
        g < parts.writer_meta@.generation ==> {
            &&& seen.contains(parts.handoff_meta@[g].link_view)
            &&& limit(life_of(parts, g)) == life_of(parts, (g + 1) as nat).consumed
        },
{
    let r = parts.reader_meta@.generation;
    let w = parts.writer_meta@.generation;
    let life = life_of(parts, g);
    assert(growing_life_valid(key, parts, g));
    if g == r {
        ThreadView::contains_trans(seen, parts.reader@.seen, life.floor);
    } else {
        link_seen(key, parts, (g - 1) as nat, seen);
    }
    if g < w {
        link_seen(key, parts, g, seen);
        assert(growing_life_valid(key, parts, (g + 1) as nat));
        assert(handoff_meta_matches(key, parts, g, parts.handoff_meta@[g]));
    }
    assert(seen.contains(life.floor));
    assert forall |t: int| #[trigger] life.live(t) implies {
        &&& life.message(t) matches Some(msg) && seen.contains(msg.message)
        &&& if life.frozen == Some(t) {
            life.state(t) is Linked
        } else if parked(life) == Some(t) {
            life.state(t) is Loaned
        } else {
            life.state(t) is Published
        }
    } by {
        assert(life.marks.contains_key(t));
        if life.frozen == Some(t) {
            assert(g < w);
            assert(life.state(t) is Linked);
            assert(life.link_view == Some(parts.handoff_meta@[g].link_view));
        } else {
            assert(!(life.state(t) is Taken));
            assert(!life.state(t).at_link());
            let message = life.message(t).unwrap().message;
            if life.state(t) is Loaned {
                assert(life.hold() is Loaned);
                ThreadView::contains_trans(seen, life.floor, message);
            } else {
                assert(life.state(t) is Published);
                assert(life.records.contains_key(t));
                if parts.writer@.seen.contains(message) {
                    ThreadView::contains_trans(seen, parts.writer@.seen, message);
                } else {
                    ThreadView::contains_trans(seen, life.floor, message);
                }
            }
        }
    };
}


/// A link gives its own ticket to the next generation. The disjoint
/// half-open intervals therefore cover every unread ticket, even if
/// the consumer stopped exactly at a link.
pub(in crate::queues) proof fn ordered<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>, g: nat, h: nat, seen: ThreadView,
)
    requires
        idle(key, parts, seen),
        parts.reader_meta@.generation <= g <= h <= parts.writer_meta@.generation,
    ensures
        life_of(parts, g).consumed <= limit(life_of(parts, g)),
        limit(life_of(parts, g)) <= limit(life_of(parts, h)),
        g < h ==> limit(life_of(parts, g)) <= life_of(parts, h).consumed,
{
    finishable(key, parts, g, seen);
    finishable(key, parts, h, seen);
    if g < h {
        let n = (g + 1) as nat;
        finishable(key, parts, n, seen);
        super::chain_first_monotone(key, parts, n, h);
    }
}

#[verifier::spinoff_prover]
pub(in crate::queues) proof fn owner<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>, g: nat, t: int, seen: ThreadView,
) -> (h: nat)
    requires
        idle(key, parts, seen), parts.reader_meta@.generation <= g <= parts.writer_meta@.generation,
        life_of(parts, g).consumed <= t < parts.writer@.end,
    ensures
        g <= h <= parts.writer_meta@.generation,
        life_of(parts, h).consumed <= t < limit(life_of(parts, h)),
    decreases parts.writer_meta@.generation - g,
{
    finishable(key, parts, g, seen);
    if t < limit(life_of(parts, g)) {
        g
    } else {
        owner(key, parts, (g + 1) as nat, t, seen)
    }
}

pub(in crate::queues) proof fn bounds<R: Objective, E: Objective, V>(
    key: GrowingSpscKey<R, V>, parts: GrowingSpscParts<R, E, V>, g: nat, seen: ThreadView,
)
    requires idle(key, parts, seen), parts.reader_meta@.generation <= g <= parts.writer_meta@.generation,
    ensures
        parts.reader@.published <= life_of(parts, g).consumed,
        life_of(parts, g).consumed <= limit(life_of(parts, g)) <= parts.writer@.end,
{
    let r = parts.reader_meta@.generation;
    let w = parts.writer_meta@.generation;
    finishable(key, parts, r, seen);
    finishable(key, parts, w, seen);
    ordered(key, parts, r, g, seen);
    ordered(key, parts, g, w, seen);
}

} // verus!
