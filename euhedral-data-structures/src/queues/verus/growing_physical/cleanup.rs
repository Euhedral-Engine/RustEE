// verus: proven
//! Reunite allocation shares before the final owner scans a growing chunk.

use super::life::{Life, LifeKey, PosState};
use super::loan;
use super::shares::{Guarded, guarded_key, lends, remaining};
use crate::queues::verus::bounded_physical::terminal::{TerminalParts, scannable, scannable_cell};
use crate::queues::verus::bounded_physical::{PhysicalKey, Publications};
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, group_view_history};
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use {group_view_history, group_thread_view_axioms};

pub(in crate::queues) type GuardedLife<R, E, V, A> = Life<Guarded<R, A>, Guarded<E, A>, V>;

/// The pre-link word is a ghost snapshot. The post-link word and the
/// vacancy from the handoff are the rights used by the final scan.
pub(in crate::queues) type FinalLink<E, V, A> = (
    Ghost<AtomicPointsTo<V>>, AtomicPointsTo<V>, Guarded<E, A>, Ghost<nat>,
);

/// A published LINK lives in the handoff. The old life still calls the
/// corresponding position Freezing until the consumer crosses.
pub(in crate::queues) open spec fn settled<R, E, V, A>(
    life: GuardedLife<R, E, V, A>, seen: ThreadView,
) -> bool {
    &&& life.valid()
    &&& life.loaned_word.is_none()
    &&& seen.contains(life.floor)
    &&& forall |p: int| #[trigger] life.live(p) ==> {
        if life.frozen == Some(p) {
            life.state(p) is Freezing
        } else {
            &&& life.state(p) is Published
            &&& life.message(p) matches Some(msg) && seen.contains(msg.message)
        }
    }
}

pub(in crate::queues) open spec fn marker_at<R, E, V, A>(
    life: GuardedLife<R, E, V, A>, i: usize,
) -> bool {
    life.frozen matches Some(p) && life.key.index(p) == i
}

pub(in crate::queues) open spec fn current<R, E, V, A>(
    marker: spec_fn(V) -> bool,
    life: GuardedLife<R, E, V, A>, seen: ThreadView,
    i: usize, point: AtomicPointsTo<V>, stamp: nat,
) -> bool {
    if marker_at(life, i) {
        &&& point.loc() == life.key.cells[i as int]
        &&& point.hist().is_max_timestamp(stamp)
        &&& point.hist().get_value(stamp) matches Some(word) && marker(word) && !(life.key.full)(word) && word != life.key.empty
        &&& seen.contains(point.hist().thread_view(stamp))
    } else {
        &&& point == life.points[i]
        &&& stamp == life.empties[i]
    }
}

pub(in crate::queues) open spec fn quiescent<R, E, V, A>(
    marker: spec_fn(V) -> bool,
    life: GuardedLife<R, E, V, A>, handoff: Option<FinalLink<E, V, A>>, seen: ThreadView,
) -> bool {
    match handoff {
        None => life.frozen.is_none() && settled(life, seen),
        Some((old_word, word, empty, stamp)) => {
            let i = life.key.index(life.frozen.unwrap());
            &&& life.valid_except_link(old_word@)
            &&& settled(life.with_link_word(Some(old_word@)), seen)
            &&& current(marker, life, seen, i, word, stamp@)
            &&& (life.key.vacant)(i, empty, seen)
        },
    }
}

pub(in crate::queues) open spec fn position<R, E, V>(
    life: Life<R, E, V>, i: usize,
) -> int
    recommends life.occupied(i),
{
    choose |p: int| life.live(p) && #[trigger] life.key.index(p) == i
}

/// The live interval contains at most one turn of a physical slot.
pub(in crate::queues) proof fn names_ticket<R, E, V>(
    life: Life<R, E, V>, p: int,
)
    requires life.valid(), life.live(p),
    ensures
        life.occupied(life.key.index(p)),
        position(life, life.key.index(p)) == p,
{
    let i = life.key.index(p);
    assert(life.occupied(i));
    let q = position(life, i);
    if p != q {
        life.live_slots_differ(p, q);
    }
}

pub(in crate::queues) open spec fn published<R, E, V, A>(
    life: GuardedLife<R, E, V, A>, i: usize,
) -> bool {
    life.occupied(i) && life.state(position(life, i)) is Published
}

spec fn publications<R, E, V, A>(life: GuardedLife<R, E, V, A>) -> Publications<V> {
    Map::new(
        life.empties.dom().filter(|i: usize| published(life, i)),
        |i: usize| (position(life, i), life.messages[i].unwrap()),
    )
}

/// Rebuild the prefix from index zero upwards. Keep payloads indexed
/// by logical position even when the physical ring has wrapped.
spec fn prefix<R, E, V, A>(
    marker: spec_fn(V) -> bool,
    life: GuardedLife<R, E, V, A>, key: LifeKey<R, E, V>, seen: ThreadView,
    n: nat, state: TerminalParts<R, E, V>,
) -> bool {
    &&& state.3@.0 == publications(life)
    &&& state.3@.1 == (|_: usize| seen)
    &&& forall |i: usize| #[trigger] state.0.contains_key(i) <==> i < n
    &&& forall |i: usize| i < n ==> {
        let cell = #[trigger] state.0[i];
        current(marker, life, seen, i, cell.0, cell.1@.0)
    }
    &&& forall |i: usize| #[trigger] state.2.contains_key(i) <==> i < n && !published(life, i)
    &&& forall |i: usize| state.2.contains_key(i) ==>
        (key.vacant)(i, #[trigger] state.2[i], seen)
    &&& forall |p: int| #[trigger] state.1.contains_key(p) <==>
        life.records.contains_key(p) && life.key.index(p) < n
    &&& forall |p: int| state.1.contains_key(p) ==> {
        let item = #[trigger] state.1[p];
        &&& item.0 == life.records[p].0
        &&& item.1@ == life.stamp(p)
    }
}

spec fn available<R, E, V, A>(
    marker: spec_fn(V) -> bool,
    life: GuardedLife<R, E, V, A>, seen: ThreadView, i: usize,
    words: Map<usize, AtomicPointsTo<V>>, stamps: Map<usize, nat>,
    records: Map<int, Guarded<R, A>>, vacant: Map<usize, Guarded<E, A>>,
) -> bool {
    &&& words.contains_key(i) && stamps.contains_key(i)
    &&& current(marker, life, seen, i, words[i], stamps[i])
    &&& if published(life, i) {
        let p = position(life, i);
        &&& life.records.contains_key(p)
        &&& records.contains_key(p)
        &&& records[p] == life.records[p]
    } else {
        &&& vacant.contains_key(i)
        &&& (life.key.vacant)(i, vacant[i], seen)
    }
}

proof fn find_right<R, E, V, A>(
    marker: spec_fn(V) -> bool,
    life: GuardedLife<R, E, V, A>, seen: ThreadView, i: usize,
)
    requires settled(life, seen), i < life.key.slots(), !marker_at(life, i),
    ensures available(marker, life, seen, i, life.points, life.empties, life.records, life.vacant),
{
    life.slot_words(i);
    if life.occupied(i) {
        let p = position(life, i);
        assert(life.live(p));
        assert(life.marks.contains_key(p));
        assert(life.state(p) is Published);
        assert(life.records.contains_key(p));
    } else {
        assert(life.vacant.contains_key(i));
        assert((life.key.vacant)(i, life.vacant[i], life.vacated[i].seen));
        ThreadView::contains_trans(seen, life.floor, life.vacated[i].seen);
    }
}

/// Each slot returns its allocation fraction before a single scan can
/// dispose of its contents. There is one remaining fraction at index zero.
proof fn collect<R, E, V, A>(
    marker: spec_fn(V) -> bool,
    life: GuardedLife<R, E, V, A>, key: LifeKey<R, E, V>, n: nat,
    tracked mut reader: Frac<A>, tracked seen: ViewSeen,
    tracked mut words: Map<usize, AtomicPointsTo<V>>, stamps: Map<usize, nat>,
    tracked mut records: Map<int, Guarded<R, A>>, tracked mut vacant: Map<usize, Guarded<E, A>>,
) -> (tracked out: (A, TerminalParts<R, E, V>))
    requires
        settled(life, seen@),
        life.key == guarded_key(key, reader.resource(), reader.id()),
        n <= life.key.slots(),
        reader.frac() == remaining(n),
        forall |i: usize| i < n ==> #[trigger] available(marker, life, seen@, i, words, stamps, records, vacant),
    ensures
        out.0 == reader.resource(),
        prefix(marker, life, key, seen@, n, out.1),
    decreases n,
{
    let ghost final_view = seen@;
    if n == 0 {
        let tracked (allocation, _) = reader.take_resource();
        let ghost layout = (publications(life), |_: usize| final_view);
        return (allocation, (Map::tracked_empty(), Map::tracked_empty(), Map::tracked_empty(), Ghost(layout)));
    }
    let i = (n - 1) as usize;
    assert(i < n);
    assert(available(marker, life, seen@, i, words, stamps, records, vacant));
    let ghost inputs = (words, records, vacant);
    let tracked point = words.tracked_remove(i);
    let tracked item;
    let tracked share;
    if published(life, i) {
        let p = position(life, i);
        assert(life.live(p));
        assert(life.key.index(p) == i);
        assert(life.marks.contains_key(p));
        assert(life.records.contains_key(p));
        assert(life.message(p).is_some());
        assert((life.key.records)(i, life.records[p], life.points[i], life.message(p).unwrap()));
        let tracked (record, guard) = records.tracked_remove(p);
        assert(lends(reader.resource(), reader.id(), i, guard, life.message(p).unwrap().message));
        ThreadView::contains_trans(seen@, life.message(p).unwrap().message, guard.0.thread_view());
        share = guard;
        item = Ok((Ghost(p), record));
    } else {
        let tracked (empty, guard) = vacant.tracked_remove(i);
        assert((key.vacant)(i, empty, seen@));
        share = guard;
        item = Err(empty);
    }
    assert forall |j: usize| j < i implies
        #[trigger] available(marker, life, seen@, j, words, stamps, records, vacant) by {
        assert(available(marker, life, seen@, j, inputs.0, stamps, inputs.1, inputs.2));
        if published(life, i) && published(life, j) {
            assert(life.key.index(position(life, j)) == j);
            assert(life.key.index(position(life, i)) == i);
            assert(position(life, i) != position(life, j));
        }
    };
    assert(lends(reader.resource(), reader.id(), i, share, seen@));
    reader.combine(loan::receive(share, seen));
    assert(remaining(n) == remaining(i as nat) / (2 as real));
    let tracked (allocation, parts) = collect(
        marker, life, key, i as nat, reader, seen, words, stamps, records, vacant,
    );
    let tracked (mut cells, mut payloads, mut vacancies, layout) = parts;
    cells.tracked_insert(i, (point, Ghost((stamps[i], final_view))));
    if item.is_ok() {
        let tracked (ticket, record) = item.tracked_unwrap();
        assert(ticket@ == position(life, i));
        assert(life.key.index(ticket@) == i);
        payloads.tracked_insert(ticket@, (record, Ghost(life.stamp(ticket@))));
    } else {
        vacancies.tracked_insert(i, item.tracked_unwrap_err());
    }
    assert forall |p: int| #[trigger] payloads.contains_key(p) <==>
        life.records.contains_key(p) && life.key.index(p) < n by {
        if life.records.contains_key(p) {
            assert(life.marks.contains_key(p));
            assert(life.live(p));
            names_ticket(life, p);
        }
    };
    (allocation, (cells, payloads, vacancies, layout))
}

/// The bounded and growing protocols share a physical scan. Only the
/// layout and slot predicates of the scan key are used at final ownership.
pub(in crate::queues) open spec fn same_layout<R, E, V>(
    key: LifeKey<R, E, V>, scan: PhysicalKey<R, E, V>, marker: spec_fn(V) -> bool,
) -> bool {
    &&& scan.window.cells == key.cells && scan.vacancy == key.empty
    &&& scan.records == key.records && scan.vacant == key.vacant
    &&& scan.payload == key.full && marker(key.link)
}

/// Every pending publication has exactly its original payload. Empty
/// positions and the marker retain only their vacant storage.
pub(in crate::queues) open spec fn ready<R, E, V, A>(
    life: GuardedLife<R, E, V, A>, scan: PhysicalKey<R, E, V>,
    state: TerminalParts<R, E, V>, seen: ThreadView, marker: spec_fn(V) -> bool,
) -> bool {
    &&& scannable(scan, state, seen, None, marker)
    &&& scan.window.cells.len() <= usize::MAX
    &&& forall |i: usize| #[trigger] state.0.contains_key(i) <==> i < scan.window.cells.len()
    &&& forall |i: usize| #[trigger] state.2.contains_key(i) <==>
        state.0.contains_key(i) && !state.3@.0.contains_key(i)
    &&& forall |p: int| #[trigger] state.1.contains_key(p) <==> {
        let i = scan.index(p);
        state.0.contains_key(i) && state.3@.0.contains_key(i) && state.3@.0[i].0 == p
    }
    &&& state.1.dom() == life.records.dom()
    &&& forall |p: int| state.1.contains_key(p) ==> (#[trigger] state.1[p]).0 == life.records[p].0
    &&& life.frozen matches Some(p) ==> !state.3@.0.contains_key(scan.index(p))
}

#[verifier::spinoff_prover]
proof fn complete<R, E, V, A>(
    key: LifeKey<R, E, V>, a: A, id: vstd::resource::Loc,
    life: GuardedLife<R, E, V, A>, scan: PhysicalKey<R, E, V>,
    state: TerminalParts<R, E, V>, seen: ThreadView, marker: spec_fn(V) -> bool,
)
    requires
        settled(life, seen), life.key == guarded_key(key, a, id),
        same_layout(key, scan, marker),
        prefix(marker, life, key, seen, key.slots() as nat, state),
    ensures ready(life, scan, state, seen, marker),
{
    let publications = state.3@.0;
    assert forall |p: int| #[trigger] state.1.contains_key(p) <==> life.records.contains_key(p) by {
        if life.records.contains_key(p) {
            life.key.index_is_mod(p);
        }
    };
    assert(state.1.dom() =~= life.records.dom());
    assert forall |p: int| #[trigger] state.1.contains_key(p) <==> {
        let i = scan.index(p);
        state.0.contains_key(i) && publications.contains_key(i) && publications[i].0 == p
    } by {
        let i = scan.index(p);
        if life.records.contains_key(p) {
            assert(life.marks.contains_key(p));
            assert(life.live(p));
            names_ticket(life, p);
            assert(published(life, i));
        } else if state.0.contains_key(i) && publications.contains_key(i) && publications[i].0 == p {
            assert(life.occupied(i));
            assert(life.live(position(life, i)));
            assert(life.marks.contains_key(p));
            assert(false);
        }
    };
    if let Some(link) = life.frozen {
        names_ticket(life, link);
        assert(!published(life, scan.index(link)));
    }
    assert forall |i: usize| #![trigger state.0[i]] state.0.contains_key(i) implies
        scannable_cell(scan, state, seen, None, marker, i) by {
        life.slot_words(i);
        assert(current(marker, life, seen, i, state.0[i].0, state.0[i].1@.0));
        if life.occupied(i) {
            let p = position(life, i);
            assert(life.live(p));
            assert(life.key.index(p) == i);
            assert(life.marks.contains_key(p));
            if life.state(p) is Published {
                assert(life.frozen != Some(p));
                assert(!marker_at(life, i)) by {
                    if let Some(f) = life.frozen {
                        life.live_slots_differ(p, f);
                    }
                };
                assert(life.message(p).is_some());
                assert(life.records.contains_key(p));
                assert((life.key.records)(i, life.records[p], life.points[i], life.message(p).unwrap()));
                assert(state.1.contains_key(p));
                assert((scan.records)(i, state.1[p].0, state.0[i].0, life.message(p).unwrap()));
            } else {
                assert(marker_at(life, i));
                assert(state.2.contains_key(i));
                assert((key.vacant)(i, state.2[i], seen));
                assert(!(scan.payload)(key.link));
            }
        } else {
            assert(!marker_at(life, i)) by {
                if let Some(f) = life.frozen {
                    names_ticket(life, f);
                }
            };
            assert(life.vacant.contains_key(i));
            assert(life.messages[i].is_none());
            assert(state.2.contains_key(i));
            assert((key.vacant)(i, state.2[i], seen));
        }
    };
}

/// Recover the exact allocation and the outstanding publications for a
/// final owner. The handoff supplies the real marker word, never a copy
/// of the pre-publication snapshot.
pub(in crate::queues) proof fn withdraw<R, E, V, A>(
    key: LifeKey<R, E, V>, scan: PhysicalKey<R, E, V>, marker: spec_fn(V) -> bool,
    tracked life: GuardedLife<R, E, V, A>, tracked handoff: Option<FinalLink<E, V, A>>,
    tracked reader: Frac<A>, tracked seen: ViewSeen,
) -> (tracked out: (A, TerminalParts<R, E, V>))
    requires
        quiescent(marker, life, handoff, seen@), same_layout(key, scan, marker),
        life.key == guarded_key(key, reader.resource(), reader.id()),
        reader.frac() == remaining(key.slots() as nat),
    ensures
        out.0 == reader.resource(),
        ready(life, scan, out.1, seen@, marker),
{
    let ghost original = life;
    let ghost full = life.with_link_word(if handoff.is_some() {
        Some(handoff.unwrap().0@)
    } else { None });
    let ghost lease = reader.resource();
    let ghost id = reader.id();
    let ghost view = seen@;
    let tracked mut words = life.points;
    let tracked mut vacant = life.vacant;
    let ghost mut stamps = life.empties;
    if handoff.is_some() {
        let tracked (_, word, empty, stamp) = handoff.tracked_unwrap();
        let p = full.frozen.unwrap();
        let i = full.key.index(p);
        names_ticket(full, p);
        assert(!published(full, i));
        words.tracked_insert(i, word);
        vacant.tracked_insert(i, empty);
        stamps = stamps.insert(i, stamp@);
    }
    assert forall |i: usize| i < key.slots() implies
        #[trigger] available(marker, full, view, i, words, stamps, life.records, vacant) by {
        if !marker_at(full, i) {
            find_right(marker, full, view, i);
            assert(words[i] == full.points[i]);
        }
    };
    let tracked (allocation, parts) = collect(
        marker, full, key, key.slots() as nat, reader, seen, words, stamps, life.records, vacant,
    );
    complete(key, lease, id, full, scan, parts, view, marker);
    assert(original.records == full.records);
    (allocation, parts)
}

} // verus!
