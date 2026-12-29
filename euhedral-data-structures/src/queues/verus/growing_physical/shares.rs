// verus: proven
//! Each physical slot lends one share of its allocation to the claimant.

use super::life::{Handoff, LifeKey};
use super::loan::{self, Loan, Released};
use crate::queues::verus::front_history::FrontMessage;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen, group_thread_view_axioms};
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac_opt::Frac;

verus! {

broadcast use group_thread_view_axioms;

pub(in crate::queues) type Guarded<P, A> = (P, Released<Frac<A>>);

/// Every slot takes half the remaining share. The consumer keeps the rest.
pub(in crate::queues) open spec fn remaining(count: nat) -> real
    decreases count,
{
    if count == 0 { 1 as real } else { remaining((count - 1) as nat) / (2 as real) }
}

pub(in crate::queues) open spec fn lends<A>(a: A, id: Loc, i: usize, share: Released<Frac<A>>, seen: ThreadView) -> bool {
    &&& loan::valid(share)
    &&& loan::value(share).valid(id, remaining((i + 1) as nat))
    &&& loan::value(share).resource() == a
    &&& seen.contains(share.0.thread_view())
}

pub(in crate::queues) open spec fn guarded_key<R, E, V, A>(
    k: LifeKey<R, E, V>, a: A, id: Loc,
) -> LifeKey<Guarded<R, A>, Guarded<E, A>, V> {
    LifeKey {
        cells: k.cells, first: k.first, initial: k.initial, registry: k.registry, reader: k.reader,
        empty: k.empty, full: k.full, link: k.link,
        vacant: |i, e: Guarded<E, A>, seen| (k.vacant)(i, e.0, seen) && lends(a, id, i, e.1, seen),
        records: |i, r: Guarded<R, A>, point: AtomicPointsTo<V>, msg: FrontMessage<V>|
            (k.records)(i, r.0, point, msg) && lends(a, id, i, r.1, msg.message),
        link_records: |i, r: Guarded<R, A>, point: AtomicPointsTo<V>, msg: FrontMessage<V>|
            (k.link_records)(i, r.0, point, msg) && lends(a, id, i, r.1, msg.message),
    }
}

pub(in crate::queues) proof fn distribute<E, A>(
    tracked lease: A, tracked vacancies: Map<usize, E>, count: nat, tracked seen: &mut ViewSeen,
) -> (tracked out: (Frac<A>, Map<usize, Guarded<E, A>>))
    requires
        count <= usize::MAX,
        forall |i: usize| #[trigger] vacancies.contains_key(i) <==> i < count,
    ensures
        out.0.resource() == lease, out.0.frac() == remaining(count),
        final(seen)@.contains(old(seen)@),
        forall |i: usize| #[trigger] out.1.contains_key(i) <==> i < count,
        forall |i: usize| #[trigger] out.1.contains_key(i) ==> out.1[i].0 == vacancies[i]
            && lends(lease, out.0.id(), i, out.1[i].1, final(seen)@),
    decreases count,
{
    if count == 0 {
        ThreadView::contains_refl(seen@);
        return (Frac::new(lease), Map::tracked_empty());
    }
    let i = (count - 1) as usize;
    let tracked mut rest = vacancies;
    let tracked value = rest.tracked_remove(i);
    let tracked (mut reader, mut cells) = distribute(lease, rest, i as nat, seen);
    let tracked share = reader.split();
    let ghost prior = seen@;
    let tracked guard = Loan::start(share, seen).finish();
    ThreadView::contains_trans(seen@, prior, old(seen)@);
    ThreadView::contains_refl(seen@);
    assert forall |j: usize| #[trigger] cells.contains_key(j) implies lends(lease, reader.id(), j, cells[j].1, seen@) by {
        ThreadView::contains_trans(seen@, prior, cells[j].1.0.thread_view());
    }
    cells.tracked_insert(i, (value, guard));
    (reader, cells)
}

/// Start with the LINK share and fold in the other slots in reverse index order.
proof fn reunite<E, A>(
    link: usize, total: nat, tracked collected: Frac<A>, tracked vacancies: Map<usize, Guarded<E, A>>,
    count: nat, tracked seen: ViewSeen,
) -> (tracked out: (Frac<A>, Map<usize, E>))
    requires
        count <= total <= usize::MAX,
        collected.frac() == remaining(count) - remaining(total)
            + if link < count { remaining((link + 1) as nat) } else { 0 as real },
        forall |i: usize| #[trigger] vacancies.contains_key(i) <==> i < count && i != link,
        forall |i: usize| #[trigger] vacancies.contains_key(i) ==> lends(collected.resource(), collected.id(), i, vacancies[i].1, seen@),
    ensures
        out.0.resource() == collected.resource(), out.0.valid(collected.id(), 1 as real - remaining(total)),
        forall |i: usize| #[trigger] out.1.contains_key(i) <==> i < count && i != link,
        forall |i: usize| #[trigger] out.1.contains_key(i) ==> out.1[i] == vacancies[i].0,
    decreases count,
{
    if count == 0 {
        return (collected, Map::tracked_empty());
    }
    let i = (count - 1) as usize;
    if link == i {
        assert(remaining(count) == remaining(i as nat) / (2 as real));
        return reunite(link, total, collected, vacancies, i as nat, seen);
    }
    let tracked mut rest = vacancies;
    assert(vacancies.contains_key(i));
    assert(lends(collected.resource(), collected.id(), i, vacancies[i].1, seen@));
    let tracked (value, guard) = rest.tracked_remove(i);
    let tracked mut combined = collected;
    combined.combine(loan::receive(guard, seen));
    assert(remaining(count) == remaining(i as nat) / (2 as real));
    let tracked (lease, mut cells) = reunite(link, total, combined, rest, i as nat, seen);
    cells.tracked_insert(i, value);
    (lease, cells)
}

/// Return the slot shares separately so the consumer can finish borrowing the predecessor.
pub(in crate::queues) proof fn recover<R, E, V, A>(
    k: LifeKey<R, E, V>, tracked reader: &Frac<A>, tracked seen: ViewSeen,
    tracked handoff: Handoff<Guarded<R, A>, Guarded<E, A>, V>,
) -> (tracked out: (Frac<A>, Handoff<R, E, V>))
    requires
        k.sound(), reader.frac() == remaining(k.slots() as nat),
        seen@.contains(handoff.message.message),
        (guarded_key(k, reader.resource(), reader.id()).link_records)(k.index(handoff.position),
            handoff.link, handoff.points[k.index(handoff.position)], handoff.message),
        forall |i: usize| #[trigger] handoff.rest.contains_key(i) <==> i < k.slots() && i != k.index(handoff.position),
        forall |i: usize| #[trigger] handoff.rest.contains_key(i) ==>
            (guarded_key(k, reader.resource(), reader.id()).vacant)(i, handoff.rest[i], seen@),
    ensures
        out.0.resource() == reader.resource(), out.0.valid(reader.id(), 1 as real - reader.frac()),
        out.1.position == handoff.position,
        out.1.stamp == handoff.stamp, out.1.consumer == handoff.consumer, out.1.link_view == handoff.link_view,
        out.1.link == handoff.link.0, out.1.points == handoff.points,
        out.1.message == handoff.message, out.1.empties == handoff.empties,
        forall |i: usize| #[trigger] out.1.rest.contains_key(i) <==> handoff.rest.contains_key(i),
        forall |i: usize| #[trigger] out.1.rest.contains_key(i) ==> out.1.rest[i] == handoff.rest[i].0,
{
    k.index_is_mod(handoff.position);
    let i = k.index(handoff.position);
    let tracked (link, guard) = handoff.link;
    ThreadView::contains_trans(seen@, handoff.message.message, guard.0.thread_view());
    let tracked combined = loan::receive(guard, seen);
    let tracked (lease, rest) = reunite(i, k.slots() as nat, combined, handoff.rest, k.slots() as nat, seen);
    (lease, Handoff {
        position: handoff.position, stamp: handoff.stamp, link_view: handoff.link_view, consumer: handoff.consumer,
        link, rest, points: handoff.points, empties: handoff.empties, message: handoff.message,
    })
}

/// Reunites the consumer's `remaining(total)` share, the LINK slot's released share, and every
/// other slot's vacant share into the exclusive allocation resource `A` and unwrapped vacancies.
pub(in crate::queues) proof fn recover_mp<E, A>(
    link_slot: usize,
    total: nat,
    tracked mut reader: Frac<A>,
    tracked link_share: Released<Frac<A>>,
    tracked vacancies: Map<usize, Guarded<E, A>>,
    tracked seen: ViewSeen,
) -> (tracked out: (A, Map<usize, E>))
    requires
        link_slot < total <= usize::MAX,
        reader.frac() == remaining(total),
        lends(reader.resource(), reader.id(), link_slot, link_share, seen@),
        forall |i: usize| #[trigger] vacancies.contains_key(i) <==> i < total && i != link_slot,
        forall |i: usize| #[trigger] vacancies.contains_key(i) ==>
            lends(reader.resource(), reader.id(), i, vacancies[i].1, seen@),
    ensures
        out.0 == reader.resource(),
        forall |i: usize| #[trigger] out.1.contains_key(i) <==> i < total && i != link_slot,
        forall |i: usize| #[trigger] out.1.contains_key(i) ==> out.1[i] == vacancies[i].0,
{
    let tracked combined = loan::receive(link_share, seen);
    let tracked (rest_share, unwrapped) = reunite(link_slot, total, combined, vacancies, total, seen);
    reader.combine(rest_share);
    let tracked (resource, _) = reader.take_resource();
    (resource, unwrapped)
}
}
