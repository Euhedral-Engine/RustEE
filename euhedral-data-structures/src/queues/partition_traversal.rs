// verus: proven
//! Sequential traversal of the partitions under a shared drain budget.

#[cfg(verus_keep_ghost)]
use super::partitioned::Dispatch;
use super::partitioned::{CallbackHistory, DispatchHistory};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_add_mod_noop_right;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_small_mod;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_sub_mod_noop;
use vstd::prelude::*;

verus! {

pub type PartitionEvent<P> = (P, u64, u64);
pub(crate) type PartitionResult<P> = (u64, Ghost<PartitionEvent<P>>);
type TraversalResult<P> = (u64, Ghost<Seq<(usize, PartitionEvent<P>)>>);

pub open spec fn drain_visits<P>(
    visits: Seq<(usize, PartitionEvent<P>)>,
    partitions: usize,
    start: usize,
    limit: u64,
    total: u64,
) -> bool {
    &&& visits.len() <= partitions
    &&& total <= limit
    &&& (visits.len() == 0 ==> total == 0)
    &&& (visits.len() > 0 ==> visits[0].1.1 == limit
        && total == limit - visits.last().1.1 + visits.last().1.2)
    &&& forall|i: int| 0 <= i < visits.len() ==> {
        let visit = #[trigger] visits[i];
        &&& visit.0 as int == (start as int + i) % partitions as int
        &&& 0 < visit.1.1 <= limit
        &&& visit.1.2 <= visit.1.1
        &&& (i > 0 ==> visit.1.1 as int == visits[i - 1].1.1 as int - visits[i - 1].1.2 as int)
    }
}

pub open spec fn visits_select<P>(
    visits: Seq<(usize, PartitionEvent<P>)>,
    configured: Seq<P>,
) -> bool {
    forall|i: int| 0 <= i < visits.len() ==> {
        let visit = #[trigger] visits[i];
        visit.1.0 == configured[visit.0 as int]
    }
}

pub open spec fn drain_effects<P, T>(visits: Seq<(usize, PartitionEvent<P>)>) -> Seq<Dispatch<P, T>> {
    visits.map_values(|visit: (usize, PartitionEvent<P>)| {
        let (_, (handle, limit, count)) = visit;
        Dispatch::Drain { drain_handle: handle, drain_limit: limit, drain_count: count }
    })
}

pub open spec fn callback_handoffs<C>(states: Seq<(C, C)>, initial: C, current: C) -> bool {
    &&& if states.len() == 0 {
        current == initial
    } else {
        states[0].0 == initial && states.last().1 == current
    }
    &&& forall|i: int| 1 <= i < states.len() ==> {
        let state = #[trigger] states[i];
        state.0 == states[i - 1].1
    }
}

pub open spec fn callbacks_follow<C>(states: Seq<(C, C)>, initial: C) -> bool {
    callback_handoffs(states, initial, if states.len() == 0 { initial } else { states.last().1 })
}

pub open spec fn not_visited<P>(
    visits: Seq<(usize, PartitionEvent<P>)>, partition: int,
) -> bool {
    forall |j: int| 0 <= j < visits.len() ==> (#[trigger] visits[j]).0 != partition
}

/// Two indices in one circuit differ by less than the modulus, even across wrap.
proof fn next_partition_is_new<P>(
    visits: Seq<(usize, PartitionEvent<P>)>, partitions: usize, start: usize, index: usize,
    limit: u64, total: u64,
)
    requires
        drain_visits(visits, partitions, start, limit, total),
        visits.len() < partitions,
        index as int == (start as int + visits.len()) % partitions as int,
    ensures not_visited(visits, index as int),
{
    assert forall |j: int| 0 <= j < visits.len() implies (#[trigger] visits[j]).0 != index by {
        lemma_sub_mod_noop(start as int + visits.len(), start as int + j, partitions as int);
        lemma_small_mod((visits.len() - j) as nat, partitions as nat);
        lemma_small_mod(0, partitions as nat);
        if visits[j].0 == index {
            assert(((start as int + visits.len()) % partitions as int
                - (start as int + j) % partitions as int) % partitions as int == 0);
            assert(false);
        }
    }
}

pub(crate) trait PartitionDrain {
    type Partition;
    type Item;
    type Callbacks;
    type Anchor;

    spec fn partitions(&self) -> Seq<Self::Partition>;
    #[verifier::prophetic]
    spec fn future_partitions(&self) -> Seq<Self::Partition>;
    spec fn anchor(&self) -> Self::Anchor;
    spec fn held(&self) -> Option<int>;
    spec fn callbacks(&self) -> Self::Callbacks;
    spec fn uses_predicate(callbacks: Self::Callbacks) -> bool;
    #[verifier::prophetic]
    spec fn ready(&self) -> bool;
    #[verifier::prophetic]
    spec fn recorded(&self, visits: Seq<(usize, PartitionEvent<Self::Partition>)>) -> bool;

    fn take_partition(
        &mut self, partition: usize, limit: u64, has_next_partition: bool,
        Ghost(prior): Ghost<Seq<(usize, PartitionEvent<Self::Partition>)>>,
        Tracked(history): Tracked<&mut DispatchHistory<Self::Partition, Self::Item>>,
        Tracked(callbacks): Tracked<&mut CallbackHistory<Self::Callbacks>>,
    )
        -> ((count, observation): PartitionResult<Self::Partition>)
        requires
            partition < old(self).partitions().len(),
            limit > 0,
            old(self).ready(),
            old(self).recorded(prior),
            not_visited(prior, partition as int),
            old(callbacks).current() == old(self).callbacks(),
            old(history).handles() == old(self).partitions(),
        ensures
            final(self).partitions() == old(self).partitions(),
            final(self).future_partitions() == old(self).future_partitions(),
            final(self).anchor() == old(self).anchor(),
            final(self).held().is_some() == old(self).held().is_some(),
            old(self).held().is_some() ==> final(self).held().unwrap() == old(self).held().unwrap() + count,
            final(history).matches(old(history).identity(), old(history).handles()),
            final(history).events() == old(history).events().push(Dispatch::Drain {
                drain_handle: old(self).partitions()[partition as int],
                drain_limit: limit,
                drain_count: count,
            }),
            final(self).ready(),
            final(self).recorded(prior.push((partition, observation@))),
            final(self).callbacks() == old(self).callbacks(),
            observation@ == (old(self).partitions()[partition as int], limit, count),
            final(callbacks).identity() == old(callbacks).identity(),
            final(callbacks).initial() == old(callbacks).initial(),
            final(callbacks).handoffs() == old(callbacks).handoffs().push(
                (old(self).callbacks(), final(self).callbacks())),
            Self::uses_predicate(final(self).callbacks()) == Self::uses_predicate(old(self).callbacks()),
            count <= limit;
}

#[inline]
#[verifier::rlimit(30)]
pub(crate) fn drain_partitions<D: PartitionDrain>(
    drain: &mut D,
    partitions: usize,
    start_partition: usize,
    limit: u64,
    Tracked(history): Tracked<&mut DispatchHistory<D::Partition, D::Item>>,
    Tracked(callbacks): Tracked<&mut CallbackHistory<D::Callbacks>>,
) -> ((total, visits): TraversalResult<D::Partition>)
    requires partitions > 0, partitions == old(drain).partitions().len(), limit == 0 || old(drain).ready(), old(history).handles() == old(drain).partitions(),
        old(drain).recorded(Seq::empty()),
        old(callbacks).initial() == old(drain).callbacks(), old(callbacks).handoffs().len() == 0,
    ensures
        drain_visits(visits@, partitions, start_partition % partitions, limit, total),
        visits_select(visits@, old(drain).partitions()),
        final(drain).recorded(visits@),
        final(drain).callbacks() == old(drain).callbacks(),
        final(drain).partitions() == old(drain).partitions(),
        final(drain).future_partitions() == old(drain).future_partitions(),
        final(drain).anchor() == old(drain).anchor(),
        final(drain).held().is_some() == old(drain).held().is_some(),
        old(drain).held().is_some() ==> final(drain).held().unwrap() == old(drain).held().unwrap() + total,
        limit == 0 ==> *final(drain) == *old(drain),
        limit > 0 ==> final(drain).ready(),
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events() + drain_effects(visits@),
        visits@.len() == partitions || total == limit,
        final(callbacks).handoffs().len() == visits@.len(),
        final(callbacks).identity() == old(callbacks).identity(),
        final(callbacks).initial() == old(callbacks).initial(),
        callback_handoffs(final(callbacks).handoffs(), old(drain).callbacks(), final(drain).callbacks()),
        forall|i: int| 0 <= i < final(callbacks).handoffs().len() ==> {
            let states = #[trigger] final(callbacks).handoffs()[i];
            D::uses_predicate(states.0) == D::uses_predicate(old(drain).callbacks())
                && D::uses_predicate(states.1) == D::uses_predicate(old(drain).callbacks())
        },
{
    let start = start_partition % partitions;
    let mut index = start;
    let mut visited = 0;
    let mut total = 0;
    let ghost configured = drain.partitions();
    let ghost forecast = drain.future_partitions();
    let ghost fixed = drain.anchor();
    let ghost mut visits = Seq::<(usize, PartitionEvent<D::Partition>)>::empty();
    let ghost initial = drain.callbacks();
    let ghost before = history.events();
    let ghost owner = history.identity();
    proof {
        lemma_small_mod(start as nat, partitions as nat);
    }
    while visited < partitions && total < limit
        invariant
            partitions > 0,
            start == start_partition % partitions,
            index < partitions,
            index as int == (start as int + visited as int) % partitions as int,
            visits.len() == visited <= partitions,
            drain_visits(visits, partitions, start, limit, total),
            drain.recorded(visits),
            drain.callbacks() == initial,
            drain.partitions() == configured,
            drain.future_partitions() == forecast,
            drain.anchor() == fixed,
            drain.held().is_some() == old(drain).held().is_some(),
            old(drain).held().is_some() ==> drain.held().unwrap() == old(drain).held().unwrap() + total,
            fixed == old(drain).anchor(),
            forecast == old(drain).future_partitions(),
            configured == old(drain).partitions(),
            configured.len() == partitions,
            before == old(history).events(),
            owner == old(history).identity(),
            history.matches(owner, configured),
            history.events() == before + drain_effects(visits),
            visits_select(visits, configured),
            initial == old(drain).callbacks(),
            callbacks.initial() == initial,
            callbacks.identity() == old(callbacks).identity(),
            limit == 0 || drain.ready(),
            limit == 0 ==> *drain == *old(drain),
            callbacks.handoffs().len() == visits.len(),
            callback_handoffs(callbacks.handoffs(), initial, drain.callbacks()),
            D::uses_predicate(drain.callbacks()) == D::uses_predicate(initial),
            forall|i: int| 0 <= i < callbacks.handoffs().len() ==> {
                let states = #[trigger] callbacks.handoffs()[i];
                D::uses_predicate(states.0) == D::uses_predicate(initial)
                    && D::uses_predicate(states.1) == D::uses_predicate(initial)
            },
        decreases partitions - visited,
    {
        let remaining = limit - total;
        proof { next_partition_is_new(visits, partitions, start, index, limit, total); }
        let (count, Ghost(observation)) = drain.take_partition(
            index, remaining, visited + 1 < partitions,
            Ghost(visits), Tracked(&mut *history), Tracked(&mut *callbacks),
        );
        proof {
            let prior_visits = visits;
            visits = visits.push((index, observation));
            assert(drain_effects::<D::Partition, D::Item>(visits) =~= drain_effects(prior_visits).push(
                Dispatch::Drain {
                    drain_handle: observation.0,
                    drain_limit: observation.1,
                    drain_count: observation.2,
                }));
            assert(history.events() =~= before + drain_effects(visits));
            lemma_add_mod_noop_right(1, start as int + visited as int, partitions as int);
        }
        total += count;
        index = (index + 1) % partitions;
        visited += 1;
    }
    (total, Ghost(visits))
}

#[inline]
pub(crate) fn drain_partitions_from_zero<D: PartitionDrain>(
    drain: &mut D,
    partitions: usize,
    limit: u64,
    Tracked(history): Tracked<&mut DispatchHistory<D::Partition, D::Item>>,
    Tracked(callbacks): Tracked<&mut CallbackHistory<D::Callbacks>>,
) -> ((total, visits): TraversalResult<D::Partition>)
    requires partitions > 0, partitions == old(drain).partitions().len(), limit == 0 || old(drain).ready(), old(history).handles() == old(drain).partitions(),
        old(drain).recorded(Seq::empty()),
        old(callbacks).initial() == old(drain).callbacks(), old(callbacks).handoffs().len() == 0,
    ensures
        drain_visits(visits@, partitions, 0, limit, total),
        visits_select(visits@, old(drain).partitions()),
        final(drain).recorded(visits@),
        final(drain).callbacks() == old(drain).callbacks(),
        final(drain).partitions() == old(drain).partitions(),
        final(drain).future_partitions() == old(drain).future_partitions(),
        final(drain).anchor() == old(drain).anchor(),
        final(drain).held().is_some() == old(drain).held().is_some(),
        old(drain).held().is_some() ==> final(drain).held().unwrap() == old(drain).held().unwrap() + total,
        limit == 0 ==> *final(drain) == *old(drain),
        limit > 0 ==> final(drain).ready(),
        final(history).matches(old(history).identity(), old(history).handles()),
        final(history).events() == old(history).events() + drain_effects(visits@),
        visits@.len() == partitions || total == limit,
        final(callbacks).handoffs().len() == visits@.len(),
        final(callbacks).identity() == old(callbacks).identity(),
        final(callbacks).initial() == old(callbacks).initial(),
        callback_handoffs(final(callbacks).handoffs(), old(drain).callbacks(), final(drain).callbacks()),
        forall|i: int| 0 <= i < final(callbacks).handoffs().len() ==> {
            let states = #[trigger] final(callbacks).handoffs()[i];
            D::uses_predicate(states.0) == D::uses_predicate(old(drain).callbacks())
                && D::uses_predicate(states.1) == D::uses_predicate(old(drain).callbacks())
        },
{
    let mut index = 0;
    let mut total = 0;
    let ghost configured = drain.partitions();
    let ghost forecast = drain.future_partitions();
    let ghost fixed = drain.anchor();
    let ghost mut visits = Seq::<(usize, PartitionEvent<D::Partition>)>::empty();
    let ghost initial = drain.callbacks();
    let ghost before = history.events();
    let ghost owner = history.identity();
    while index < partitions && total < limit
        invariant
            partitions > 0,
            visits.len() == index <= partitions,
            drain_visits(visits, partitions, 0, limit, total),
            drain.recorded(visits),
            drain.callbacks() == initial,
            drain.partitions() == configured,
            drain.future_partitions() == forecast,
            drain.anchor() == fixed,
            drain.held().is_some() == old(drain).held().is_some(),
            old(drain).held().is_some() ==> drain.held().unwrap() == old(drain).held().unwrap() + total,
            fixed == old(drain).anchor(),
            forecast == old(drain).future_partitions(),
            configured == old(drain).partitions(),
            configured.len() == partitions,
            before == old(history).events(),
            owner == old(history).identity(),
            history.matches(owner, configured),
            history.events() == before + drain_effects(visits),
            visits_select(visits, configured),
            initial == old(drain).callbacks(),
            callbacks.initial() == initial,
            callbacks.identity() == old(callbacks).identity(),
            limit == 0 || drain.ready(),
            limit == 0 ==> *drain == *old(drain),
            callbacks.handoffs().len() == visits.len(),
            callback_handoffs(callbacks.handoffs(), initial, drain.callbacks()),
            D::uses_predicate(drain.callbacks()) == D::uses_predicate(initial),
            forall|i: int| 0 <= i < callbacks.handoffs().len() ==> {
                let states = #[trigger] callbacks.handoffs()[i];
                D::uses_predicate(states.0) == D::uses_predicate(initial)
                    && D::uses_predicate(states.1) == D::uses_predicate(initial)
            },
        decreases partitions - index,
    {
        let remaining = limit - total;
        proof {
            lemma_small_mod(index as nat, partitions as nat);
            next_partition_is_new(visits, partitions, 0, index, limit, total);
        }
        let (count, Ghost(observation)) = drain.take_partition(
            index, remaining, index + 1 < partitions,
            Ghost(visits), Tracked(&mut *history), Tracked(&mut *callbacks),
        );
        proof {
            let prior_visits = visits;
            lemma_small_mod(index as nat, partitions as nat);
            visits = visits.push((index, observation));
            assert(drain_effects::<D::Partition, D::Item>(visits) =~= drain_effects(prior_visits).push(
                Dispatch::Drain {
                    drain_handle: observation.0,
                    drain_limit: observation.1,
                    drain_count: observation.2,
                }));
            assert(history.events() =~= before + drain_effects(visits));
        }
        total += count;
        index += 1;
    }
    (total, Ghost(visits))
}

} // verus!
