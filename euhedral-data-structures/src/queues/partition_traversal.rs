// verus: proven
//! Sequential traversal of the partitions under a shared drain budget.

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_add_mod_noop_right;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_small_mod;
use vstd::prelude::*;

verus! {

pub type PartitionEvent<P> = (P, u64, u64);
pub(crate) type PartitionResult<P, C> = (u64, Ghost<PartitionEvent<P>>, Ghost<(C, C)>);
pub type DrainTrace<P, C> = (Seq<(usize, PartitionEvent<P>)>, Seq<(C, C)>);
type TraversalResult<P, C> = (u64, Ghost<DrainTrace<P, C>>);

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

pub open spec fn initial_callbacks<C>(states: Seq<(C, C)>, initial: C) -> bool {
    states.len() > 0 ==> states[0].0 == initial
}

pub(crate) trait PartitionDrain {
    type Partition;
    type Callbacks;

    spec fn partitions(&self) -> Seq<Self::Partition>;
    spec fn callbacks(&self) -> Self::Callbacks;
    #[verifier::prophetic]
    spec fn ready(&self) -> bool;

    fn take_partition(&mut self, partition: usize, limit: u64)
        -> ((count, observation, callbacks): PartitionResult<Self::Partition, Self::Callbacks>)
        requires partition < old(self).partitions().len(), old(self).ready(),
        ensures
            final(self).partitions() == old(self).partitions(),
            final(self).ready(),
            observation@ == (old(self).partitions()[partition as int], limit, count),
            callbacks@ == (old(self).callbacks(), final(self).callbacks()),
            count <= limit;
}

#[inline]
pub(crate) fn drain_partitions<D: PartitionDrain>(
    drain: &mut D,
    partitions: usize,
    start_partition: usize,
    limit: u64,
) -> ((total, trace): TraversalResult<D::Partition, D::Callbacks>)
    requires partitions > 0, partitions == old(drain).partitions().len(), old(drain).ready(),
    ensures
        drain_visits(trace@.0, partitions, start_partition % partitions, limit, total),
        visits_select(trace@.0, old(drain).partitions()),
        final(drain).partitions() == old(drain).partitions(),
        trace@.0.len() == partitions || total == limit,
        trace@.1.len() == trace@.0.len(),
        callback_handoffs(trace@.1, old(drain).callbacks(), final(drain).callbacks()),
{
    let start = start_partition % partitions;
    let mut index = start;
    let mut visited = 0;
    let mut total = 0;
    let ghost configured = drain.partitions();
    let ghost mut visits = Seq::<(usize, PartitionEvent<D::Partition>)>::empty();
    let ghost initial = drain.callbacks();
    let ghost mut callbacks = Seq::<(D::Callbacks, D::Callbacks)>::empty();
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
            drain.partitions() == configured,
            configured == old(drain).partitions(),
            configured.len() == partitions,
            visits_select(visits, configured),
            initial == old(drain).callbacks(),
            drain.ready(),
            callbacks.len() == visits.len(),
            callback_handoffs(callbacks, initial, drain.callbacks()),
        decreases partitions - visited,
    {
        let remaining = limit - total;
        let (count, Ghost(observation), Ghost(states)) = drain.take_partition(index, remaining);
        proof {
            visits = visits.push((index, observation));
            callbacks = callbacks.push(states);
            lemma_add_mod_noop_right(1, start as int + visited as int, partitions as int);
        }
        total += count;
        index = (index + 1) % partitions;
        visited += 1;
    }
    (total, Ghost((visits, callbacks)))
}

} // verus!
