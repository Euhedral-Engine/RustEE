// verus: proven
//! Sequential traversal of the partitions under a shared drain budget.

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_add_mod_noop_right;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_small_mod;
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

pub(crate) trait PartitionDrain {
    type Partition;

    spec fn partitions(&self) -> Seq<Self::Partition>;

    fn take_partition(&mut self, partition: usize, limit: u64)
        -> ((count, observation): PartitionResult<Self::Partition>)
        requires partition < old(self).partitions().len(),
        ensures
            final(self).partitions() == old(self).partitions(),
            observation@ == (old(self).partitions()[partition as int], limit, count),
            count <= limit;
}

#[inline]
pub(crate) fn drain_partitions<D: PartitionDrain>(
    drain: &mut D,
    partitions: usize,
    start_partition: usize,
    limit: u64,
) -> ((total, trace): TraversalResult<D::Partition>)
    requires partitions > 0, partitions == old(drain).partitions().len(),
    ensures
        drain_visits(trace@, partitions, start_partition % partitions, limit, total),
        visits_select(trace@, old(drain).partitions()),
        final(drain).partitions() == old(drain).partitions(),
        trace@.len() == partitions || total == limit,
{
    let start = start_partition % partitions;
    let mut index = start;
    let mut visited = 0;
    let mut total = 0;
    let ghost configured = drain.partitions();
    let ghost mut visits = Seq::<(usize, PartitionEvent<D::Partition>)>::empty();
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
        decreases partitions - visited,
    {
        let remaining = limit - total;
        let (count, Ghost(observation)) = drain.take_partition(index, remaining);
        proof {
            visits = visits.push((index, observation));
            lemma_add_mod_noop_right(1, start as int + visited as int, partitions as int);
        }
        total += count;
        index = (index + 1) % partitions;
        visited += 1;
    }
    (total, Ghost(visits))
}

} // verus!
