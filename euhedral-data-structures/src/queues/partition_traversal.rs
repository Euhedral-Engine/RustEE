// verus: proven
//! Sequential traversal of the partitions under a shared drain budget.

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_add_mod_noop_right;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_small_mod;
use vstd::prelude::*;

verus! {

pub(crate) open spec fn drain_visits(
    visits: Seq<(usize, u64, u64)>,
    partitions: usize,
    start: usize,
    limit: u64,
    total: u64,
) -> bool {
    &&& visits.len() <= partitions
    &&& total <= limit
    &&& (visits.len() == 0 ==> total == 0)
    &&& (visits.len() > 0 ==> visits[0].1 == limit
        && total == limit - visits.last().1 + visits.last().2)
    &&& forall|i: int| 0 <= i < visits.len() ==> {
        let visit = #[trigger] visits[i];
        &&& visit.0 as int == (start as int + i) % partitions as int
        &&& 0 < visit.1 <= limit
        &&& visit.2 <= visit.1
        &&& (i > 0 ==> visit.1 as int == visits[i - 1].1 as int - visits[i - 1].2 as int)
    }
}

pub(crate) trait PartitionDrain {
    spec fn partition_count(&self) -> nat;

    fn take_partition(&mut self, partition: usize, limit: u64) -> (count: u64)
        requires partition < old(self).partition_count(),
        ensures
            final(self).partition_count() == old(self).partition_count(),
            count <= limit;
}

#[inline]
pub(crate) fn drain_partitions<D: PartitionDrain>(
    drain: &mut D,
    partitions: usize,
    start_partition: usize,
    limit: u64,
) -> (total: u64)
    requires partitions > 0, partitions == old(drain).partition_count(),
    ensures
        exists|visits: Seq<(usize, u64, u64)>| #[trigger] drain_visits(
            visits, partitions, start_partition % partitions, limit, total,
        ) && (visits.len() == partitions || total == limit),
{
    let start = start_partition % partitions;
    let mut index = start;
    let mut visited = 0;
    let mut total = 0;
    let ghost mut visits = Seq::<(usize, u64, u64)>::empty();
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
            drain.partition_count() == partitions,
        decreases partitions - visited,
    {
        let remaining = limit - total;
        let count = drain.take_partition(index, remaining);
        proof {
            visits = visits.push((index, remaining, count));
            lemma_add_mod_noop_right(1, start as int + visited as int, partitions as int);
        }
        total += count;
        index = (index + 1) % partitions;
        visited += 1;
    }
    total
}

} // verus!
