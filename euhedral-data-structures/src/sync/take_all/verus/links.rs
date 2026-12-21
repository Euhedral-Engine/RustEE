// verus: proven
//! Exclusive link ownership and the exact intrusive chain.

use super::LinkWord;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;

verus! {

pub ghost struct LinkBinding<N> {
    pub node: *mut N,
    pub cell: Loc,
}

pub type LinkLease<N> = (Ghost<LinkBinding<N>>, ViewAt<FracGhost<LinkWord<N>>>);
pub type ChainLeases<N> = Map<usize, LinkLease<N>>;
pub type TakenLinks<N> = (Ghost<(Seq<usize>, Map<usize, *mut N>)>, ChainLeases<N>, ViewSeen);

pub open spec fn owns_link<N>(lease: LinkLease<N>) -> bool {
    lease.0@.cell == lease.1.value().id() && lease.1.value().frac() == 1real
}

pub open spec fn next_pointer<N>(lease: LinkLease<N>) -> *mut N {
    lease.1.value()@.0
}

pub open spec fn entry_matches<N>(
    leases: ChainLeases<N>,
    nodes: Seq<usize>,
    index: int,
    pointers: Map<usize, *mut N>,
    null: *mut N,
    ready: ThreadView,
) -> bool {
    let lease = leases[nodes[index]];
    &&& owns_link(lease)
    &&& nodes[index] >= 4
    &&& lease.0@.node == pointers[nodes[index]]
    &&& lease.0@.node.addr() == nodes[index]
    &&& next_pointer(lease) == (if index == 0 { null } else { pointers[nodes[index - 1]] })
    &&& ready.contains(lease.1.thread_view())
}

pub open spec fn chain_matches<N>(
    leases: ChainLeases<N>,
    nodes: Seq<usize>,
    pointers: Map<usize, *mut N>,
    null: *mut N,
    ready: ThreadView,
) -> bool {
    &&& leases.dom() =~= nodes.to_set()
    &&& forall|index: int| 0 <= index < nodes.len()
        ==> entry_matches(leases, nodes, index, pointers, null, ready)
}

pub proof fn chain_visible_at<N>(
    leases: ChainLeases<N>,
    nodes: Seq<usize>,
    pointers: Map<usize, *mut N>,
    null: *mut N,
    earlier: ThreadView,
    later: ThreadView,
)
    requires chain_matches(leases, nodes, pointers, null, earlier), later.contains(earlier),
    ensures chain_matches(leases, nodes, pointers, null, later),
{
    assert forall|index: int| 0 <= index < nodes.len()
        implies #[trigger] entry_matches(leases, nodes, index, pointers, null, later) by {
        assert(entry_matches(leases, nodes, index, pointers, null, earlier));
        ThreadView::contains_trans(later, earlier, leases[nodes[index]].1.thread_view());
    }
}

pub proof fn add_link<N>(
    leases: ChainLeases<N>,
    nodes: Seq<usize>,
    pointers: Map<usize, *mut N>,
    null: *mut N,
    earlier: ThreadView,
    published: ThreadView,
    address: usize,
    new: LinkLease<N>,
)
    requires
        chain_matches(leases, nodes, pointers, null, earlier),
        address >= 4 && !nodes.contains(address),
        owns_link(new),
        new.0@.node.addr() == address,
        next_pointer(new) == (if nodes.len() == 0 { null } else { pointers[nodes.last()] }),
        published.contains(earlier),
        published.contains(new.1.thread_view()),
    ensures chain_matches(
        leases.insert(address, new), nodes.push(address), pointers.insert(address, new.0@.node), null, published,
    ),
{
    broadcast use vstd::seq_lib::group_seq_properties;
    chain_visible_at(leases, nodes, pointers, null, earlier, published);
    let updated = leases.insert(address, new);
    let order = nodes.push(address);
    let recorded = pointers.insert(address, new.0@.node);
    assert(updated.dom() =~= order.to_set());
    assert forall|index: int| 0 <= index < order.len()
        implies #[trigger] entry_matches(updated, order, index, recorded, null, published) by {
        if index < nodes.len() {
            assert(nodes.contains(nodes[index]));
            assert(entry_matches(leases, nodes, index, pointers, null, published));
            if index > 0 {
                assert(nodes.contains(nodes[index - 1]));
            }
        }
    }
}

pub proof fn remove_last_link<N>(
    leases: ChainLeases<N>,
    nodes: Seq<usize>,
    pointers: Map<usize, *mut N>,
    null: *mut N,
    ready: ThreadView,
)
    requires chain_matches(leases, nodes, pointers, null, ready), nodes.len() > 0, nodes.no_duplicates(),
    ensures
        chain_matches(leases.remove(nodes.last()), nodes.drop_last(), pointers, null, ready),
        nodes.drop_last().no_duplicates(),
{
    broadcast use vstd::seq_lib::group_seq_properties;
    let kept = nodes.drop_last();
    let updated = leases.remove(nodes.last());
    assert(kept.push(nodes.last()) =~= nodes);
    assert forall|first: int, second: int| 0 <= first < kept.len() && 0 <= second < kept.len() && first != second
        implies #[trigger] kept[first] != #[trigger] kept[second] by {
        assert(kept[first] == nodes[first]);
        assert(kept[second] == nodes[second]);
    }
    assert(!kept.contains(nodes.last()));
    assert(updated.dom() =~= kept.to_set());
    assert forall|index: int| 0 <= index < kept.len()
        implies #[trigger] entry_matches(updated, kept, index, pointers, null, ready) by {
        assert(kept.contains(kept[index]));
        assert(entry_matches(leases, nodes, index, pointers, null, ready));
    }
}

} // verus!
