// verus: proven
//! Exclusive link ownership and the exact intrusive chain.

use super::{LinkWord, Linked};
use crate::box_lease::BoxLease;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::frac::FracGhost;

verus! {

pub ghost struct LinkBinding<N> {
    pub node: *mut N,
    pub cell: Loc,
}

/// The owner of the actual allocation travels with the field permission.
/// Its pointer and cell are projections of that allocation, never caller-chosen labels.
#[verifier::reject_recursive_types(N)]
pub tracked struct NodeLease<N> {
    tracked live: BoxLease<N>,
}

impl<N: Linked> NodeLease<N> {
    pub closed spec fn pointer(&self) -> *mut N { self.live.pointer() }
    pub closed spec fn value(&self) -> N { self.live.value() }
    pub closed spec fn initialized_at(&self) -> ThreadView { self.live.initialized_at() }

    /// A node's address and selector come from its live storage.
    pub(crate) proof fn from_storage(tracked live: BoxLease<N>) -> (tracked owner: Self)
        ensures
            owner.pointer() == live.pointer(),
            owner.value() == live.value(),
            owner.initialized_at() == live.initialized_at(),
    {
        Self { live }
    }

    /// The allocator recovers the original permission only after the list gives it back.
    pub(crate) proof fn into_storage(tracked self) -> (tracked live: BoxLease<N>)
        ensures
            live.pointer() == self.pointer(),
            live.value() == self.value(),
            live.initialized_at() == self.initialized_at(),
    {
        self.live
    }
}

impl<N: Linked> View for NodeLease<N> {
    type V = LinkBinding<N>;

    open spec fn view(&self) -> LinkBinding<N> {
        LinkBinding { node: self.pointer(), cell: self.value().link_id() }
    }
}

pub type LinkLease<N> = (Ghost<LinkBinding<N>>, (ViewAt<FracGhost<LinkWord<N>>>, ViewAt<NodeLease<N>>));
pub type ChainLeases<N> = Map<usize, LinkLease<N>>;
pub type TakenLinks<N> = (Ghost<(Seq<usize>, Map<usize, *mut N>)>, ChainLeases<N>, ViewSeen);

pub open spec fn owns_link<N: Linked>(lease: LinkLease<N>) -> bool {
    &&& lease.0@ == lease.1.1.value()@
    &&& lease.0@.cell == lease.1.0.value().id()
    &&& lease.1.0.thread_view().contains(lease.1.1.thread_view())
    &&& lease.1.0.value().frac() == 1real
    &&& lease.1.0.thread_view().contains(lease.1.1.value().initialized_at())
}

pub open spec fn next_pointer<N>(lease: LinkLease<N>) -> *mut N {
    lease.1.0.value()@.0
}

pub open spec fn entry_matches<N: Linked>(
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
    &&& ready.contains(lease.1.0.thread_view())
}

pub open spec fn chain_matches<N: Linked>(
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

pub proof fn chain_visible_at<N: Linked>(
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
        ThreadView::contains_trans(later, earlier, leases[nodes[index]].1.0.thread_view());
    }
}

pub proof fn add_link<N: Linked>(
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
        published.contains(new.1.0.thread_view()),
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

pub proof fn remove_last_link<N: Linked>(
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
