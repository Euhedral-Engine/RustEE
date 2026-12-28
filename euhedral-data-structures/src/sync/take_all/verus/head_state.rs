// verus: proven
//! Connects the atomic head's history to the current generation and pushed list.

use super::Sealed;
use super::epoch_access::EpochAccess;
use super::epochs::{HeadVersions, epoch_history, epoch_pointers, has_seen, versions_match};
use super::links::{ChainLeases, chain_matches};
use super::order::{StackOrder, StackState};
use super::permission::Custody;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::raw_ptr::Provenance;
use vstd::resource::Loc;
use vstd::tokens::InstanceId;

verus! {

pub ghost struct HeadFacts<N> {
    pub tip: nat,
    pub pointers: Map<usize, *mut N>,
}

pub open spec fn sealed_address(reason: Sealed) -> usize {
    if reason == Sealed::Delivered { 1 } else { 2 }
}

pub open spec fn pointer_origins<N>(pointers: Map<usize, *mut N>, origins: Map<usize, Provenance>) -> bool {
    &&& pointers.dom() =~= origins.dom()
    &&& forall|address: usize| #[trigger] pointers.dom().contains(address)
        ==> pointers[address].addr() == address && pointers[address]@.provenance == origins[address]
}

pub open spec fn sealed_history<N>(
    history: euhedral_weak_memory::atomic_weak::AtomicHistory<*mut N>,
    begin: nat,
    tip: nat,
    sealed: Option<(Sealed, nat, nat)>,
) -> bool {
    forall|stamp: nat| #[trigger] history.contains_timestamp(stamp) && begin <= stamp && (
        history.value(stamp).addr() == 1 || history.value(stamp).addr() == 2
    ) ==> stamp == tip && sealed.is_some() && sealed.unwrap().1 == stamp && history.value(stamp).addr() == sealed_address(sealed.unwrap().0)
}

pub type HeadKey<N> = (CellId, InstanceId, InstanceId, InstanceId, Ghost<*mut N>, Loc);
pub type EpochState = ((EpochAccess::publication, EpochAccess::next), ((EpochAccess::active, EpochAccess::frozen), EpochAccess::pending));
pub type HeadState<N> = (
    (
        AtomicPointsTo<*mut N>,
        ((StackOrder::current, (StackOrder::outstanding, StackOrder::next_seal)), (HeadVersions::written, (EpochState, Ghost<HeadFacts<N>>))),
    ),
    (ChainLeases<N>, Custody),
);

pub type HeadInvariant<N> = ObjectiveInvariant<HeadKey<N>, HeadState<N>, HeadPredicate>;
pub struct HeadPredicate;

impl<N: super::Linked> InvariantPredicate<HeadKey<N>, HeadState<N>> for HeadPredicate {
    open spec fn inv(key: HeadKey<N>, state: HeadState<N>) -> bool {
        let ((atomic, ((order, (offers, next_seal)), (versions, (epoch_state, facts)))), (leases, (authority, reset_owner))) = state;
        let ((publication, next), ((active, frozen), pending)) = epoch_state;
        let epoch = publication.value();
        let current = order.value();
        let hist = atomic.hist();
        let top = hist.value(facts@.tip);
        &&& key.0 == atomic.loc()
        &&& key.1 == order.instance_id()
        &&& key.1 == offers.instance_id()
        &&& key.1 == next_seal.instance_id()
        &&& key.2 == versions.instance_id()
        &&& key.3 == publication.instance_id()
        &&& key.3 == next.instance_id()
        &&& key.3 == active.instance_id()
        &&& key.3 == frozen.instance_id()
        &&& key.3 == pending.instance_id()
        &&& pending.value() == offers.value().len()
        &&& frozen.value().is_some() ==> {
            &&& frozen.value().unwrap().0 == facts@.tip
            &&& has_seen(atomic, frozen.value().unwrap().1, facts@.tip)
            &&& offers.value().is_empty()
            &&& (current.sealed.is_some() || current.pushed.len() == 0)
        }
        &&& key.5 == authority.id()
        &&& authority@.epoch_id == key.3
        &&& authority@.publication == epoch
        &&& authority@.frozen == frozen.value().is_some()
        &&& authority@.frozen == reset_owner.is_some()
        &&& reset_owner.is_some() ==> {
            let (owner, (issued, free)) = reset_owner.unwrap();
            &&& owner.id() == key.5
            &&& owner@ == authority@
            &&& issued.instance_id() == key.3
            &&& issued.value() == 2
            &&& free.instance_id() == key.3
            &&& free.count() == 2
        }
        &&& authority@.solo.is_some() ==> {
            let solo = authority@.solo.unwrap();
            &&& solo.order == current
            &&& solo.tip == facts@.tip
            &&& active.value().subset_of(solo.users())
            &&& solo.pending == offers.value()
        }
        &&& key.4@.addr() == 0
        &&& current.generation == epoch.generation
        &&& has_seen(atomic, epoch.publication_view, epoch.first_write)
        &&& epoch_history(hist, epoch.first_write, facts@.tip)
        &&& hist.value(epoch.first_write) == key.4@
        &&& versions_match(versions.value(), hist)
        &&& epoch_pointers(hist, epoch.first_write, facts@.pointers, key.4@)
        &&& sealed_history(hist, epoch.first_write, facts@.tip, current.sealed)
        &&& facts@.pointers.dom() =~= current.pushed.to_set()
        &&& pointer_origins(facts@.pointers, current.origins)
        &&& forall|address: usize| #[trigger] leases.dom().contains(address)
            ==> {
                &&& current.linked.contains(leases[address].0@.cell)
                &&& current.fields.dom().contains(address)
                &&& current.fields[address] == leases[address].0@.cell
            }
        &&& if current.sealed.is_some() {
            leases.dom().is_empty()
        } else {
            chain_matches(leases, current.pushed, facts@.pointers, key.4@, hist.thread_view(facts@.tip))
        }
        &&& if current.sealed.is_some() {
            &&& top.addr() == sealed_address(current.sealed.unwrap().0)
            &&& current.sealed.unwrap().1 == facts@.tip
        } else if current.pushed.len() == 0 {
            top == key.4@
        } else {
            &&& top.addr() == current.pushed.last()
            &&& top.addr() >= 4
            &&& facts@.pointers[top.addr()] == top
        }
    }
}

pub(super) proof fn record_sealed_history<N>(
    before: euhedral_weak_memory::atomic_weak::AtomicHistory<*mut N>,
    begin: nat,
    tip: nat,
    written: *mut N,
    published: euhedral_weak_memory::thread_view::ThreadView,
    sealed: Option<(Sealed, nat, nat)>,
)
    requires
        sealed_history(before, begin, tip, None),
        before.is_max_timestamp(tip),
        if sealed.is_some() {
            written.addr() == sealed_address(sealed.unwrap().0) && sealed.unwrap().1 == tip + 1
        } else {
            written.addr() != 1 && written.addr() != 2
        },
    ensures sealed_history(
        before.insert(tip + 1, written, published), begin, tip + 1,
        sealed,
    ),
{
    broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
    let after = before.insert(tip + 1, written, published);
    assert forall|stamp: nat| #[trigger] after.contains_timestamp(stamp) && begin <= stamp && (
        after.value(stamp).addr() == 1 || after.value(stamp).addr() == 2
    ) implies stamp == tip + 1 && sealed.is_some() && sealed.unwrap().1 == stamp && after.value(stamp).addr() == sealed_address(sealed.unwrap().0) by {
        if stamp != tip + 1 {
            assert(before.contains_timestamp(stamp));
            assert(after.value(stamp) == before.value(stamp));
        }
    }
}

pub proof fn extend_pointer_index<N>(
    old: euhedral_weak_memory::atomic_weak::AtomicHistory<*mut N>,
    begin: nat,
    tip: nat,
    pointers: Map<usize, *mut N>,
    revised: Map<usize, *mut N>,
    null: *mut N,
    next: *mut N,
    published: euhedral_weak_memory::thread_view::ThreadView,
)
    requires
        epoch_pointers(old, begin, pointers, null),
        old.is_max_timestamp(tip),
        begin <= tip,
        forall|address: usize| #[trigger] pointers.dom().contains(address)
            ==> revised.dom().contains(address) && revised[address] == pointers[address],
        if next.addr() == 0 {
            next == null
        } else if next.addr() >= 4 {
            revised.dom().contains(next.addr()) && revised[next.addr()] == next
        } else {
            next.addr() == 1 || next.addr() == 2
        },
    ensures epoch_pointers(old.insert(tip + 1, next, published), begin, revised, null),
{
    broadcast use euhedral_weak_memory::atomic_weak::group_view_history;
    let history = old.insert(tip + 1, next, published);
    assert forall|at: nat| #[trigger] history.contains_timestamp(at) && begin <= at implies {
        let pointer = history.value(at);
        if pointer.addr() == 0 {
            pointer == null
        } else if pointer.addr() >= 4 {
            revised.dom().contains(pointer.addr()) && revised[pointer.addr()] == pointer
        } else {
            pointer.addr() == 1 || pointer.addr() == 2
        }
    } by {
        if at != tip + 1 {
            assert(old.contains_timestamp(at));
            assert(history.value(at) == old.value(at));
        }
    }
}

} // verus!
