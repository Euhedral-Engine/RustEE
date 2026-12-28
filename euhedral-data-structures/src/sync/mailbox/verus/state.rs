// verus: proven
//! The most recent atomic write owns the current box, with its release view.

use super::boxes::BoxLease;
use super::head::Frontier;
use super::history::MailboxHistory;
use euhedral_weak_memory::atomic_weak::{AtomicHistory, AtomicPointsTo, group_view_history};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt};
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVarAuth;
use vstd::tokens::InstanceId;

verus! {

pub type Lease<T> = (BoxLease<T>, GhostVarAuth<Ghost<T>>);

pub open spec fn occupant<T>(lease: Option<Lease<T>>) -> Option<Loc> {
    if lease.is_some() { Some(lease.unwrap().1.id()) } else { None }
}

pub open spec fn owns<T>(lease: Option<Lease<T>>, pointer: *mut T) -> bool {
    if lease.is_some() {
        let (live, auth) = lease.unwrap();
        &&& pointer.addr() != 0
        &&& pointer == live.pointer()
        &&& auth@@ == live.value()
    } else {
        pointer.addr() == 0
    }
}

type Key<T> = (CellId, InstanceId, Ghost<*mut T>, Loc);
type Slot<T> = ((AtomicPointsTo<*mut T>, (MailboxHistory::tip, MailboxHistory::writes)), (Option<ViewAt<Lease<T>>>, Frontier));
pub type Invariant<T> = ObjectiveInvariant<Key<T>, Slot<T>, Predicate>;
pub struct Predicate;

pub open spec fn indexed<T>(history: AtomicHistory<*mut T>, writes: Map<nat, Option<Loc>>) -> bool {
    &&& forall|stamp: nat| #[trigger] history.contains_timestamp(stamp) ==> writes.dom().contains(stamp)
    &&& forall|stamp: nat| #[trigger] writes.dom().contains(stamp) ==> {
        &&& history.contains_timestamp(stamp)
        &&& writes[stamp].is_none() == (history.value(stamp).addr() == 0)
    }
}

impl<T> InvariantPredicate<Key<T>, Slot<T>> for Predicate {
    open spec fn inv(key: Key<T>, state: Slot<T>) -> bool {
        let ((point, (tip, writes)), (slot, frontier)) = state;
        let history = point.hist();
        let at = tip.value();
        let lease = if slot.is_some() { Some(slot.unwrap().value()) } else { None };
        &&& key.0 == point.loc()
        &&& key.1 == tip.instance_id()
        &&& key.1 == writes.instance_id()
        &&& key.2@.addr() == 0
        &&& key.3 == frontier.id()
        &&& frontier@.is_some() ==> frontier@.unwrap() == (at, occupant(lease))
        &&& history.is_max_timestamp(at)
        &&& indexed(history, writes.value())
        &&& writes.value()[at] == occupant(lease)
        &&& owns(lease, history.value(at))
        &&& slot.is_some() ==> {
            &&& history.thread_view(at).contains(slot.unwrap().thread_view())
            &&& slot.unwrap().thread_view().contains(slot.unwrap().value().0.initialized_at())
        }
    }
}

pub proof fn append_write<T>(
    history: AtomicHistory<*mut T>,
    writes: Map<nat, Option<Loc>>,
    stamp: nat,
    pointer: *mut T,
    message: ThreadView,
    id: Option<Loc>,
)
    requires
        indexed(history, writes),
        !history.contains_timestamp(stamp),
        id.is_none() == (pointer.addr() == 0),
    ensures indexed(history.insert(stamp, pointer, message), writes.insert(stamp, id)),
{
    broadcast use group_view_history;
    let next = history.insert(stamp, pointer, message);
    assert forall|at: nat| #[trigger] next.contains_timestamp(at)
        implies writes.insert(stamp, id).dom().contains(at) by {
        if at != stamp {
            assert(history.contains_timestamp(at));
        }
    }
    assert forall|at: nat| #[trigger] writes.insert(stamp, id).dom().contains(at) implies {
        &&& next.contains_timestamp(at)
        &&& writes.insert(stamp, id)[at].is_none() == (next.value(at).addr() == 0)
    } by {
        if at != stamp {
            assert(history.contains_timestamp(at));
            assert(next.value(at) == history.value(at));
        }
    }
}

} // verus!
