// verus: proven
//! The first publication of the fired flag and the sources read by its rechecks.

use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::PAtomicWeakBool;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::EventKind;
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::ViewSeen;
#[cfg(verus_keep_ghost)]
use vstd::cell::CellId;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::fired_history::fire_history;
use super::{FireInvariant, IsThread};

verus! {

pub(super) struct FiredFlag {
    atomic: PAtomicWeakBool,
    #[allow(dead_code, reason = "the invariant is used only by Verus")]
    inv: Tracked<FireInvariant>,
}

impl FiredFlag {
    pub closed spec fn wf(&self) -> bool {
        self.inv@.constant().0 == self.loc()
    }

    pub closed spec fn namespace(&self) -> int {
        self.inv@.namespace()
    }

    pub closed spec fn loc(&self) -> CellId {
        self.atomic.loc()
    }

    pub closed spec fn initial(&self) -> nat {
        self.inv@.constant().1
    }

    #[inline]
    pub(super) const fn new(Ghost(namespace): Ghost<int>) -> (flag: Self)
        ensures
            flag.wf(),
            flag.namespace() == namespace,
    {
        broadcast use group_view_history;
        let (atomic, Tracked(points_to), Tracked(view), Ghost(initial)) = PAtomicWeakBool::new(false);
        proof {
            let ghost history = points_to.hist();
            assert(history.get(initial) == Some((false, view@)));
            assert forall|t: nat| #[trigger] history.get_value(t) == Some(false)
                implies t == initial by {
                assert(history.get(t).is_some());
            }
        }
        let tracked inv = FireInvariant::new((atomic.loc(), initial), points_to, namespace);
        FiredFlag { atomic, inv: Tracked(inv) }
    }

    #[inline]
    pub(super) fn publish(
        &self,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((already, publication, thread): (bool, Ghost<Event>, Tracked<IsThread>))
        requires self.wf(),
        ensures
            publication@.occurred(),
            publication@.thread() == thread@@,
            final(local).last() == Some(publication@),
            publication@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            old(local).last().is_some() && old(local).last().unwrap().thread() == publication@.thread()
                ==> euhedral_weak_memory::atomic_weak::full_fence::sequenced_before(
                    old(local).last().unwrap(), publication@,
                ),
            match publication@.kind() {
                EventKind::Write { location, timestamp, seq_cst } =>
                    location == self.loc() && seq_cst
                    && (!already ==> timestamp == self.initial() + 1)
                    && (already ==> self.initial() + 1 < timestamp),
                _ => false,
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let already;
        let publication;
        let thread;
        open_atomic_invariant!(self.inv.borrow().inner() => points_to => {
            let ghost before = points_to.hist();
            let (previous, Ghost(update), written, witness) = self.atomic.swap_sc_event(
                true, local, Tracked(view), Tracked(&mut points_to),
            );
            proof {
                let ghost source = update.load_timestamp;
                assert(fire_history(before, self.initial()));
                assert(before.get_value(source) == Some(previous));
                assert(before.get(source).is_some());
                assert(before.contains_timestamp(source));
                if previous {
                    assert(self.initial() < source);
                } else {
                    assert(source == self.initial());
                }
                let ghost after = points_to.hist();
                assert forall|t: nat| #[trigger] after.contains_timestamp(t)
                    implies self.initial() <= t by {
                    if t != source + 1 {
                        assert(before.contains_timestamp(t));
                    }
                }
                assert forall|t: nat| #[trigger] after.get_value(t) == Some(false)
                    implies t == self.initial() by {
                    assert(t != source + 1);
                    assert(before.get_value(t) == Some(false));
                }
            }
            already = previous;
            publication = written;
            thread = witness;
        });
        (already, publication, thread)
    }

    #[inline]
    pub(super) fn recheck(
        &self,
        local: &mut LocalOrder,
        Tracked(view): Tracked<&mut ViewSeen>,
    ) -> ((fired, read, thread): (bool, Ghost<Event>, Tracked<IsThread>))
        requires self.wf(),
        ensures
            read@.occurred(),
            read@.thread() == thread@@,
            final(local).last() == Some(read@),
            read@.execution() == euhedral_weak_memory::atomic_weak::full_fence::execution(),
            old(local).last().is_some() && old(local).last().unwrap().thread() == read@.thread()
                ==> euhedral_weak_memory::atomic_weak::full_fence::sequenced_before(
                    old(local).last().unwrap(), read@,
                ),
            match read@.kind() {
                EventKind::Load { location, source } => location == self.loc() && (fired == (self.initial() < source)),
                _ => false,
            },
        opens_invariants [self.namespace()]
        no_unwind
    {
        broadcast use group_view_history;
        let fired;
        let read;
        let thread;
        open_atomic_invariant!(self.inv.borrow().inner() => points_to => {
            let (value, Ghost(load), observed, witness) = self.atomic.load_sc_event(
                local, Tracked(view), Tracked(&points_to),
            );
            proof {
                let ghost history = points_to.hist();
                assert(fire_history(history, self.initial()));
                assert(history.get_value(load.timestamp) == Some(value));
                assert(history.get(load.timestamp).is_some());
                assert(history.contains_timestamp(load.timestamp));
                if value {
                    assert(self.initial() < load.timestamp);
                } else {
                    assert(load.timestamp == self.initial());
                }
            }
            fired = value;
            read = observed;
            thread = witness;
        });
        (fired, read, thread)
    }

    #[inline]
    pub(super) fn hint(&self) -> bool
        requires self.wf(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        let tracked mut view = ViewSeen::new();
        let fired;
        open_atomic_invariant!(self.inv.borrow().inner() => points_to => {
            let (value, _) = self.atomic.load(Ordering::Relaxed, Tracked(&mut view), Tracked(&points_to));
            fired = value;
        });
        fired
    }
}

} // verus!
