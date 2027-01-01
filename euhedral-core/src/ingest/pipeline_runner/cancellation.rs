// verus: proven
//! The cancellation publisher and the drain holder both try to discard queued chains.

use core::sync::atomic::Ordering;
#[cfg(verus_keep_ghost)]
use euhedral_data_structures::sync::{ClaimCell, FailedRead, ReleasedMessage};
use euhedral_weak_memory::atomic_weak::full_fence::{Event, LocalOrder};
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::atomic_weak::full_fence::{
    EventKind, execution, recheck_after_publication, records, sequenced_before,
};
use euhedral_weak_memory::atomic_weak::*;
use euhedral_weak_memory::invariant::ObjectiveInvariant;
#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::ThreadView;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::thread::IsThread;

verus! {

broadcast use group_view_history;

type Observation = (bool, Ghost<(Event, nat)>, Tracked<IsThread>);
type Publication = (Ghost<(Event, nat)>, Observation);
type Key = (AtomicPointsTo<bool>, nat);
struct Protocol;

impl InvariantPredicate<Key, AtomicPointsTo<bool>> for Protocol {
    closed spec fn inv(k: Key, state: AtomicPointsTo<bool>) -> bool {
        let h = state.hist();
        &&& state.loc() == k.0.loc()
        &&& h.get_value(k.1) == Some(false)
        &&& forall|t: nat| #[trigger] h.contains_timestamp(t) ==> h.value(t) == (t > k.1)
    }
}

pub(super) struct Cancellation {
    ready: PAtomicWeakBool,
    #[allow(dead_code, reason = "erased flag history")]
    inv: Tracked<ObjectiveInvariant<Key, AtomicPointsTo<bool>, Protocol>>,
}

impl Cancellation {
    #[verifier::type_invariant]
    closed spec fn linked(&self) -> bool {
        self.ready.loc() == self.inv@.constant().0.loc()
    }

    pub(super) closed spec fn known(&self, view: ThreadView) -> bool {
        let key = self.inv@.constant();
        key.0.get_timestamp(view).is_some() && key.0.get_timestamp(view).unwrap() >= key.1
    }

    pub(super) proof fn known_later(&self, before: ThreadView, after: ThreadView)
        requires self.known(before), after.contains(before),
        ensures self.known(after),
    {
        self.inv@.constant().0.get_timestamp_monotonic(after, before);
    }

    pub(super) closed spec fn enabled(&self, view: ThreadView) -> bool {
        let key = self.inv@.constant();
        key.0.get_timestamp(view).is_some() && key.0.get_timestamp(view).unwrap() > key.1
    }

    pub(super) closed spec fn published(&self, event: Event, t: nat) -> bool {
        &&& event.occurred() && event.execution() == execution()
        &&& event.kind() == (EventKind::Write { location: self.ready.loc(), timestamp: t, seq_cst: true })
        &&& t > self.inv@.constant().1
    }

    pub(super) closed spec fn observed(&self, event: Event, t: nat, ready: bool) -> bool {
        &&& event.occurred() && event.execution() == execution()
        &&& event.kind() == (EventKind::Load { location: self.ready.loc(), source: t })
        &&& ready == (t > self.inv@.constant().1)
    }

    pub(super) fn new() -> (out: (Self, Tracked<ViewSeen>))
        ensures out.0.known(out.1@@), !out.0.enabled(out.1@@),
    {
        let (ready, Tracked(points), seen, Ghost(first)) = PAtomicWeakBool::new(false);
        let ghost key = (points, first);
        proof {
            let h = points.hist();
            assert forall|t: nat| #[trigger] h.contains_timestamp(t) implies t == first by {
                assert(h.contains_timestamp(first));
            }
            assert(Protocol::inv(key, points));
        }
        let tracked inv = ObjectiveInvariant::<_, _, Protocol>::new(key, points, 0);
        (Self { ready, inv: Tracked(inv) }, seen)
    }

    #[inline]
    pub(super) fn publish_and_check(&self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> (out: Publication)
        requires self.known(old(view)@),
        ensures
            final(view)@.contains(old(view)@),
            self.published(out.0@.0, out.0@.1),
            out.1.0, self.observed(out.1.1@.0, out.1.1@.1, true),
            sequenced_before(out.0@.0, out.1.1@.0),
            final(order).last() == Some(out.1.1@.0),
            out.1.1@.0.thread() == out.1.2@@,
    {
        proof { use_type_invariant(self); }
        let tracked thread;
        let ghost receipt;
        open_atomic_invariant!(self.inv.borrow().inner() => points => {
            let ghost key = self.inv@.constant();
            let ghost before = points.hist();
            proof { key.0.get_timestamp_loc(points, view@); }
            let (Ghost(store), Ghost(event), Tracked(id)) = self.ready.store_event(
                true, Ordering::SeqCst, order, Tracked(view), Tracked(&mut points),
            );
            proof {
                let t = store.timestamp;
                assert(t > key.1);
                key.0.get_timestamp_loc(points, view@);
                let h = points.hist();
                assert forall|u: nat| #[trigger] h.contains_timestamp(u) implies h.value(u) == (u > key.1) by {
                    if u != t {
                        assert(before.contains_timestamp(u));
                        assert(h.value(u) == before.value(u));
                    }
                }
                thread = id;
                receipt = (event, t);
                assert(Protocol::inv(key, points));
            }
        });
        let observed = self.recheck(order, Tracked(view));
        proof { thread.agrees(observed.2.get()); }
        (Ghost(receipt), observed)
    }

    #[inline]
    pub(super) fn recheck(&self, order: &mut LocalOrder, Tracked(view): Tracked<&mut ViewSeen>)
        -> (out: Observation)
        ensures
            final(view)@.contains(old(view)@),
            records(*old(order), *final(order), out.2@, out.1@.0),
            self.observed(out.1@.0, out.1@.1, out.0),
            self.enabled(old(view)@) ==> out.0,
    {
        proof { use_type_invariant(self); }
        let tracked thread;
        let ghost receipt;
        let ready;
        open_atomic_invariant!(self.inv.borrow().inner() => points => {
            proof { self.inv@.constant().0.get_timestamp_loc(points, view@); }
            let (value, Ghost(load), Ghost(event), Tracked(id)) =
                self.ready.load_sc_event(order, Tracked(view), Tracked(&points));
            ready = value;
            proof {
                assert(points.hist().get_value(load.timestamp) == Some(value));
                assert(points.hist().contains_timestamp(load.timestamp));
                thread = id;
                receipt = (event, load.timestamp);
            }
        });
        (ready, Ghost(receipt), Tracked(thread))
    }

    /// If a failed claim read the old holder, that holder's fenced recheck sees publication.
    pub(super) proof fn holder_observes_cancellation<T>(
        &self, cell: &ClaimCell<T>, write: Event, failure: Event, release: Event,
        fence: Event, load: Event, miss: FailedRead, released: ReleasedMessage,
        published: nat, read: nat, ready: bool,
    )
        requires
            self.published(write, published), self.observed(load, read, ready),
            cell.witnesses_failure(miss, failure), cell.witnesses_release(released, release),
            fence.occurred(), fence.execution() == execution(), fence.kind() == EventKind::Fence,
            sequenced_before(write, failure), sequenced_before(release, fence), sequenced_before(fence, load),
            miss.element() < released.element().stamp,
        ensures ready,
    {
        cell.failure_witness_identity(miss, failure);
        cell.release_witness_identity(released, release);
        recheck_after_publication(write, failure, release, fence, load, self.ready.loc(), cell.location(),
            published, miss.element(), released.element().stamp, read);
    }

    #[inline]
    pub(super) fn discard_if_ready(&self, discard: impl FnOnce())
        -> (out: (bool, Ghost<(Event, nat)>))
        requires discard.requires(()),
        ensures self.observed(out.1@.0, out.1@.1, out.0), out.0 ==> discard.ensures((), ()),
    {
        let tracked mut view = ViewSeen::new();
        let mut order = LocalOrder::begin();
        let result = self.recheck(&mut order, Tracked(&mut view));
        if result.0 { discard(); }
        (result.0, result.1)
    }
}

} // verus!
