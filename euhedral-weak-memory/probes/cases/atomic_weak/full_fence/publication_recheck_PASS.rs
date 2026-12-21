// expect: verified
use core::sync::atomic::Ordering;
use euhedral_weak_memory::atomic_weak::full_fence::*;
use euhedral_weak_memory::atomic_weak::{AtomicPointsTo, PAtomicWeakBool};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;

verus! {

pub struct AtLocation;

impl InvariantPredicate<CellId, AtomicPointsTo<bool>> for AtLocation {
    open spec fn inv(location: CellId, points_to: AtomicPointsTo<bool>) -> bool {
        points_to.loc() == location
    }
}

type FlagInvariant = ObjectiveInvariant<CellId, AtomicPointsTo<bool>, AtLocation>;

pub struct Flag {
    atomic: PAtomicWeakBool,
    #[allow(dead_code, reason = "the invariant is used only by Verus")]
    invariant: Tracked<FlagInvariant>,
}

impl Flag {
    pub fn new(initial: bool, Ghost(namespace): Ghost<int>) -> (flag: Self)
        ensures
            flag.wf(),
    {
        let (atomic, Tracked(points_to), _, _) = PAtomicWeakBool::new(initial);
        let tracked invariant = FlagInvariant::new(atomic.loc(), points_to, namespace);
        Flag { atomic, invariant: Tracked(invariant) }
    }

    pub closed spec fn wf(&self) -> bool {
        self.atomic.loc() == self.invariant@.constant()
    }

    pub closed spec fn location(&self) -> CellId {
        self.atomic.loc()
    }
}

#[allow(unused_variables, reason = "Verus uses receipts and thread witnesses erased by Rust")]
pub fn publish_and_claim(
    published: &Flag,
    claim: &Flag,
    Tracked(view): Tracked<&mut ViewSeen>,
) -> ((previous, result, publication, attempt, publication_time, attempt_source): (
    bool, Result<bool, bool>, Ghost<Event>, Ghost<Event>, Ghost<nat>, Ghost<nat>,
))
    requires
        published.wf(),
        claim.wf(),
    ensures
        publication@.occurred(),
        attempt@.occurred(),
        publication@.execution() == execution(),
        attempt@.execution() == execution(),
        publication@.kind() == (EventKind::Write {
            location: published.location(), timestamp: publication_time@, seq_cst: true,
        }),
        match result {
            Err(true) => attempt@.kind() == (EventKind::FailedCas {
                location: claim.location(), source: attempt_source@,
            }),
            Err(false) => false,
            Ok(_) => true,
        },
        sequenced_before(publication@, attempt@),
{
    let mut local = LocalOrder::begin();
    let publishing;
    open_atomic_invariant!(published.invariant.borrow().inner() => points_to => {
        let ghost before = points_to.hist();
        publishing = published.atomic.swap_sc_event(
            true, &mut local, Tracked(view), Tracked(&mut points_to),
        );
        assert(before.get_value(publishing.1@.load_timestamp) == Some(publishing.0));
    });
    let (previous, swap, publication, publisher) = publishing;
    let claiming;
    open_atomic_invariant!(claim.invariant.borrow().inner() => points_to => {
        claiming = claim.atomic.compare_exchange_sc_event(
            false, true, &mut local, Tracked(view), Tracked(&mut points_to),
        );
    });
    let (result, update, attempt, contender) = claiming;
    proof {
        publisher.get().agrees(contender.get());
    }
    (previous, result, publication, attempt, Ghost(swap@.load_timestamp + 1), Ghost(update@.load_timestamp))
}

#[allow(unused_variables, reason = "Verus uses receipts and thread witnesses erased by Rust")]
pub fn unlock_and_recheck(
    published: &Flag,
    claim: &Flag,
    Tracked(view): Tracked<&mut ViewSeen>,
    Ghost(publication): Ghost<Event>,
    Ghost(failure): Ghost<Event>,
    Ghost(publication_time): Ghost<nat>,
    Ghost(failed_source): Ghost<nat>,
) -> ((value, unlock_time, recheck_source): (bool, Ghost<nat>, Ghost<nat>))
    requires
        published.wf(),
        claim.wf(),
        publication.occurred(),
        failure.occurred(),
        publication.execution() == execution(),
        failure.execution() == execution(),
        publication.kind() == (EventKind::Write {
            location: published.location(), timestamp: publication_time, seq_cst: true,
        }),
        failure.kind() == (EventKind::FailedCas {
            location: claim.location(), source: failed_source,
        }),
        sequenced_before(publication, failure),
    ensures
        failed_source < unlock_time@ ==> publication_time <= recheck_source@,
{
    let mut local = LocalOrder::begin();
    let unlocking;
    open_atomic_invariant!(claim.invariant.borrow().inner() => points_to => {
        unlocking = claim.atomic.store_event(
            false, Ordering::Release, &mut local, Tracked(view), Tracked(&mut points_to),
        );
    });
    let (store, unlock, releasing) = unlocking;
    let (barrier, fencing) = fence_sc(&mut local, Tracked(view));
    let rechecking;
    open_atomic_invariant!(published.invariant.borrow().inner() => points_to => {
        rechecking = published.atomic.load_sc_event(
            &mut local, Tracked(view), Tracked(&points_to),
        );
    });
    let (value, load, recheck, rechecking) = rechecking;
    proof {
        let tracked fencing = fencing.get();
        releasing.get().agrees(fencing);
        fencing.agrees(rechecking.get());
    }
    proof {
        if failed_source < store@.timestamp {
            recheck_after_publication(
                publication, failure, unlock@, barrier@, recheck@, published.location(),
                claim.location(), publication_time, failed_source, store@.timestamp, load@.timestamp,
            );
        }
    }
    (value, Ghost(store@.timestamp), Ghost(load@.timestamp))
}

} // verus!
