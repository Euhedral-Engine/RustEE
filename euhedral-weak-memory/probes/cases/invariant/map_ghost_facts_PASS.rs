// expect: verified
// Shared tracked maps may carry ghost facts about a view.
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::invariant::{InvariantPredicate, OpenInvariantCredit};
use vstd::open_atomic_invariant_in_proof;
use vstd::prelude::*;

verus! {

type Journal = Map<nat, (Ghost<ViewSeen>, Option<Ghost<nat>>)>;

pub struct Pred;

impl InvariantPredicate<ThreadView, Journal> for Pred {
    open spec fn inv(published: ThreadView, journal: Journal) -> bool {
        journal.dom().contains(0) && journal[0].0@@ == published
    }
}

proof fn observe(
    tracked shared: &ObjectiveInvariant<ThreadView, Journal, Pred>,
    tracked credit: OpenInvariantCredit,
) -> (view: ThreadView)
    ensures view == shared.constant(),
    opens_invariants [shared.namespace()]
{
    let observation;
    open_atomic_invariant_in_proof!(credit => shared.inner() => journal => {
        let tracked record = journal.tracked_borrow(0);
        observation = record.0@@;
    });
    observation
}

} // verus!
