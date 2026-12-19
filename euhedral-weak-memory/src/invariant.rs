//! An atomic invariant that only objective values may enter.

use crate::thread_view::Objective;
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::prelude::*;

verus! {

/// An atomic invariant whose contents are objective: they hold the same for every thread's view. Open it with
/// [`open_objective_invariant!`](crate::open_objective_invariant).
#[allow(dead_code, reason = "read only by the proofs")]
pub tracked struct ObjectiveInvariant<K, V: Objective, Pred> {
    inv: AtomicInvariant<K, V, Pred>,
}

impl<K, V: Objective, Pred: InvariantPredicate<K, V>> ObjectiveInvariant<K, V, Pred> {
    pub closed spec fn constant(&self) -> K {
        self.inv.constant()
    }

    pub closed spec fn namespace(&self) -> int {
        self.inv.namespace()
    }

    pub proof fn new(k: K, tracked v: V, ns: int) -> (tracked i: Self)
        requires
            Pred::inv(k, v),
        ensures
            i.constant() == k,
            i.namespace() == ns,
    {
        ObjectiveInvariant { inv: AtomicInvariant::new(k, v, ns) }
    }

    /// The vstd invariant, for [`open_objective_invariant!`](crate::open_objective_invariant) only.
    #[doc(hidden)]
    pub proof fn inner(tracked &self) -> (tracked inv: &AtomicInvariant<K, V, Pred>)
        ensures
            inv.constant() == self.constant(),
            inv.namespace() == self.namespace(),
    {
        &self.inv
    }
}

} // verus!

/// Opens an [`ObjectiveInvariant`](crate::invariant::ObjectiveInvariant) for the length of the block, as vstd's
/// `open_atomic_invariant!` does for an `AtomicInvariant`.
#[macro_export]
macro_rules! open_objective_invariant {
    ($e:expr => $g:ident => $body:block) => {
        ::vstd::invariant::open_atomic_invariant!($e.inner() => $g => $body)
    };
}
