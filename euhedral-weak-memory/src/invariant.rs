//! An atomic invariant that only objective values may enter, and a one-thread cell whose invariant is in a namespace the
//! caller chooses.

use crate::thread_view::Objective;
use vstd::cell::CellId;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, LocalInvariant};
use vstd::open_local_invariant;
use vstd::predicate::Predicate;
use vstd::prelude::*;

verus! {

/// An atomic invariant whose contents are objective: they hold the same for every thread's view. Open it with vstd's
/// `open_atomic_invariant!` on [`inner`](Self::inner): `open_atomic_invariant!(x.inner() => g => { .. })`.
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

    /// The vstd invariant, to open it. This is the only way out, so the invariant is opened only through an objective
    /// one. (A macro of our own cannot do it: `verus!` rewrites the body of `open_atomic_invariant!` by its name only.)
    #[doc(hidden)]
    pub proof fn inner(tracked &self) -> (tracked inv: &AtomicInvariant<K, V, Pred>)
        ensures
            inv.constant() == self.constant(),
            inv.namespace() == self.namespace(),
    {
        &self.inv
    }
}

/// A cell for one thread (it is not `Sync`) whose value always satisfies a predicate. Unlike vstd's `InvCell`, its
/// invariant is in the namespace given to [`new`](Self::new), and [`replace`](Self::replace) declares that it opens only
/// that one and cannot unwind, so a caller with invariants of its own open can use it.
#[verifier::accept_recursive_types(T)]
pub struct NamespacedCell<T, Pred> {
    pcell: PCell<T>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    perm_inv: Tracked<LocalInvariant<(Pred, CellId), PointsTo<T>, NamespacedCellPred>>,
}

/// The cell's invariant: its value satisfies the predicate and the permission is the cell's.
pub struct NamespacedCellPred {}

impl<T, Pred: Predicate<T>> InvariantPredicate<(Pred, CellId), PointsTo<T>> for NamespacedCellPred {
    closed spec fn inv(k: (Pred, CellId), perm: PointsTo<T>) -> bool {
        &&& k.0.predicate(*perm.value())
        &&& k.1 == perm.id()
    }
}

impl<T, Pred> NamespacedCell<T, Pred> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.perm_inv@.constant().1 == self.pcell.id()
    }

    pub closed spec fn predicate(&self) -> Pred {
        self.perm_inv@.constant().0
    }

    pub closed spec fn namespace(&self) -> int {
        self.perm_inv@.namespace()
    }
}

impl<T, Pred: Predicate<T>> NamespacedCell<T, Pred> {
    /// A cell holding `value`, whose invariant is in namespace `ns`.
    pub fn new(value: T, Ghost(pred): Ghost<Pred>, Ghost(ns): Ghost<int>) -> (cell: Self)
        requires
            pred.predicate(value),
        ensures
            cell.predicate() == pred,
            cell.namespace() == ns,
        opens_invariants none
        no_unwind
    {
        let (pcell, Tracked(perm)) = PCell::new(value);
        let tracked perm_inv = LocalInvariant::new((pred, pcell.id()), perm, ns);
        NamespacedCell { pcell, perm_inv: Tracked(perm_inv) }
    }

    /// Puts `value` in the cell and returns the value it held.
    pub fn replace(&self, value: T) -> (old: T)
        requires
            self.predicate().predicate(value),
        ensures
            self.predicate().predicate(old),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let old;
        open_local_invariant!(self.perm_inv.borrow() => perm => {
            old = self.pcell.replace(Tracked(&mut perm), value);
        });
        old
    }
}

} // verus!
