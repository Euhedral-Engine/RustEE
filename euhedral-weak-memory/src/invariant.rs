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

/// A cell for one thread (it is not `Sync`) whose value, with the ghost state kept beside it, always satisfies a
/// predicate. Unlike vstd's `InvCell`, its invariant is in the namespace given to [`new`](Self::new), and
/// [`replace`](Self::replace) declares that it opens only that one and cannot unwind, so a caller with invariants of its
/// own open can use it. The value is `Copy`: the cell never drops it.
#[verifier::accept_recursive_types(T)]
#[verifier::accept_recursive_types(G)]
pub struct NamespacedCell<T: Copy, G, Pred> {
    pcell: PCell<T>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    perm_inv: Tracked<CellInvariant<T, G, Pred>>,
}

/// The invariant that keeps a cell's permission and ghost state.
type CellInvariant<T, G, Pred> = LocalInvariant<(Pred, CellId), (PointsTo<T>, G), NamespacedCellPred>;

/// The cell's invariant: its value and ghost state satisfy the predicate and the permission is the cell's.
pub struct NamespacedCellPred {}

impl<T, G, Pred: Predicate<(T, G)>> InvariantPredicate<(Pred, CellId), (PointsTo<T>, G)> for NamespacedCellPred {
    closed spec fn inv(k: (Pred, CellId), v: (PointsTo<T>, G)) -> bool {
        &&& k.0.predicate((*v.0.value(), v.1))
        &&& k.1 == v.0.id()
    }
}

impl<T: Copy, G, Pred> NamespacedCell<T, G, Pred> {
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

impl<T: Copy, G, Pred: Predicate<(T, G)>> NamespacedCell<T, G, Pred> {
    /// A cell holding `value`, with `ghost` beside it, whose invariant is in namespace `ns`.
    pub fn new(value: T, Tracked(ghost): Tracked<G>, Ghost(pred): Ghost<Pred>, Ghost(ns): Ghost<int>) -> (cell: Self)
        requires
            pred.predicate((value, ghost)),
        ensures
            cell.predicate() == pred,
            cell.namespace() == ns,
        opens_invariants none
        no_unwind
    {
        let (pcell, Tracked(perm)) = PCell::new(value);
        let tracked perm_inv = LocalInvariant::new((pred, pcell.id()), (perm, ghost), ns);
        NamespacedCell { pcell, perm_inv: Tracked(perm_inv) }
    }

    /// Puts `value` and `ghost` in the cell and returns the value and ghost state it held.
    pub fn replace(&self, value: T, Tracked(ghost): Tracked<G>) -> (old: (T, Tracked<G>))
        requires
            self.predicate().predicate((value, ghost)),
        ensures
            self.predicate().predicate((old.0, old.1@)),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let old;
        let tracked mut held: Option<G> = None;
        open_local_invariant!(self.perm_inv.borrow() => v => {
            let tracked (mut perm, g) = v;
            old = self.pcell.replace(Tracked(&mut perm), value);
            proof {
                held = Some(g);
                v = (perm, ghost);
            }
        });
        (old, Tracked(held.tracked_unwrap()))
    }
}

} // verus!
