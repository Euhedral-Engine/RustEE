// verus: proven
//! An atomic invariant that only objective values may enter, and a one-thread cell whose invariant is in a namespace the
//! caller chooses.

pub mod pointer_publication;

use crate::thread_view::Objective;
use vstd::cell::CellId;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, LocalInvariant};
use vstd::open_local_invariant;
use vstd::predicate::Predicate;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};

verus! {

/// An atomic invariant whose contents are objective: they hold the same for every thread's view. Open it with vstd's
/// `open_atomic_invariant!` on `inner`: `open_atomic_invariant!(x.inner() => g => { .. })`.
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

    /// Destroys the invariant and returns its objective contents under exclusive ownership.
    pub proof fn into_inner(tracked self) -> (tracked value: V)
        ensures Pred::inv(self.constant(), value),
        opens_invariants [self.namespace()]
    {
        self.inv.into_inner()
    }
}

/// A cell for one thread (it is not `Sync`) whose value, with the ghost state kept beside it, always satisfies a
/// predicate. Unlike vstd's `InvCell`, its invariant is in the namespace given to [`new`](Self::new), and
/// [`replace`](Self::replace) declares that it opens only that one and cannot unwind, so a caller with invariants of its
/// own open can use it. The value is `Copy`: the cell never drops it. [`new`](Self::new) also gives a ghost handle that
/// always holds the cell's value and ghost state, so a verified caller knows them without reading the cell.
#[verifier::accept_recursive_types(T)]
#[verifier::accept_recursive_types(G)]
pub struct NamespacedCell<T: Copy, G, Pred> {
    pcell: PCell<T>,
    #[allow(dead_code, reason = "ghost field, read only by the proofs")]
    perm_inv: Tracked<CellInvariant<T, G, Pred>>,
}

/// The invariant that keeps a cell's permission and ghost state.
type CellInvariant<T, G, Pred> = LocalInvariant<(Pred, CellId, Loc), (PointsTo<T>, G, GhostVarAuth<(T, G)>), NamespacedCellPred>;

/// The cell's invariant: its value and ghost state satisfy the predicate, the permission is the cell's, and the handle's
/// other half holds both.
pub struct NamespacedCellPred {}

impl<T, G, Pred: Predicate<(T, G)>> InvariantPredicate<(Pred, CellId, Loc), (PointsTo<T>, G, GhostVarAuth<(T, G)>)>
    for NamespacedCellPred {
    closed spec fn inv(k: (Pred, CellId, Loc), v: (PointsTo<T>, G, GhostVarAuth<(T, G)>)) -> bool {
        &&& k.0.predicate((*v.0.value(), v.1))
        &&& k.1 == v.0.id()
        &&& k.2 == v.2.id()
        &&& v.2@ == (*v.0.value(), v.1)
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

    /// The id of the cell's handle.
    pub closed spec fn handle_id(&self) -> Loc {
        self.perm_inv@.constant().2
    }
}

impl<T: Copy, G, Pred: Predicate<(T, G)>> NamespacedCell<T, G, Pred> {
    /// A cell holding `value`, with `ghost` beside it, whose invariant is in namespace `ns`, and its handle.
    pub fn new(value: T, Tracked(ghost): Tracked<G>, Ghost(pred): Ghost<Pred>, Ghost(ns): Ghost<int>) -> (out: (
        Self,
        Tracked<GhostVar<(T, G)>>,
    ))
        requires
            pred.predicate((value, ghost)),
        ensures
            out.0.predicate() == pred,
            out.0.namespace() == ns,
            out.1@.id() == out.0.handle_id(),
            out.1@@ == (value, ghost),
        opens_invariants none
        no_unwind
    {
        let (pcell, Tracked(perm)) = PCell::new(value);
        let tracked (auth, handle) = GhostVarAuth::new((value, ghost));
        let tracked perm_inv = LocalInvariant::new((pred, pcell.id(), auth.id()), (perm, ghost, auth), ns);
        (NamespacedCell { pcell, perm_inv: Tracked(perm_inv) }, Tracked(handle))
    }

    /// Reads the value without moving the ghost state out of the cell.
    pub fn get(&self, Tracked(handle): Tracked<&GhostVar<(T, G)>>) -> (value: T)
        requires
            handle.id() == self.handle_id(),
        ensures
            value == handle@.0,
            self.predicate().predicate(handle@),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let value;
        open_local_invariant!(self.perm_inv.borrow() => v => {
            proof { v.2.agree(handle); }
            value = *self.pcell.borrow(Tracked(&v.0));
        });
        value
    }

    /// Puts `value` and `ghost` in the cell and returns the value and ghost state it held.
    pub fn replace(&self, value: T, Tracked(ghost): Tracked<G>, Tracked(handle): Tracked<&mut GhostVar<(T, G)>>) -> (prev: (
        T,
        Tracked<G>,
    ))
        requires
            self.predicate().predicate((value, ghost)),
            old(handle).id() == self.handle_id(),
        ensures
            self.predicate().predicate((prev.0, prev.1@)),
            (prev.0, prev.1@) == old(handle)@,
            final(handle)@ == (value, ghost),
            final(handle).id() == old(handle).id(),
        opens_invariants [self.namespace()]
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let prev;
        let tracked mut held: Option<G> = None;
        open_local_invariant!(self.perm_inv.borrow() => v => {
            let tracked (mut perm, g, mut auth) = v;
            prev = self.pcell.replace(Tracked(&mut perm), value);
            proof {
                auth.update(handle, (value, ghost));
                held = Some(g);
                v = (perm, ghost, auth);
            }
        });
        (prev, Tracked(held.tracked_unwrap()))
    }
}

} // verus!
