// verus: proven
//! The affine transition from a locally owned Core to the queue's owning Arc.

use super::{Core, SlotStorage};
use euhedral_weak_memory::invariant::ObjectiveInvariant;
use std::sync::Arc;
use vstd::cell::CellId;
use vstd::invariant::InvariantPredicate;
use vstd::open_atomic_invariant;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

#[allow(dead_code, reason = "the Arc adoption invariant is erased")]
pub(super) tracked struct ArcAdoption {
    tracked invariant: ObjectiveInvariant<(CellId, Loc), Phase, AdoptionPredicate>,
}

impl ArcAdoption {
    pub(super) closed spec fn namespace(&self) -> int { self.invariant.namespace() }
}

type Phase = (GhostVarAuth<bool>, Option<GhostVar<bool>>);

pub(super) struct AdoptionPredicate;

impl InvariantPredicate<(CellId, Loc), Phase> for AdoptionPredicate {
    closed spec fn inv(key: (CellId, Loc), phase: Phase) -> bool {
        &&& phase.0.id() == key.1
        &&& phase.0@ == phase.1.is_some()
        &&& phase.1 matches Some(adopted) ==> adopted.id() == key.1 && adopted@
    }
}

/// The sole permission to adopt one newly built Core.
#[allow(dead_code, reason = "the adoption permission is erased")]
pub(in crate::queues) tracked struct Unpublished {
    tracked permit: GhostVar<bool>,
}

pub(in crate::queues) open spec fn adoption_namespace() -> int { 2 }

pub(super) proof fn new(head: CellId) -> (tracked pair: (ArcAdoption, Unpublished))
    ensures matches_unpublished(pair.0, head, pair.1),
        pair.0.namespace() == adoption_namespace(),
{
    let tracked (phase, permit) = GhostVarAuth::new(false);
    let tracked invariant = ObjectiveInvariant::new((head, permit.id()), (phase, None), adoption_namespace());
    (ArcAdoption { invariant }, Unpublished { permit })
}

pub(super) closed spec fn matches_unpublished(
    adoption: ArcAdoption, head: CellId, pending: Unpublished,
) -> bool {
    &&& adoption.invariant.constant() == (head, pending.permit.id())
    &&& !pending.permit@
}

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) closed spec fn accepts_adoption(&self, pending: Unpublished) -> bool {
        &&& matches_unpublished(self.adoption@, self.head_chunk_id(), pending)
        &&& self.adoption@.namespace() == adoption_namespace()
    }

    pub(super) proof fn unpublished_here(&self, tracked pending: &Unpublished)
        requires
            matches_unpublished(self.adoption@, self.head_chunk_id(), *pending),
            self.adoption@.namespace() == adoption_namespace(),
        ensures self.accepts_adoption(*pending),
    {}

    /// Called after the original Core has moved into its owning Arc. Parking both fractions
    /// leaves the terminal phase in the Core and consumes the caller's adoption permission.
    #[inline(always)]
    pub(in crate::queues) fn register_arc(_owner: &Arc<Self>, Tracked(pending): Tracked<Unpublished>)
        requires _owner.accepts_adoption(pending),
        opens_invariants [adoption_namespace()]
        no_unwind
    {
        open_atomic_invariant!(_owner.adoption.borrow().invariant.inner() => phase => {
            proof {
                let tracked Unpublished { permit: mut adopted } = pending;
                phase.0.agree(&adopted);
                assert(phase.1.is_none());
                phase.0.update(&mut adopted, true);
                phase.1 = Some(adopted);
            }
        });
    }
}

} // verus!
