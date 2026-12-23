// verus: proven
//! The evidence that an Arc adoption was recorded.

use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVar;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

/// Names the adopted Core and the permission that was consumed.
#[allow(dead_code, reason = "only the proof reads the evidence")]
pub(in crate::queues) tracked struct Published {
    ghost head: CellId,
    ghost permit: Loc,
}

impl Published {
    pub(in crate::queues) closed spec fn head(&self) -> CellId { self.head }

    pub(in crate::queues) closed spec fn permit(&self) -> Loc { self.permit }

    /// Minted from the open phase, after the adoption fraction was parked in it.
    pub(super) proof fn mint(
        tracked authority: &GhostVarAuth<bool>, parked: &Option<GhostVar<bool>>, head: CellId,
    ) -> (tracked published: Self)
        requires authority@, parked matches Some(adopted) && adopted.id() == authority.id() && adopted@,
        ensures published.head() == head, published.permit() == authority.id(),
    {
        Published { head, permit: authority.id() }
    }
}

} // verus!
