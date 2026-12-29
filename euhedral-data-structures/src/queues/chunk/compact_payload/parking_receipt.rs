// verus: proven
//! Affine agreement between the consumer flag and the typed parked front.

use crate::queues::consumer_reader::FrontClaim;
#[cfg(verus_keep_ghost)]
use crate::queues::consumer_reader::PhysicalReader;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::GhostVar;
#[cfg(verus_keep_ghost)]
use vstd::resource::ghost_var::GhostVarAuth;

verus! {

#[allow(dead_code, reason = "the parking mark is inspected only by proofs")]
pub(in crate::queues) ghost struct ParkingMark {
    pub reader: Loc,
    pub flag: Loc,
    pub ticket: int,
    pub stamp: nat,
    pub claim: FrontClaim,
    pub seen: ThreadView,
}

/// A flag carries only this fragment; the compact readable stays in typed storage.
#[allow(dead_code, reason = "the receipt carries only erased parking authority")]
pub(in crate::queues) tracked struct ParkingReceipt {
    token: GhostVar<Option<ParkingMark>>,
}

impl ParkingReceipt {
    pub(in crate::queues) closed spec fn id(&self) -> Loc { self.token.id() }
    pub(in crate::queues) closed spec fn mark(&self) -> Option<ParkingMark> { self.token@ }

    pub(in crate::queues) open spec fn matches_reader(&self, reader: PhysicalReader, flag: Loc) -> bool {
        self.mark() matches Some(mark) && {
            &&& mark.reader == reader.id() && mark.flag == flag
            &&& mark.ticket == reader@.published
            &&& mark.ticket + 1 == reader@.ticket
            &&& reader@.claim == Some(mark.claim)
            &&& reader@.seen == mark.seen
        }
    }

    pub(in crate::queues) closed spec fn from_idle_value(token: GhostVar<Option<ParkingMark>>) -> Self {
        Self { token }
    }

    pub(in crate::queues) proof fn into_idle(tracked self) -> (tracked token: GhostVar<Option<ParkingMark>>)
        requires self.mark().is_none(),
        ensures token@.is_none(), token.id() == self.id(), Self::from_idle_value(token) == self,
    {
        self.token
    }

    pub(in crate::queues) proof fn from_idle(tracked token: GhostVar<Option<ParkingMark>>) -> (tracked idle: Self)
        requires token@.is_none(),
        ensures idle.mark().is_none(), idle.id() == token.id(), idle == Self::from_idle_value(token),
    {
        Self { token }
    }

    pub(super) proof fn idle() -> (tracked pair: (GhostVarAuth<Option<ParkingMark>>, Self))
        ensures pair.0.id() == pair.1.id(), pair.0@.is_none(), pair.1.mark().is_none(),
    {
        let tracked (authority, token) = GhostVarAuth::new(None);
        (authority, Self { token })
    }

    pub(super) proof fn agree(tracked &self, tracked authority: &GhostVarAuth<Option<ParkingMark>>)
        requires authority.id() == self.id(),
        ensures authority@ == self.mark(),
    {
        authority.agree(&self.token);
    }

    pub(super) proof fn update(
        tracked &mut self, tracked authority: &mut GhostVarAuth<Option<ParkingMark>>,
        mark: Option<ParkingMark>,
    )
        requires old(authority).id() == old(self).id(),
        ensures
            final(authority).id() == old(authority).id(), final(self).id() == old(self).id(),
            final(authority)@ == mark, final(self).mark() == mark,
    {
        authority.update(&mut self.token, mark);
    }
}

} // verus!
