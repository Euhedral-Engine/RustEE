// verus: proven

#[cfg(verus_keep_ghost)]
use super::identity::AllocationReceipt;
use super::identity::IdentityAllocator;
use vstd::prelude::*;

verus! {

/// Unforgeable capability that mints and verifies [`Claim`]s for one [`UpstreamHandle`](super::upstream_queue::UpstreamHandle).
///
/// Not `Copy` or `Clone`: each handle constructs its own `ClaimKey`, calls [`mint`](Self::mint)
/// when [`UpstreamHandle::try_acquire`](super::upstream_queue::UpstreamHandle::try_acquire) succeeds, and verifies callers with [`owns`](Self::owns)
/// in [`UpstreamHandle::pull`](super::upstream_queue::UpstreamHandle::pull), [`UpstreamHandle::request`](super::upstream_queue::UpstreamHandle::request), and [`UpstreamHandle::release`](super::upstream_queue::UpstreamHandle::release).
///
/// Thread safe.
#[derive(Debug)]
pub struct ClaimKey(u64);

impl ClaimKey {
    pub(super) proof fn rejects_minted_claim(
        &self,
        other_key: &Self,
        claim: &Claim,
        tracked receipt: &mut AllocationReceipt,
        tracked other_receipt: &AllocationReceipt,
    )
        requires
            old(receipt)@ == self.identity(),
            other_receipt@ == other_key.identity(),
            old(receipt).id() == other_receipt.id(),
            claim.identity() == other_key.identity(),
        ensures *final(receipt) == *old(receipt), claim.identity() != self.identity(),
    {
        receipt.disjoint(other_receipt);
    }

    pub closed spec fn identity(&self) -> u64 {
        self.0
    }

    /// Mints a [`Claim`] owned by this key.
    #[inline]
    pub fn mint(&self) -> (claim: Claim)
        ensures claim.identity() == self.identity(),
    {
        Claim { owner: self.0 }
    }

    /// Returns whether `claim` was minted by this key.
    #[inline]
    pub fn owns(&self, claim: &Claim) -> (owns: bool)
        ensures owns <==> claim.identity() == self.identity(),
    {
        claim.owner() == self.0
    }

    /// Consumes a claim and checks whether this key can release it.
    #[inline]
    pub(super) fn authorize_release(&self, claim: Claim) -> (owns: bool)
        ensures owns <==> claim.identity() == self.identity(),
    {
        self.owns(&claim)
    }

    #[inline]
    pub(crate) fn id(&self) -> (id: u64)
        ensures id == self.identity(),
    {
        self.0
    }
}

/// The proof that a worker holds a handle's claim.
///
/// [`UpstreamHandle::try_acquire`](super::upstream_queue::UpstreamHandle::try_acquire) returns one when it takes the claim. [`pull`](super::upstream_queue::UpstreamHandle::pull)
/// and [`request`](super::upstream_queue::UpstreamHandle::request) borrow it, and [`release`](super::upstream_queue::UpstreamHandle::release)
/// consumes it. Implementations use their own acquisition protocol to provide exclusive
/// access and verify the claim's origin with [`ClaimKey::owns`]. The default handle uses an
/// anonymous claim.
///
/// A claim that is dropped without `release` leaves its handle claimed for good.
#[derive(Debug)]
#[must_use = "a claim that is not released leaves the handle claimed"]
pub struct Claim {
    owner: u64,
}

impl Claim {
    pub closed spec fn identity(&self) -> u64 {
        self.owner
    }

    /// A claim on the handle that calls itself `owner`.
    pub(super) fn anonymous() -> (claim: Self)
        ensures claim.identity() == 0,
    {
        Self { owner: 0 }
    }

    /// The identity of the handle this claim was taken from.
    pub(crate) fn owner(&self) -> (owner: u64)
        ensures owner == self.identity(),
    {
        self.owner
    }
}

} // verus!

#[verus_verify]
impl ClaimKey {
    #[verus_spec(key =>
        with -> receipt: Tracked<Option<AllocationReceipt>>
        ensures
            key.is_some() == receipt@.is_some(),
            key.is_some() ==> {
                &&& 0 < key.unwrap().identity() < u64::MAX
                &&& receipt@.unwrap()@ == key.unwrap().identity()
                &&& receipt@.unwrap().id() == allocator.receipt_domain()
            },
    )]
    pub(super) fn issue(allocator: &IdentityAllocator) -> Option<Self> {
        let (identity, _receipt) = allocator.try_allocate_with_receipt();
        let key = verus_exec_expr! {
            identity.map(|id: u64| -> (key: Self)
                ensures key.identity() == id,
            {
                Self(id)
            })
        };
        proof_with! { |= _receipt }
        key
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/flow_control/base/claim.rs"]
mod tests;
