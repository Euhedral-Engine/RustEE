// verus: proven

use super::identity::IdentityAllocator;
use vstd::prelude::*;

verus! {

/// Unforgeable capability that mints and verifies [`Claim`]s for one [`UpstreamHandle`].
///
/// Not `Copy` or `Clone`: each handle constructs its own `ClaimKey`, calls [`mint`](Self::mint)
/// when [`UpstreamHandle::try_acquire`](super::upstream_queue::UpstreamHandle::try_acquire) succeeds, and verifies callers with [`owns`](Self::owns)
/// in [`UpstreamHandle::pull`](super::upstream_queue::UpstreamHandle::pull), [`UpstreamHandle::request`](super::upstream_queue::UpstreamHandle::request), and [`UpstreamHandle::release`](super::upstream_queue::UpstreamHandle::release).
///
/// Thread safe.
#[derive(Debug)]
pub struct ClaimKey(u64);

impl ClaimKey {
    pub(super) fn issue(allocator: &IdentityAllocator) -> (key: Option<Self>)
        ensures key.is_some() ==> 0 < key.unwrap().identity() < u64::MAX,
    {
        allocator.try_allocate().map(|id: u64| -> (key: Self)
            ensures key.identity() == id,
        {
            Self(id)
        })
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
/// consumes it, so a handle's source is entered only by the worker that holds the claim, and the
/// claim is given back only by that worker. A claim can only be minted through a [`ClaimKey`], so
/// callers cannot forge a claim for another handle, and each handle verifies ownership via
/// [`ClaimKey::owns`].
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

#[cfg(not(verus_keep_ghost))]
/// Monotonic id generator for [`ClaimKey`]s. Zero is reserved for the default
/// [`UpstreamHandle::try_acquire`](super::upstream_queue::UpstreamHandle::try_acquire).
static CLAIM_IDS: IdentityAllocator = IdentityAllocator::new();

#[cfg(not(verus_keep_ghost))]
impl ClaimKey {
    /// Allocates a fresh, globally unique claim key.
    pub fn new() -> Self {
        Self::issue(&CLAIM_IDS).expect("flow control identities exhausted")
    }
}

#[cfg(not(verus_keep_ghost))]
impl Default for ClaimKey {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl Claim {
    pub(crate) fn new(owner: u64) -> Self {
        Self { owner }
    }
}
