// verus: proven
use vstd::prelude::*;

verus! {

/// Immutable identity and view owner for one registry incarnation.
pub(super) struct RegistryOwner<V> {
    id: u64,
    views: V,
}

impl<V> RegistryOwner<V> {
    pub(super) closed spec fn incarnation(&self) -> u64 {
        self.id
    }

    pub(super) closed spec fn owned_views(&self) -> V {
        self.views
    }

    pub(super) fn new(id: u64, views: V) -> (owner: Self)
        ensures owner.incarnation() == id, owner.owned_views() == views,
    {
        Self { id, views }
    }

    #[inline]
    pub(super) fn id(&self) -> (id: u64)
        ensures id == self.incarnation(),
    {
        self.id
    }

    #[inline]
    pub(super) fn views(&self) -> (views: &V)
        ensures *views == self.owned_views(),
    {
        &self.views
    }
}

} // verus!
