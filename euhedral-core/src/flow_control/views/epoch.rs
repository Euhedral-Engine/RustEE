// verus: proven
//! A live cell carries the persistent type fact published by its epoch allocator.

use super::super::identity::{AllocationReceipt, PublicationFact};
#[cfg(verus_keep_ghost)]
use super::native::stored_type;
use std::marker::PhantomData;
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
pub(in crate::flow_control) type EpochLabel = ();

verus! {

#[cfg(verus_keep_ghost)]
pub(in crate::flow_control) type EpochLabel = spec_fn(nat) -> bool;

pub(in crate::flow_control) type EpochFact = PublicationFact<EpochLabel>;

pub(in crate::flow_control) struct CellEpoch<T> {
    number: u64,
    #[allow(dead_code, reason = "erased persistent type fact")]
    fact: Tracked<PublicationFact<EpochLabel>>,
    #[cfg(verus_keep_ghost)]
    marker: PhantomData<T>,
    #[cfg(not(verus_keep_ghost))]
    marker: PhantomData<fn(T) -> T>,
}

impl<T> CellEpoch<T> {
    #[verifier::type_invariant]
    pub closed spec fn established(&self) -> bool {
        &&& self.fact@@ == self.number
        &&& self.fact@.label() == (|allocation: nat| stored_type::<T>(allocation))
    }

    pub closed spec fn number(&self) -> u64 { self.number }

    pub closed spec fn publication(&self) -> PublicationFact<EpochLabel> { self.fact@ }

    #[inline]
    pub(in crate::flow_control) fn id(&self) -> (id: u64)
        ensures id == self.number(),
    {
        self.number
    }

    pub(in crate::flow_control) fn bind(
        number: u64,
        Tracked(receipt): Tracked<AllocationReceipt<EpochLabel>>,
    ) -> (epoch: Self)
        requires receipt@ == number,
        ensures epoch.number() == number, epoch.publication().id() == receipt.id(),
    {
        let tracked fact = receipt.publish(|allocation: nat| stored_type::<T>(allocation));
        Self { number, fact: Tracked(fact), marker: PhantomData }
    }

    pub(in crate::flow_control) proof fn duplicate(tracked &self) -> (tracked fact: EpochFact)
        ensures fact@ == self.number(), fact.id() == self.publication().id(),
            fact.label() == (|allocation: nat| stored_type::<T>(allocation)),
    {
        use_type_invariant(self);
        self.fact.borrow().duplicate()
    }

    pub(in crate::flow_control) proof fn matches_publication(
        tracked &self,
        tracked other: &PublicationFact<EpochLabel>,
    )
        requires self.publication().id() == other.id(), self.number() == other@,
        ensures other.label() == (|allocation: nat| stored_type::<T>(allocation)),
    {
        use_type_invariant(self);
        self.fact.borrow().agree(other);
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(size_of::<CellEpoch<u8>>() == size_of::<u64>());
