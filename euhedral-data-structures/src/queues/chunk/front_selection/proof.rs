// verus: proven
//! Representation-specific records of the selected front Acquire.

use super::FrontWord;
use crate::queues::chunk::link_clear::LinkWord;
use crate::queues::verus::bounded_physical::PhysicalInvariant;
use crate::queues::verus::front_history::FrontRead;
use crate::queues::verus::publication_registry::ClaimedPublication;
use euhedral_weak_memory::atomic_weak::AtomicPointsTo;
use vstd::prelude::*;

verus! {

pub(in crate::queues) type Marker<S> = <S as LinkWord>::MarkerWord;

pub(in crate::queues) type SelectionInvariant<S> = PhysicalInvariant<
    <S as FrontWord>::Record,
    <S as FrontWord>::Vacancy,
    <S as LinkWord>::MarkerWord,
>;

pub(in crate::queues) type SlotObservation<S> = (
    Option<<S as FrontWord>::Record>,
    Ghost<FrontRead<<S as LinkWord>::MarkerWord>>,
    Option<ClaimedPublication<<S as FrontWord>::Record, <S as LinkWord>::MarkerWord>>,
);

/// The receiver's immutable view of the point it already holds for a repeated Acquire.
pub(in crate::queues) type RetainedPoint<'a, S> = Option<&'a AtomicPointsTo<<S as LinkWord>::MarkerWord>>;

/// The first Acquire of the same held front, which a repeat must observe again.
pub(in crate::queues) type PriorFront<S> = Option<FrontRead<<S as LinkWord>::MarkerWord>>;

} // verus!
