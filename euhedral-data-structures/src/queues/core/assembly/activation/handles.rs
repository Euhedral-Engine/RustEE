// verus: proven
//! Erased startup permissions for the public bounded handles.

use super::super::FirstChunkBinding;
use super::BoundedStart;
use crate::queues::chunk::SlotStorage;
use crate::queues::sp_access::verus::EntryCache;
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
use crate::queues::verus::bounded_spsc::BoundedKey;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

verus! {

pub(in crate::queues) open spec fn bounded_slot_namespace() -> int { 3 }

/// Initial role permissions for the protocol installed before Arc adoption.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct BoundedActors<T, S: SlotStorage<T>> {
    pub(in crate::queues) binding: Ghost<FirstChunkBinding<T, S>>,
    pub(in crate::queues) key: Ghost<BoundedKey>,
    pub(in crate::queues) tracked reader: PhysicalReader,
    pub(in crate::queues) tracked writer: PhysicalWriter,
    pub(in crate::queues) tracked entry: EntryCache,
    pub(in crate::queues) tracked words_seen: ViewSeen,
    pub(in crate::queues) tracked allocation_seen: ViewSeen,
    pub(in crate::queues) tracked slots_seen: ViewSeen,
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked enum BoundedHandleStart<T, S: SlotStorage<T>> {
    Attached(BoundedActors<T, S>),
    Detached(BoundedStart<T, S>),
}

} // verus!
