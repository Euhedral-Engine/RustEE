// verus: proven
pub(super) mod accounting;
pub(super) mod handoff;
pub(super) mod history;
use euhedral_data_structures::atomics::CountMachine;
use euhedral_data_structures::queues::{
    CompactPointer, Consumer, DispatchHistory, MpOfferReceipt, MpPublications, Multi,
    PartitionBatch, PartitionedMpAccess, PointerSlot, Producer, Single,
};
use vstd::prelude::*;

pub(super) type Entry = (CountMachine::entries_multiset, CountMachine::joined);
pub(super) type Admission = (
    Result<CountMachine::entries_multiset, CountMachine::left>,
    CountMachine::joined,
);

pub(super) type Settlement = (Result<(), CountMachine::left>, CountMachine::joined);

pub(super) type Closing = (
    CountMachine::state_at,
    Result<CountMachine::closed_if_empty, CountMachine::close_if_empty_rights>,
    Option<CountMachine::closed_at>,
);

pub(super) type Offers<T> = DispatchHistory<Producer<T, Multi, PointerSlot<T>>, T>;
pub(super) type Writers<T> = PartitionedMpAccess<T, PointerSlot<T>>;
pub(super) type Published<T> = MpOfferReceipt<T, PointerSlot<T>>;

pub(super) type Handle<T> = Consumer<T, Single, PointerSlot<T>>;
pub(super) type Drains<T> = DispatchHistory<Handle<T>, T>;
pub(super) type Visits<T> = Seq<(usize, (Handle<T>, u64, u64))>;
pub(super) type Batches<T> = Map<int, PartitionBatch<T, PointerSlot<T>>>;
pub(super) type Prefixes<T> = Map<int, MpPublications<T>>;

verus! {

/// Each partition starts with the budget left by its predecessor.
pub(crate) open spec fn scan<T: CompactPointer>(
    handles: Seq<Handle<T>>, visits: Visits<T>, batches: Batches<T>, demand: u64, delivered: u64,
) -> bool {
        &&& visits.len() <= handles.len()
        &&& (visits.len() == handles.len() || delivered == demand)
        &&& (visits.len() == 0 ==> delivered == 0)
        &&& (visits.len() > 0 ==> visits[0].1.1 == demand)
        &&& forall |i: int| 0 <= i < visits.len() ==> {
            let visit = #[trigger] visits[i];
            &&& visit.0 as int == i
            &&& visit.1.0 == handles[i]
            &&& visit.1.2 == batches[i].items.len() <= visit.1.1
            &&& 0 < visit.1.1 <= demand
            &&& (i > 0 ==> visit.1.1 as int == visits[i - 1].1.1 as int - visits[i - 1].1.2)
            &&& batches.contains_key(i)
        }
        &&& (visits.len() > 0 ==> delivered == demand - visits.last().1.1 + visits.last().1.2)
}

}
