// verus: proven
//! Erased startup permissions for the public bounded handles.

use super::super::FirstChunkBinding;
use super::super::mp_protocol::MpStartBundle;
use super::BoundedStart;
use crate::queues::chunk::SlotStorage;
use crate::queues::sp_access::verus::{EntryCache, HeadRight, ProducerTickets};
use crate::queues::verus::bounded_physical::PhysicalReader;
use crate::queues::verus::bounded_physical::live::PhysicalWriter;
use crate::queues::verus::bounded_reuse_view::covers_head_message;
use crate::queues::verus::bounded_spsc::BoundedKey;
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

verus! {

pub(in crate::queues) open spec fn bounded_slot_namespace() -> int { 3 }

pub(in crate::queues) open spec fn initial_producer_state(
    key: BoundedKey, head: HeadRight, tickets: ProducerTickets, entry: EntryCache, seen: ThreadView,
) -> bool {
    &&& head.valid() &&& head.word().loc() == key.head
    &&& head.positions()[head.tip()] == 0
    &&& tickets.valid() &&& tickets.visible(seen)
    &&& tickets.positions().head == key.head
    &&& tickets.tail_word().loc() == key.tail
    &&& tickets.epoch_word().loc() == key.epoch
    &&& tickets.positions().bounded
    &&& tickets.positions().window == 2 * key.capacity
    &&& tickets.positions().tail == 0
    &&& tickets.positions().epoch == tickets.positions().window
    &&& entry.current_for(tickets)
    &&& entry.entered(head)
    &&& entry.start() == 0 &&& entry.floor() == Some(entry.origin())
    &&& covers_head_message(head, entry.origin())
    &&& entry.origin().head == key.head
    &&& entry.origin().position == 0
    &&& seen.contains(entry.origin().seen)
}

/// Initial role permissions for the protocol installed before Arc adoption.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct BoundedActors<T, S: SlotStorage<T>> {
    pub(in crate::queues) binding: Ghost<FirstChunkBinding<T, S>>,
    pub(in crate::queues) key: Ghost<BoundedKey>,
    pub(in crate::queues) ghost initial_head: HeadRight,
    pub(in crate::queues) ghost reader: PhysicalReader,
    pub(in crate::queues) tracked writer: PhysicalWriter,
    pub(in crate::queues) tracked entry: EntryCache,
    pub(in crate::queues) tracked words_seen: ViewSeen,
    pub(in crate::queues) tracked allocation_seen: ViewSeen,
    pub(in crate::queues) tracked slots_seen: ViewSeen,
}

#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub tracked struct BoundedHandleStart<T, S: SlotStorage<T>> {
    pub(in crate::queues) ghost attached: Option<BoundedActors<T, S>>,
    pub(in crate::queues) tracked checkout_seen: ViewSeen,
    pub(in crate::queues) tracked words_seen: ViewSeen,
    pub(in crate::queues) tracked allocation_seen: ViewSeen,
    pub(in crate::queues) tracked producer_startup: ViewSeen,
    pub(in crate::queues) tracked detached: Option<BoundedStart<T, S>>,
    pub(in crate::queues) tracked mp_bundle: Option<MpStartBundle<T, S>>,
}

impl<T, S: SlotStorage<T>> BoundedHandleStart<T, S> {
    pub(in crate::queues) open spec fn detached_reader_id(&self) -> Option<vstd::resource::Loc> {
        match self.detached {
            Some(start) => match start.reader_authority() {
                Some(auth) => Some(auth.id()),
                None => None,
            },
            None => None,
        }
    }

    pub(in crate::queues) proof fn into_detached(tracked self) -> (tracked start: BoundedStart<T, S>)
        requires self.detached.is_some(),
        ensures Some(start) == self.detached,
    {
        self.detached.tracked_unwrap()
    }
}

} // verus!
