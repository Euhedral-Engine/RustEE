// verus: proven
//! The bounded SPSC ticket interval, distinct from the advertised head and tail.

mod cursors;
mod parts;
mod slots;

pub(in crate::queues) use parts::{BoundedInvariant, WindowParts};

use crate::queues::chunk::SlotStorage;
use crate::queues::core::Core;
use crate::queues::role_access::RoleRight;
use crate::queues::sp_access::verus::{HeadFloor, HeadRight, ProducerTickets};
use crate::queues::verus::bounded_fifo::occupies;
use crate::queues::verus::bounded_reuse_view::{SlotRetirement, covers_head_message, head_carries};
use euhedral_weak_memory::atomic_weak::group_view_history;
use euhedral_weak_memory::thread_view::ThreadView;
use vstd::cell::CellId;
use vstd::prelude::*;

verus! {

broadcast use group_view_history;

pub(in crate::queues) ghost struct BoundedKey {
    pub head: CellId,
    pub tail: CellId,
    pub epoch: CellId,
    pub head_chunk: CellId,
    pub tail_chunk: CellId,
    pub capacity: usize,
    pub cells: Seq<CellId>,
}

impl BoundedKey {
    pub(in crate::queues) open spec fn matches_core<T, S: SlotStorage<T>>(self, core: &Core<T, S>) -> bool {
        &&& core.bounded_capacity() == Some(self.capacity as u64)
        &&& core.ring_layout().slots() == self.cells.len()
        &&& self.head == core.head_counter().loc()
        &&& self.tail == core.tail_counter().loc()
        &&& self.epoch == core.epoch_counter().loc()
        &&& self.head_chunk == core.head_chunk_id()
        &&& self.tail_chunk == core.tail_chunk_loc()
    }
}

pub(in crate::queues) ghost struct Claim {
    pub loc: CellId,
    pub stamp: nat,
}

/// The producer role is held here until the selected ticket is published.
pub(in crate::queues) tracked struct RearReservation {
    ghost key: BoundedKey,
    ghost ticket: int,
    tracked role: RoleRight,
}

impl RearReservation {
    pub(in crate::queues) closed spec fn matches(self, key: BoundedKey, ticket: int) -> bool {
        self.key == key && self.ticket == ticket
    }

    pub(in crate::queues) closed spec fn role(self) -> RoleRight {
        self.role
    }
}

pub ghost struct ReservedTicket {
    ticket: int,
}

impl ReservedTicket {
    pub(in crate::queues) closed spec fn ticket(self) -> int { self.ticket }
}

pub(in crate::queues) tracked struct Window<R> {
    pub(in crate::queues) head: HeadRight,
    pub(in crate::queues) tickets: ProducerTickets,
    pub(in crate::queues) ghost reserved: Option<ReservedTicket>,
    pub(in crate::queues) ghost released: nat,
    pub(in crate::queues) ghost cleared: nat,
    pub(in crate::queues) ghost claim: Option<Claim>,
    pub(in crate::queues) ghost parked_claim: bool,
    pub(in crate::queues) ghost taken: Option<SlotRetirement>,
    pub(in crate::queues) ghost republished: Option<int>,
    pub(in crate::queues) rights: Map<int, (R, Ghost<nat>)>,
    pub(in crate::queues) retired: Map<int, Ghost<SlotRetirement>>,
}

impl<R> Window<R> {
    pub(in crate::queues) open spec fn head_ticket(self) -> int {
        self.head.positions()[self.head.tip()] / 2
    }

    pub(in crate::queues) open spec fn tail_ticket(self) -> int {
        self.tickets.positions().tail / 2
    }

    pub(in crate::queues) open spec fn first(self) -> int {
        self.head_ticket() + self.cleared
            + if self.claim.is_some() || self.taken.is_some() { 1int } else { 0int }
    }

    pub(in crate::queues) open spec fn end(self) -> int {
        self.tail_ticket() + self.released
    }

    pub(in crate::queues) open spec fn valid_retirement(self, key: BoundedKey, index: int) -> bool {
        let retirement = self.retired[index]@;
        &&& 0 <= index < key.cells.len()
        &&& retirement.loc == key.cells[index]
        &&& retirement.ticket % key.cells.len() as int == index
        &&& retirement.ticket < self.head_ticket() + self.cleared
        &&& head_carries(self.head, retirement)
    }

    pub(in crate::queues) open spec fn reservation(self) -> Option<int> {
        match self.reserved {
            Some(marker) => Some(marker.ticket()),
            None => None,
        }
    }

    pub(in crate::queues) open spec fn valid(self, key: BoundedKey) -> bool {
        &&& 0 < key.capacity < key.cells.len()
        &&& self.head.valid()
        &&& 0 <= self.head_ticket()
        &&& self.tickets.valid()
        &&& self.tickets.owns_tail()
        &&& self.tickets.positions().bounded
        &&& self.head.word().loc() == key.head
        &&& self.tickets.positions().head == key.head
        &&& self.tickets.tail_word().loc() == key.tail
        &&& self.tickets.epoch_word().loc() == key.epoch
        &&& self.tickets.positions().window == 2 * key.capacity
        &&& self.tickets.positions().epoch <= 2 * (self.head_ticket() + key.capacity)
        &&& self.first() <= self.end()
        &&& self.end() - self.head_ticket() <= key.capacity
        &&& (self.reservation().is_some() ==> {
            &&& self.reservation() == Some(self.end())
            &&& self.end() - self.head_ticket() < key.capacity
        })
        &&& occupies(self.rights, self.first(), self.end())
        &&& !(self.claim.is_some() && self.taken.is_some())
        &&& (self.parked_claim ==> self.claim.is_some() && self.cleared == 0)
        &&& self.claim matches Some(claim) ==> {
            claim.loc == key.cells[(self.head_ticket() + self.cleared) % key.cells.len() as int]
        }
        &&& self.taken matches Some(ret) ==> {
            &&& ret.loc == key.cells[(self.head_ticket() + self.cleared) % key.cells.len() as int]
            &&& ret.ticket == self.head_ticket() + self.cleared
        }
        &&& self.republished matches Some(t) ==> {
            &&& t == self.head_ticket() + self.cleared
            &&& self.claim.is_none()
            &&& self.taken.is_none()
            &&& self.rights.contains_key(t)
        }
        &&& forall |i: int| #[trigger] self.retired.contains_key(i) ==> self.valid_retirement(key, i)
    }

    pub(in crate::queues) open spec fn is_initial(self, key: BoundedKey, floor: HeadFloor, seen: ThreadView) -> bool {
        &&& self.valid(key)
        &&& self.head.positions()[self.head.tip()] == self.tickets.positions().tail == 0
        &&& self.first() == 0 && self.end() == 0
        &&& self.claim.is_none() && !self.parked_claim && self.taken.is_none() && self.republished.is_none() && self.reservation().is_none()
        &&& self.released == 0 && self.cleared == 0
        &&& self.rights == Map::empty() && self.retired == Map::empty()
        &&& covers_head_message(self.head, floor)
        &&& self.tickets.visible(seen) && seen.contains(floor.seen)
        &&& super::sp_credit::sees_latest(self.head.word(), seen, self.head.tip())
        &&& self.tickets.positions().epoch == floor.position + 2 * key.capacity
    }

    pub(in crate::queues) proof fn initial_for<S>(
        tracked self, key: BoundedKey, floor: HeadFloor, seen: ThreadView,
    ) -> (tracked out: Window<S>)
        requires self.is_initial(key, floor, seen),
        ensures out.is_initial(key, floor, seen), out.head == self.head, out.tickets == self.tickets,
    {
        let tracked Window { head, tickets, .. } = self;
        Window::empty(key, head, tickets)
    }

    pub(in crate::queues) proof fn empty(
        key: BoundedKey, tracked head: HeadRight, tracked tickets: ProducerTickets,
    ) -> (tracked window: Self)
        requires
            0 < key.capacity < key.cells.len(),
            head.valid(), tickets.valid(), tickets.owns_tail(), tickets.positions().bounded,
            head.word().loc() == key.head, tickets.positions().head == key.head,
            tickets.tail_word().loc() == key.tail, tickets.epoch_word().loc() == key.epoch,
            tickets.positions().window == 2 * key.capacity,
            head.positions()[head.tip()] == tickets.positions().tail == 0,
        ensures
            window.valid(key), window.head == head, window.tickets == tickets,
            window.head_ticket() == 0, window.tail_ticket() == 0,
            window.first() == 0, window.end() == 0,
            window.reservation().is_none(), window.reserved.is_none(), window.claim.is_none(),
            !window.parked_claim,
            window.taken.is_none(), window.republished.is_none(),
            window.released == 0, window.cleared == 0,
            window.rights == Map::empty(), window.retired == Map::empty(),
    {
        Self {
            head, tickets, reserved: None, released: 0, cleared: 0, claim: None,
            parked_claim: false, taken: None, republished: None, rights: Map::tracked_empty(), retired: Map::tracked_empty(),
        }
    }
}

} // verus!
