// verus: proven
//! Physical slot selection from the queue's ring layout.

use super::{Chunk, Core, SlotStorage};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::queues::verus::sp_credit::{TICKET_PERIOD, represents};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma_pow2_adds;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma_pow2_pos;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

impl<T, S: SlotStorage<T>> Core<T, S> {
    pub(in crate::queues) open spec fn slot_index(&self, position: i64) -> int {
        (position as int / 2) % self.ring_layout().slots() as int
    }

    pub(in crate::queues) open spec fn backed_by(&self, chunk: &Chunk<T, S>) -> bool {
        chunk.slot_values().len() == self.ring_layout().slots()
    }

    /// Identifies the physical index of a sampled logical ticket.
    pub(in crate::queues) proof fn index_matches_ticket(&self, position: i64, ticket: int)
        requires
            represents(position, 2 * ticket),
            exists |shift: nat| shift <= 30 && self.ring_layout().slots() == #[trigger] pow2(shift),
        ensures self.slot_index(position) == ticket % self.ring_layout().slots() as int,
    {
        let ring = self.ring_layout();
        let shift = choose |shift: nat| shift <= 30 && ring.slots() == pow2(shift);
        self.index_at_ticket(position, ticket, shift);
    }

    /// A sampled ticket's physical index lies inside the ring.
    pub(in crate::queues) proof fn index_in_ring(&self, position: i64, ticket: int)
        requires
            represents(position, 2 * ticket),
            exists |shift: nat| shift <= 30 && self.ring_layout().slots() == #[trigger] pow2(shift),
        ensures
            self.slot_index(position) == ticket % self.ring_layout().slots() as int,
            0 <= self.slot_index(position) < self.ring_layout().slots(),
    {
        self.index_matches_ticket(position, ticket);
        let shift = choose |shift: nat| shift <= 30 && self.ring_layout().slots() == pow2(shift);
        lemma_pow2_pos(shift);
    }

    /// The real signed counter word selects the logical FIFO ticket's slot even at rollover.
    pub(in crate::queues) proof fn index_at_ticket(&self, position: i64, ticket: int, shift: nat)
        requires
            shift <= 30, self.ring_layout().slots() == pow2(shift),
            represents(position, 2 * ticket),
        ensures self.slot_index(position) == ticket % pow2(shift) as int,
    {
        reveal_with_fuel(vstd::arithmetic::power::pow, 66);
        assert(TICKET_PERIOD == 2 * pow2(63) as int) by (compute);
        let difference = 2 * ticket - position as int;
        let turns = difference / TICKET_PERIOD;
        lemma_fundamental_div_mod(difference, TICKET_PERIOD);
        let half = pow2(63) as int;
        assert(position as int == 2 * (ticket - turns * half)) by (nonlinear_arith)
            requires difference == turns * TICKET_PERIOD, TICKET_PERIOD == 2 * half,
                difference == 2 * ticket - position as int;
        lemma_fundamental_div_mod_converse_mod(position as int, 2, ticket - turns * half, 0);
        lemma_fundamental_div_mod(position as int, 2);
        assert(position as int / 2 == ticket - turns * half);
        let slots = pow2(shift) as int;
        let cycles = pow2((63 - shift) as nat) as int;
        lemma_pow2_pos(shift);
        lemma_pow2_adds(shift, (63 - shift) as nat);
        let multiples = -turns * cycles;
        assert(position as int / 2 == slots * multiples + ticket) by (nonlinear_arith)
            requires position as int / 2 == ticket - turns * half, half == slots * cycles,
                multiples == -turns * cycles;
        lemma_mod_multiples_vanish(multiples, ticket, slots);
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Core<T, S> {
    #[inline]
    #[verus_spec(index =>
        ensures index < self.ring_layout().slots(), index as int == self.slot_index(position),
        opens_invariants none
        no_unwind
    )]
    pub(super) fn index(&self, position: i64) -> usize {
        self.ring_config().index(position)
    }

    /// # Safety
    /// The chunk must have a slot array from this queue's ring layout.
    #[inline]
    #[verus_spec(slot =>
        requires self.backed_by(chunk),
        ensures
            0 <= self.slot_index(position) < chunk.slot_values().len(),
            *slot == chunk.slot_values()[self.slot_index(position)],
        opens_invariants none
        no_unwind
    )]
    pub(in crate::queues) unsafe fn slot_at<'a>(
        &self,
        chunk: &'a Chunk<T, S>,
        position: i64,
    ) -> &'a S {
        let idx = self.index(position);
        // SAFETY: RingLayout::index proves the bound for the layout used to allocate this chunk.
        unsafe { chunk.slot_by_index(idx) }
    }
}
