// verus: proven
//! The original chunk's terminal packet and in-place scan.

use super::{Chunk, SlotStorage, ViewSeen};
use crate::queues::chunk::retirement::sealed;
use vstd::prelude::*;

verus! {

impl<T, S: SlotStorage<T>> Chunk<T, S> {
    #[inline(always)]
    #[allow(dead_code, reason = "terminal dispatch is composed separately")]
    pub(in crate::queues::chunk) fn install_terminal(
        &mut self, Tracked(state): Tracked<S::Terminal>, Tracked(view): Tracked<ViewSeen>,
    )
        requires
            old(self).terminal_empty(), old(self).slot_values().len() <= usize::MAX,
            S::suffix(old(self).slot_values(), state, 0, view@),
        ensures final(self).terminal_ready(), final(self).slot_values() == old(self).slot_values(),
        opens_invariants none
        no_unwind
    {
        proof { *self.terminal.borrow_mut() = Some((state, view)); }
    }
}

} // verus!

#[verus_verify]
impl<T, S: SlotStorage<T>> Chunk<T, S> {
    #[inline(always)]
    #[verus_spec(
        requires old(self).terminal_ready(),
        ensures final(self).terminal_empty(),
        opens_invariants any
        no_unwind
    )]
    pub(in crate::queues::chunk) fn drop_slots(&mut self) {
        proof_decl! { let tracked (state, view) = self.terminal.borrow_mut().tracked_take(); }
        verus_exec_expr! {{
            let mut remaining: &mut [S] = &mut self.slots;
            let ghost original = remaining@;
            let ghost mut index = 0int;
            let tracked mut pending = state;
            loop
                invariant
                    remaining@ == original.subrange(index, original.len() as int),
                    0 <= index <= original.len() <= usize::MAX, remaining@.len() + index == original.len(),
                    S::suffix(original, pending, index, view@),
                ensures S::suffix(original, pending, original.len() as int, view@),
                decreases remaining@.len(),
            {
                if remaining.is_empty() {
                    break;
                }
                let split = remaining.split_at_mut(1);
                let slot = &mut split.0[0];
                let tail = split.1;
                proof {
                    assert(0 <= index < original.len() <= usize::MAX);
                    assert((index as usize) as int == index);
                    assert(*slot == original[(index as usize) as int]);
                    assert(tail@ =~= original.subrange(index + 1, original.len() as int));
                }
                let _rest = S::drop_terminal(slot, sealed::key(), Ghost(original), Ghost(index as usize),
                    Tracked(pending), Tracked(view));
                remaining = tail;
                proof {
                    pending = _rest.get();
                    index = index + 1;
                }
            }
            proof { S::finish(original, pending, view@); }
        }}
    }
}
