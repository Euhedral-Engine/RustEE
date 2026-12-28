// verus: proven
//! The original chunk's terminal packet and in-place scan.

use super::{Chunk, SlotStorage, ViewSeen};
#[cfg(verus_keep_ghost)]
use crate::cleanup::Dropped;
use crate::queues::chunk::retirement::sealed;
use vstd::prelude::*;

verus! {

impl<T, S: SlotStorage<T>> Chunk<T, S> {
    #[inline(always)]
    pub(in crate::queues) fn install_terminal(
        &mut self, Tracked(state): Tracked<S::Terminal>, Tracked(view): Tracked<ViewSeen>,
    )
        requires
            old(self).terminal_empty(), old(self).slot_values().len() <= usize::MAX,
            S::suffix(old(self).slot_values(), state, 0, view@),
        ensures
            final(self).terminal_ready(), final(self).slot_values() == old(self).slot_values(),
            final(self).terminal_items() == S::items(state),
            final(self).entry_location() == old(self).entry_location(),
            final(self).successor_location() == old(self).successor_location(),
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
    #[verus_spec(result =>
        with -> dropped: Tracked<Map<int, Dropped<S::Item>>>
        requires old(self).terminal_ready(),
        ensures
            final(self).terminal_empty(),
            dropped@.dom() == old(self).terminal_items().dom(),
            forall |ticket: int| #[trigger] dropped@.contains_key(ticket)
                ==> dropped@[ticket].value() == old(self).terminal_items()[ticket],
        opens_invariants any
        no_unwind
    )]
    #[allow(
        clippy::unused_unit,
        reason = "Verus returns a proof receipt alongside this unit"
    )]
    pub(in crate::queues::chunk) fn drop_slots(&mut self) {
        proof_decl! {
            let tracked (state, view) = self.terminal.borrow_mut().tracked_take();
        }
        let remaining: &mut [S] = &mut self.slots;
        let _dropped = verus_exec_expr! {
            S::drop_terminal_slice(remaining, sealed::key(), Tracked(state), Tracked(view))
        };
        proof_with! { |= _dropped }
        ()
    }
}
