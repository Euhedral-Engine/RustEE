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
    #[allow(dead_code, reason = "terminal dispatch is composed separately")]
    pub(in crate::queues::chunk) fn install_terminal(
        &mut self, Tracked(state): Tracked<S::Terminal>, Tracked(view): Tracked<ViewSeen>,
    )
        requires
            old(self).terminal_empty(), old(self).slot_values().len() <= usize::MAX,
            S::suffix(old(self).slot_values(), state, 0, view@),
        ensures
            final(self).terminal_ready(), final(self).slot_values() == old(self).slot_values(),
            final(self).terminal_items() == S::items(state),
        opens_invariants none
        no_unwind
    {
        proof { *self.terminal.borrow_mut() = Some((state, view)); }
    }
}

} // verus!

#[verus_verify]
#[verus_spec(
    with Ghost(original): Ghost<Seq<S>>,
        Ghost(offset): Ghost<int>,
        Tracked(pending): Tracked<S::Terminal>,
        Tracked(view): Tracked<ViewSeen>,
        Tracked(acc): Tracked<&mut Map<int, Dropped<S::Item>>>,
        Ghost(all): Ghost<Map<int, S::Item>>
        -> out: Tracked<S::Terminal>
    requires
        0 <= offset,
        offset + old(remaining)@.len() <= original.len() <= usize::MAX,
        old(remaining)@ == original.subrange(offset, offset + old(remaining)@.len()),
        S::suffix(original, pending, offset, view@),
        old(acc).dom().disjoint(S::items(pending).dom()),
        old(acc).dom().union(S::items(pending).dom()) == all.dom(),
        forall |t: int| #[trigger] old(acc).contains_key(t) ==> old(acc)[t].value() == all[t],
        forall |t: int| #[trigger] S::items(pending).contains_key(t) ==> S::items(pending)[t] == all[t],
    ensures
        S::suffix(original, out@, offset + old(remaining)@.len(), view@),
        final(acc).dom().disjoint(S::items(out@).dom()),
        final(acc).dom().union(S::items(out@).dom()) == all.dom(),
        forall |t: int| #[trigger] final(acc).contains_key(t) ==> final(acc)[t].value() == all[t],
        forall |t: int| #[trigger] S::items(out@).contains_key(t) ==> S::items(out@)[t] == all[t],
    decreases old(remaining)@.len(),
    opens_invariants any
    no_unwind
)]
#[allow(
    clippy::unused_unit,
    reason = "Verus returns the updated terminal state alongside this unit"
)]
fn drop_slot_range<T, S: SlotStorage<T>>(remaining: &mut [S]) {
    let len = remaining.len();
    proof_decl! {
        let tracked mut current = pending;
    }
    if len == 1 {
        verus_exec_expr! {{
            let slot = &mut remaining[0];
            proof {
                assert(0 <= offset < original.len() <= usize::MAX);
                assert((offset as usize) as int == offset);
                assert(*slot == original[(offset as usize) as int]);
            }
            let ghost before = current;
            let _out = S::drop_terminal(
                slot,
                sealed::key(),
                Ghost(original),
                Ghost(offset as usize),
                Tracked(current),
                Tracked(view),
            );
            proof {
                current = _out.0.get();
                let tracked item = _out.1.get();
                if let Some(ticket) = S::slot_ticket(before, offset) {
                    acc.tracked_insert(ticket, item.tracked_unwrap());
                }
                assert(acc.dom().union(S::items(current).dom()) =~= all.dom());
            }
        }}
    } else if len > 1 {
        let mid = len / 2;
        let split = remaining.split_at_mut(mid);
        proof_decl! {
            assert(split.0@ =~= original.subrange(offset, offset + mid as int));
            assert(split.1@ =~= original.subrange(offset + mid as int, offset + len as int));
            let tracked mid_state;
            let tracked end_state;
        }
        {
            proof_with! {
                Ghost(original), Ghost(offset), Tracked(current), Tracked(view),
                Tracked(acc), Ghost(all) => Tracked(mid_state)
            }
            drop_slot_range::<T, S>(split.0);
        }
        {
            proof_with! {
                Ghost(original), Ghost(offset + mid as int), Tracked(mid_state), Tracked(view),
                Tracked(acc), Ghost(all) => Tracked(end_state)
            }
            drop_slot_range::<T, S>(split.1);
        }
        proof! { current = end_state; }
    }
    proof_with! { |= Tracked(current) }
    ()
}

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
            let ghost all = S::items(state);
            let tracked mut acc = Map::<int, Dropped<S::Item>>::tracked_empty();
            let tracked finished;
        }
        let remaining: &mut [S] = &mut self.slots;
        proof_decl! {
            let ghost original = remaining@;
            assert(original =~= original.subrange(0, original.len() as int));
            assert(acc.dom().union(S::items(state).dom()) =~= all.dom());
        }
        {
            proof_with! {
                Ghost(original), Ghost(0int), Tracked(state), Tracked(view),
                Tracked(&mut acc), Ghost(all) => Tracked(finished)
            }
            drop_slot_range::<T, S>(remaining);
        }
        proof! {
            S::finish(original, finished, view@);
            assert(acc.dom() =~= all.dom());
        }
        proof_with! { |= Tracked(acc) }
        ()
    }
}
