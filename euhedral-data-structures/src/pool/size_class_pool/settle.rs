// verus: proven
//! Reading a popped value and returning its slot, from the pair the class stack handed out, and
//! one step of the drain over a detached chain.

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewSeen};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::EMPTY_INDEX;
#[cfg(verus_keep_ghost)]
use super::ReturnRights;
use super::SizeClassPool;
#[cfg(verus_keep_ghost)]
use super::construction::{class_link_namespace, startup_bitmap_namespace};
#[cfg(verus_keep_ghost)]
use super::proof::{PairChain, SlotPair, actors_after_pop, actors_ready, top as chain_top};
#[cfg(verus_keep_ghost)]
use super::value_slots::{SlotActors, SlotReturn};
#[cfg(verus_keep_ghost)]
use crate::pool::banked_lifo::trusted::ActorPhase;

verus! {

impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// The class head reads the same links the slots own, in the pool's shared banked storage.
    pub(super) open spec fn walks_class(&self, class: nat, base: int) -> bool {
        &&& class < CLASSES
        &&& self.head_at(class).uses(&self.lifo, class_link_namespace(base))
        &&& self.head_at(class).links() == self.slots.link_directory()
        &&& self.slots.capacity() == self.lifo.capacity() as nat
    }
}

} // verus!

#[verus_verify]
impl<const CLASSES: usize> SizeClassPool<CLASSES> {
    /// Reads the value of a popped slot, then returns the slot, in that order.
    ///
    /// The pair is the one the class stack held for `idx`. It is consumed here: the value lease
    /// goes to the slot return together with the link permission and the returning actor, and
    /// the credit follows the read.
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "the proof returns the receipt and remaining rights"
    )]
    #[verus_spec(value =>
        with Ghost(base): Ghost<int>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(pair): Tracked<SlotPair>, Tracked(actors): Tracked<SlotActors>,
            Tracked(rights): Tracked<ReturnRights>
            -> out: Tracked<(SlotReturn, ReturnRights)>
        requires
            self.slots.well_formed(startup_bitmap_namespace(base)),
            pair.held(&self.slots, idx, old(view)@),
            actors.matches(self.slots.slot_actor_id(), ActorPhase::Returning(idx)),
            rights.valid_for(self.credit_id()), rights.next_id() < rights.end_id(),
        ensures
            value == pair.value.lease.value_owner().value,
            out@.1.spent_next(rights),
            out@.0.receipt.instance_id() == self.credit_id(),
            out@.0.receipt.element().0 == rights.next_id(),
            out@.0.receipt.element().2.returned_slot == Some(idx as nat),
            out@.0.publication.instance_id() == self.credit_id(),
            out@.0.publication.element().0 == idx,
            out@.0.publication.element().1.1.contains(old(view)@),
            final(view)@.contains(old(view)@),
        no_unwind
    )]
    pub(super) fn finish_pop(&self, idx: u32) -> u64 {
        proof_decl! {
            let tracked SlotPair { value: published, link } = pair;
            let ghost before = view@;
        }
        let value = {
            proof_with! { Tracked(view), Tracked(&published) }
            self.slots.read(idx)
        };
        proof_decl! {
            let ghost after = view@;
            let tracked returned;
            SlotPair { value: published, link }.held_after(&self.slots, idx, before, after);
            ThreadView::contains_trans(after, before, published.view);
        }
        proof_with! {
            Ghost(base), Tracked(view), Tracked((published, link, actors)), Tracked(rights)
                => Tracked(returned)
        }
        self.return_next_slot(idx);
        proof_decl! {
            ThreadView::contains_trans(view@, after, before);
            ThreadView::contains_trans(returned.0.publication.element().1.1, after, before);
        }
        proof_with! { |= Tracked(returned) }
        value
    }

    /// One step of the walk: the top pair is read, its successor loaded and its slot returned.
    #[inline]
    #[verus_spec(value =>
        with Ghost(base): Ghost<int>, Ghost(class): Ghost<nat>, Tracked(view): Tracked<&mut ViewSeen>,
            Tracked(chain): Tracked<PairChain>, Tracked(actors): Tracked<Map<nat, SlotActors>>,
            Tracked(rights): Tracked<ReturnRights>
            -> out: Tracked<(PairChain, Map<nat, SlotActors>, ReturnRights, SlotReturn)>
        requires
            self.slots.well_formed(startup_bitmap_namespace(base)),
            self.walks_class(class, base),
            chain.valid(&self.slots),
            *old(next) == chain_top(chain.order), *old(next) != EMPTY_INDEX,
            old(view)@.contains(chain.view),
            actors_ready(chain.order, actors, self.slots.slot_actor_id()),
            rights.valid_for(self.credit_id()), rights.next_id() < rights.end_id(),
        ensures
            value == chain.pairs[chain.order[0] as nat].value.lease.value_owner().value,
            out@.0.valid(&self.slots),
            out@.0.order == chain.order.drop_first(),
            out@.0.view == chain.view,
            *final(next) == chain_top(out@.0.order),
            final(view)@.contains(old(view)@),
            actors_ready(out@.0.order, out@.1, self.slots.slot_actor_id()),
            out@.2.spent_next(rights),
            out@.3.receipt.instance_id() == self.credit_id(),
            out@.3.receipt.element().0 == rights.next_id(),
            out@.3.receipt.element().2.returned_slot == Some(chain.order[0] as nat),
            out@.3.publication.instance_id() == self.credit_id(),
            out@.3.publication.element().0 == chain.order[0],
            out@.3.publication.element().1.1.contains(old(view)@),
        no_unwind
    )]
    pub(super) fn walk_step(&self, next: &mut u32) -> u64 {
        let idx = *next;
        proof_decl! {
            let ghost before_read = view@;
            let ghost order = chain.order;
            assert(chain.order.len() > 0);
            assert(idx == chain.order[0]);
            assert(chain.order.contains(idx));
            let tracked (rest, popped) = chain.pop(&self.slots, view@);
            let tracked mut actors = actors;
            let ghost actors_before = actors;
            let tracked actor = actors.tracked_remove(idx as nat);
            actors_after_pop(order, actors_before, actors, self.slots.slot_actor_id());
            self.slots.published_in_range(idx, popped.value);
            let tracked SlotPair { value: published, link } = popped;
        }
        let value = {
            proof_with! { Tracked(view), Tracked(&published) }
            self.slots.read(idx)
        };
        proof_decl! {
            let ghost after_read = view@;
            SlotPair { value: published, link }.held_after(&self.slots, idx, before_read, after_read);
            self.slots.published_in_range(idx, published);
            self.lifo.owns_successor(&self.head_at(class), idx, link, after_read, class_link_namespace(base));
        }
        let following = {
            proof_decl! { let ghost read; }
            proof_with! { Tracked(view), Tracked(&link) => Ghost(read) }
            self.lifo.successor(idx)
        };
        *next = following;
        proof_decl! {
            let ghost after_succ = view@;
            SlotPair { value: published, link }.held_after(&self.slots, idx, after_read, after_succ);
            let tracked both;
        }
        proof_with! {
            Ghost(base), Tracked(view), Tracked((published, link, actor)), Tracked(rights)
                => Tracked(both)
        }
        self.return_next_slot(idx);
        proof_decl! {
            let tracked (returned, spent) = both;
            ThreadView::contains_trans(after_succ, after_read, before_read);
            ThreadView::contains_trans(view@, after_succ, before_read);
            ThreadView::contains_trans(returned.publication.element().1.1, after_succ, before_read);
        }
        proof_with! { |= Tracked((rest, actors, spent, returned)) }
        value
    }
}
