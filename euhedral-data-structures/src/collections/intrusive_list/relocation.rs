// verus: proven
use vstd::prelude::*;

use super::{ListHead, ListLink, SlotStore};

#[cfg(verus_keep_ghost)]
use super::{LinkProjection, NONE};

#[verus_verify]
impl ListHead {
    /// Moves an already-linked `slot` to the front of this list in `O(1)` time.
    /// Returns `false` with the state unchanged if it cannot be unlinked or the front does not
    /// match the store.
    #[inline]
    #[verus_spec(moved =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).identity() == old(self).identity(), final(self).move_state(
            old(self), old(store).slots(), final(store).slots(), projection, slot, false, moved,
        ),
            old(self).consistent(old(store).slots(), projection) ==> {
                &&& final(self).consistent(final(store).slots(), projection)
                &&& moved == old(self).order().contains(slot)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order())
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
            },
            !moved ==> *final(self) == *old(self) && final(store).slots() == old(store).slots(),
            moved ==> final(self).order() == if old(self).spec_front() == Some(slot) { old(self).order() } else { seq![slot] + old(self).order_without(slot) },
    )]
    pub fn move_to_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        proof! {
            self.unchanged_slots(old(store).slots(), projection, old(self).order());
            projection.selector_is_field(link);
            if old(self).consistent(old(store).slots(), projection) {
                self.detachable_member(old(store).slots(), projection, slot);
                if self.order().len() > 0 {
                    let i = if false { self.order().len() - 1 } else { 0 };
                    assert(self.order()[i] == self.head);
                    assert(projection.at(old(store).slots(), self.order()[i]) == Some(Self::expected_link(self.order(), i, self.id)));
                    assert(self.end_matches(old(store).slots(), projection, false));
                }
            }
        }
        if self.head == slot {
            return verus_exec_expr!(self.checked_neighbors(
                store,
                slot,
                &mut link,
                Ghost(projection)
            ))
            .is_some();
        }
        let matches =
            verus_exec_expr!(self.checked_end(store, &mut link, false, Ghost(projection)));
        if !matches {
            return false;
        }
        let Some(owner) = ({
            proof_with! { Ghost(projection) }
            self.detach(store, slot, &mut link)
        }) else {
            return false;
        };
        proof! {
            self.end_survives_detach(old(self), old(store).slots(), store.slots(), projection, slot, false);
        }
        proof_decl! { let ghost detached = *self; let ghost neighboring_slots = store.slots(); }
        let moved = {
            proof_with! { Ghost(projection) }
            self.link_front(store, slot, Some(owner), link)
        };
        proof! {
            self.push_preserves(&detached, neighboring_slots, store.slots(), projection, slot, false, moved);
            if old(self).consistent(old(store).slots(), projection) {
                Self::relocation_preserves_slots(old(self).order(), detached.order(), slot,
                    old(store).slots(), neighboring_slots, store.slots());
                assert(detached.identity() == old(self).identity() && self.identity() == detached.identity());
                self.combine_own_writes(old(store).slots(), neighboring_slots, store.slots(), projection, &detached);
            }
        }
        moved
    }

    /// Moves an already-linked `slot` to the back of this list in `O(1)` time.
    /// Returns `false` with the state unchanged if it cannot be unlinked or the back does not
    /// match the store.
    #[inline]
    #[verus_spec(moved =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).identity() == old(self).identity(), final(self).move_state(
            old(self), old(store).slots(), final(store).slots(), projection, slot, true, moved,
        ),
            old(self).consistent(old(store).slots(), projection) ==> {
                &&& final(self).consistent(final(store).slots(), projection)
                &&& moved == old(self).order().contains(slot)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order())
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
            },
            !moved ==> *final(self) == *old(self) && final(store).slots() == old(store).slots(),
            moved ==> final(self).order() == if old(self).spec_back() == Some(slot) { old(self).order() } else { old(self).order_without(slot).push(slot) },
    )]
    pub fn move_to_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        proof! {
            self.unchanged_slots(old(store).slots(), projection, old(self).order());
            projection.selector_is_field(link);
            if old(self).consistent(old(store).slots(), projection) {
                self.detachable_member(old(store).slots(), projection, slot);
                if self.order().len() > 0 {
                    let i = if true { self.order().len() - 1 } else { 0 };
                    assert(self.order()[i] == self.tail);
                    assert(projection.at(old(store).slots(), self.order()[i]) == Some(Self::expected_link(self.order(), i, self.id)));
                    assert(self.end_matches(old(store).slots(), projection, true));
                }
            }
        }
        if self.tail == slot {
            return verus_exec_expr!(self.checked_neighbors(
                store,
                slot,
                &mut link,
                Ghost(projection)
            ))
            .is_some();
        }
        let matches = verus_exec_expr!(self.checked_end(store, &mut link, true, Ghost(projection)));
        if !matches {
            return false;
        }
        let Some(owner) = ({
            proof_with! { Ghost(projection) }
            self.detach(store, slot, &mut link)
        }) else {
            return false;
        };
        proof! {
            self.end_survives_detach(old(self), old(store).slots(), store.slots(), projection, slot, true);
        }
        proof_decl! { let ghost detached = *self; let ghost neighboring_slots = store.slots(); }
        let moved = {
            proof_with! { Ghost(projection) }
            self.link_back(store, slot, Some(owner), link)
        };
        proof! {
            self.push_preserves(&detached, neighboring_slots, store.slots(), projection, slot, true, moved);
            if old(self).consistent(old(store).slots(), projection) {
                Self::relocation_preserves_slots(old(self).order(), detached.order(), slot,
                    old(store).slots(), neighboring_slots, store.slots());
                assert(detached.identity() == old(self).identity() && self.identity() == detached.identity());
                self.combine_own_writes(old(store).slots(), neighboring_slots, store.slots(), projection, &detached);
            }
        }
        moved
    }
}

verus! {

impl ListHead {
    proof fn end_survives_detach<T>(
        &self, previous: &Self, before: Seq<Option<T>>, after: Seq<Option<T>>,
        projection: LinkProjection<T>, slot: usize, back: bool,
    )
        requires previous.end_matches(before, projection, back),
            slot != (if back { previous.tail } else { previous.head }),
            projection.field(),
            self.unlink_state(previous, before, after, projection, slot, true),
        ensures self.end_matches(after, projection, back),
            projection.at(after, slot) == Some(ListLink::unlinked()),
            self.len < usize::MAX,
    {
        let end = if back { previous.tail } else { previous.head };
        let original = projection.at(before, slot)->0;
        let prev = original.prev;
        let next = original.next;
        if back {
            assert(next != NONE);
            if prev == end { assert(false); }
        } else {
            assert(prev != NONE);
            if next == end { assert(false); }
        }
        let with_prev = if prev == NONE { before } else {
            let updated = ListLink { next, ..projection.at(before, prev)->0 };
            projection.at_set(before, prev, updated, end);
            projection.at_set(before, prev, updated, next);
            projection.at_set(before, prev, updated, slot);
            projection.set(before, prev, updated)
        };
        let with_next = if next == NONE { with_prev } else {
            let updated = ListLink { prev, ..projection.at(with_prev, next)->0 };
            projection.at_set(with_prev, next, updated, end);
            projection.at_set(with_prev, next, updated, slot);
            projection.set(with_prev, next, updated)
        };
        projection.at_set(with_next, slot, ListLink::unlinked(), slot);
        projection.at_set(with_next, slot, ListLink::unlinked(), end);
    }

    proof fn combine_own_writes<T>(&self,
        before: Seq<Option<T>>, intermediate: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>, writer: &Self)
        requires self.identity() == writer.identity(),
            writer.writes_own_links(before, intermediate, projection),
            self.writes_own_links(intermediate, after, projection),
        ensures self.writes_own_links(before, after, projection),
    { reveal(ListHead::writes_own_links); }

    proof fn relocation_preserves_slots<T>(order: Seq<usize>, detached: Seq<usize>, slot: usize,
        before: Seq<Option<T>>, intermediate: Seq<Option<T>>, after: Seq<Option<T>>)
        requires order.contains(slot), detached == order.remove(order.index_of(slot)),
            Self::preserves_other_slots(before, intermediate, order),
            Self::preserves_other_slots(intermediate, after, detached.push(slot)),
        ensures Self::preserves_other_slots(before, after, order),
    {
        reveal(ListHead::preserves_other_slots);
        order.remove_ensures(order.index_of(slot));
        assert forall|s: usize| s < before.len() && !order.contains(s)
            implies #[trigger] after[s as int] == before[s as int] by {
            if detached.push(slot).contains(s) {
                let i = choose|i: int| 0 <= i < detached.push(slot).len() && detached.push(slot)[i] == s;
                assert(i < detached.len());
                let old_i = if i < order.index_of(slot) { i } else { i + 1 };
                assert(order[old_i] == s);
            }
            assert(intermediate[s as int] == before[s as int]);
        }
    }
}

} // verus!
