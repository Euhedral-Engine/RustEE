// verus: proven
use vstd::prelude::*;

use super::storage::selected_link;
use super::{LinkProjection, ListHead, ListIdentity, ListLink, NONE, SlotStore};

#[verus_verify]
impl ListHead {
    /// Removes and returns the front slot, or `None` if empty or the slot cannot be unlinked.
    #[inline]
    #[verus_spec(removed =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).identity() == old(self).identity(),
            old(self).consistent(old(store).slots(), projection) ==> {
                &&& final(self).consistent(final(store).slots(), projection)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order())
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
            },
            old(self).spec_front() matches Some(slot) ==> final(self).unlink_state(
                old(self), old(store).slots(), final(store).slots(), projection, slot, removed == Some(slot),
            ),
            removed is Some ==> removed == old(self).spec_front(),
            removed is None ==> *final(self) == *old(self) && final(store).slots() == old(store).slots(),
            old(self).consistent(old(store).slots(), projection) ==> removed == old(self).spec_front(),
            removed matches Some(slot) ==> final(self).order() == old(self).order_without(slot),
    )]
    pub fn pop_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> Option<usize> {
        proof! { self.unchanged_slots(old(store).slots(), projection, old(self).order()); }
        let slot = self.front()?;
        proof! {
            if old(self).consistent(old(store).slots(), projection) {
                assert(old(self).order().first() == slot);
                assert(old(self).order().contains(slot));
            }
        }
        let owner = {
            proof_with! { Ghost(projection) }
            self.detach(store, slot, &mut link)
        };
        if owner.is_some() { Some(slot) } else { None }
    }

    /// Removes and returns the back slot, or `None` if empty or the slot cannot be unlinked.
    #[inline]
    #[verus_spec(removed =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).identity() == old(self).identity(),
            old(self).consistent(old(store).slots(), projection) ==> {
                &&& final(self).consistent(final(store).slots(), projection)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order())
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
            },
            old(self).spec_back() matches Some(slot) ==> final(self).unlink_state(
                old(self), old(store).slots(), final(store).slots(), projection, slot, removed == Some(slot),
            ),
            removed is Some ==> removed == old(self).spec_back(),
            removed is None ==> *final(self) == *old(self) && final(store).slots() == old(store).slots(),
            old(self).consistent(old(store).slots(), projection) ==> removed == old(self).spec_back(),
            removed matches Some(slot) ==> final(self).order() == old(self).order_without(slot),
    )]
    pub fn pop_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> Option<usize> {
        proof! { self.unchanged_slots(old(store).slots(), projection, old(self).order()); }
        let slot = self.back()?;
        proof! {
            if old(self).consistent(old(store).slots(), projection) {
                assert(old(self).order().last() == slot);
                assert(old(self).order().contains(slot));
            }
        }
        let owner = {
            proof_with! { Ghost(projection) }
            self.detach(store, slot, &mut link)
        };
        if owner.is_some() { Some(slot) } else { None }
    }

    /// Unlinks `slot` from this list.
    /// Returns `true` if `slot` was unlinked, or `false` with the state unchanged if the list is
    /// empty, `slot` is missing or belongs to a different list, or its neighbors disagree.
    #[inline]
    #[verus_spec(unlinked =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).identity() == old(self).identity(),
            old(self).consistent(old(store).slots(), projection) ==> {
                &&& final(self).consistent(final(store).slots(), projection)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order())
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
            },
            final(self).unlink_state(old(self), old(store).slots(), final(store).slots(), projection, slot, unlinked),
            old(self).consistent(old(store).slots(), projection) ==> unlinked == old(self).order().contains(slot),
            unlinked ==> final(self).order() == old(self).order_without(slot),
            !old(self).owns_slot(old(store).slots(), projection, slot) ==> !unlinked,
            !unlinked ==> *final(self) == *old(self) && final(store).slots() == old(store).slots(),
    )]
    pub fn unlink<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        mut link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        let owner = {
            proof_with! { Ghost(projection) }
            self.detach(store, slot, &mut link)
        };
        owner.is_some()
    }

    #[inline]
    #[verus_spec(owner =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(*old(link)),
        ensures final(store).valid_slots(), projection.selects(*final(link)),
            final(self).unlink_state(old(self), old(store).slots(), final(store).slots(), projection, slot, owner.is_some()),
            owner is Some ==> owner == Some(old(self).id),
            old(self).consistent(old(store).slots(), projection) ==> {
                &&& final(self).consistent(final(store).slots(), projection)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order())
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
            },
            old(self).consistent(old(store).slots(), projection) ==> owner.is_some() == old(self).order().contains(slot),
    )]
    pub(super) fn detach<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
        &mut self,
        store: &mut S,
        slot: usize,
        link: &mut F,
    ) -> Option<ListIdentity> {
        proof! {
            use_type_invariant(&*self);
            projection.selector_is_field(*old(link));
        }
        let neighbors =
            verus_exec_expr!(self.checked_neighbors(store, slot, link, Ghost(projection)));
        proof! {
            if neighbors is None && old(self).consistent(old(store).slots(), projection) {
                self.unlink_preserves(old(self), old(store).slots(), store.slots(), projection, slot, false);
            }
        }
        let (prev, next) = neighbors?;

        proof! { assert(old(self).may_detach(old(store).slots(), projection, slot)); }
        proof_decl! { let ghost orig = old(store).slots(); }
        proof_decl! { let ghost prev_before = projection.at(orig, prev)->0; }
        proof_decl! { let ghost with_prev = if prev == NONE { orig } else {
            projection.set(orig, prev, ListLink { next, ..prev_before })
        }; }
        if prev != NONE {
            proof! { assert(projection.at(store.slots(), prev) is Some); }
            let previous = verus_exec_expr!(selected_link(store, prev, link, Ghost(projection)))?;
            previous.next = next;
        } else {
            self.head = next;
        }
        proof! {
            assert(store.slots() == with_prev);
            if prev != NONE {
                projection.at_set(orig, prev, ListLink { next, ..prev_before }, next);
                projection.at_set(orig, prev, ListLink { next, ..prev_before }, slot);
            }
            assert(projection.at(with_prev, slot)->0.owner == Some(self.id));
        }
        proof_decl! { let ghost next_before = projection.at(with_prev, next)->0; }
        proof_decl! { let ghost with_next = if next == NONE { with_prev } else {
            projection.set(with_prev, next, ListLink { prev, ..next_before })
        }; }
        if next != NONE {
            proof! { assert(projection.at(store.slots(), next) is Some); }
            let following = verus_exec_expr!(selected_link(store, next, link, Ghost(projection)))?;
            following.prev = prev;
        } else {
            self.tail = prev;
        }
        proof! {
            assert(store.slots() == with_next);
            if next != NONE {
                projection.at_set(with_prev, next, ListLink { prev, ..next_before }, slot);
            }
            assert(projection.at(with_next, slot)->0.owner == Some(self.id));
        }
        proof! { assert(projection.at(store.slots(), slot) is Some); }
        let node = verus_exec_expr!(selected_link(store, slot, link, Ghost(projection)))?;
        let owner = node.detach();
        self.len -= 1;
        proof! {
            self.order = Ghost(self.order_without(slot));
            assert(store.slots() == projection.set(with_next, slot, ListLink::unlinked()));
            assert(store.slots() == Self::detach_slots(orig, projection, slot));
            assert(owner == Some(old(self).id));
            assert(self.len + 1 == old(self).len);
            assert(self.id == old(self).id);
            assert(projection.at(orig, slot)->0.prev == prev);
            assert(projection.at(orig, slot)->0.next == next);
            assert(self.head == (if prev == NONE { next } else { old(self).head }));
            assert(self.tail == (if next == NONE { prev } else { old(self).tail }));
            assert(self.order() == old(self).order_without(slot));
            assert(old(self).may_detach(orig, projection, slot));
            assert(self.same_topology(old(self).detached_head(orig, projection, slot)));
            assert(self.unlink_state(old(self), orig, store.slots(), projection, slot, true));
            if old(self).consistent(orig, projection) {
                self.unlink_preserves(old(self), orig, store.slots(), projection, slot, true);
            }
        }
        owner
    }
}

verus! {

impl ListHead {
    #[inline]
    pub(super) fn checked_neighbors<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
        &self, store: &mut S, slot: usize, link: &mut F,
        Ghost(projection): Ghost<LinkProjection<S::Item>>,
    ) -> (neighbors: Option<(usize, usize)>)
        requires old(store).valid_slots(), projection.selects(*old(link)),
        ensures final(store).valid_slots(), final(store).slots() == old(store).slots(),
            projection.selects(*final(link)),
            neighbors.is_some() == self.may_detach(old(store).slots(), projection, slot),
            neighbors matches Some((prev, next)) ==> {
                let node = projection.at(old(store).slots(), slot)->0;
                prev == node.prev && next == node.next
            },
    {
        proof { projection.selector_is_field(*old(link)); }
        if self.len == 0 || slot >= NONE {
            return None;
        }
        let node = selected_link(store, slot, link, Ghost(projection))?;
        proof { projection.restore(old(store).slots(), slot); }
        if !node.belongs_to(&self.id) {
            return None;
        }
        let (prev, next) = (node.prev, node.next);
        if (prev == NONE) != (self.head == slot) || (next == NONE) != (self.tail == slot) {
            return None;
        }
        let min_len = 1 + (if prev != NONE { 1 } else { 0 }) + (if next != NONE { 1 } else { 0 });
        if self.len < min_len {
            return None;
        }
        if prev != NONE {
            let previous = selected_link(store, prev, link, Ghost(projection))?;
            proof { projection.restore(old(store).slots(), prev); }
            if !previous.belongs_to(&self.id) || previous.next != slot {
                return None;
            }
        }
        if next != NONE {
            let following = selected_link(store, next, link, Ghost(projection))?;
            proof { projection.restore(old(store).slots(), next); }
            if !following.belongs_to(&self.id) || following.prev != slot {
                return None;
            }
        }

        Some((prev, next))
    }

    pub(super) proof fn detachable_member<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, slot: usize)
        requires self.consistent(slots, projection),
        ensures self.may_detach(slots, projection, slot) == self.order().contains(slot),
    {
        self.consistent_member(slots, projection, slot);
        let old_order = self.order();
        if old_order.contains(slot) {
            let i = old_order.index_of(slot);
            assert(0 <= i < old_order.len() && old_order[i] == slot);
            assert(projection.at(slots, old_order[i]) == Some(Self::expected_link(old_order, i, self.id)));
            if i > 0 { assert(projection.at(slots, old_order[i - 1]) == Some(Self::expected_link(old_order, i - 1, self.id))); }
            if i + 1 < old_order.len() { assert(projection.at(slots, old_order[i + 1]) == Some(Self::expected_link(old_order, i + 1, self.id))); }
            assert(self.may_detach(slots, projection, slot));
        }
    }

    #[verifier::rlimit(55)]
    proof fn unlink_preserves<T>(&self, previous: &Self, before: Seq<Option<T>>, after: Seq<Option<T>>,
        projection: LinkProjection<T>, slot: usize, unlinked: bool)
        requires projection.field(), self.unlink_state(previous, before, after, projection, slot, unlinked),
            previous.consistent(before, projection),
        ensures self.consistent(after, projection), unlinked == previous.order().contains(slot),
            Self::preserves_other_slots(before, after, previous.order()),
            self.writes_own_links(before, after, projection),
    {
        previous.detachable_member(before, projection, slot);
        let old_order = previous.order();
        if !unlinked {
            self.unchanged_slots(before, projection, old_order);
            return;
        }
        let removed = old_order.index_of(slot);
        let order = self.order();
        let prev = Self::previous_slot(old_order, removed);
        let next = Self::next_slot(old_order, removed);
        let old_prev = projection.at(before, prev)->0;
        let w_prev = if prev == NONE { before } else { projection.set(before, prev, ListLink { next, ..old_prev }) };
        let old_next = projection.at(w_prev, next)->0;
        let w_next = if next == NONE { w_prev } else { projection.set(w_prev, next, ListLink { prev, ..old_next }) };
        old_order.remove_ensures(removed);
        assert(order == old_order.remove(removed));
        assert forall|i: int, j: int| 0 <= i < j < order.len() implies #[trigger] order[i] != #[trigger] order[j] by {
            assert(order[i] == old_order[if i < removed { i } else { i + 1 }]);
            assert(order[j] == old_order[if j < removed { j } else { j + 1 }]);
        }
        if prev != NONE {
            projection.at_set(before, prev, ListLink { next, ..old_prev }, next);
            projection.at_set(before, prev, ListLink { next, ..old_prev }, slot);
        }
        if next != NONE {
            projection.at_set(w_prev, next, ListLink { prev, ..old_next }, slot);
        }
        assert forall|i: int| 0 <= i < order.len() implies {
            let s = #[trigger] order[i];
            s < NONE && projection.at(after, s) == Some(Self::expected_link(order, i, self.id))
        } by {
            let s = order[i];
            let old_i = if i < removed { i } else { i + 1 };
            assert(s == old_order[old_i]);
            assert(s != slot);
            assert(projection.at(before, s) == Some(Self::expected_link(old_order, old_i, previous.id)));
            if prev != NONE {
                projection.at_set(before, prev, ListLink { next, ..old_prev }, s);
                if s == prev { assert(old_i == removed - 1); }
            }
            if next != NONE {
                projection.at_set(w_prev, next, ListLink { prev, ..old_next }, s);
                if s == next { assert(old_i == removed + 1); }
            }
            projection.at_set(w_next, slot, ListLink::unlinked(), s);
        }
        assert(self.ordered(after, projection));
        assert forall|s: usize| #[trigger] self.owns_slot(after, projection, s) implies order.contains(s) by {
            if prev != NONE { projection.at_set(before, prev, ListLink { next, ..old_prev }, s); }
            if next != NONE { projection.at_set(w_prev, next, ListLink { prev, ..old_next }, s); }
            projection.at_set(w_next, slot, ListLink::unlinked(), s);
            assert(s != slot && previous.owns_slot(before, projection, s));
            let i = choose|i: int| 0 <= i < old_order.len() && old_order[i] == s;
            assert(i != removed);
            assert(order[if i < removed { i } else { i - 1 }] == s);
        }
        self.unlink_preserves_slots(previous, before, after, projection, slot);
    }

    proof fn unlink_preserves_slots<T>(&self, previous: &Self, before: Seq<Option<T>>, after: Seq<Option<T>>,
        projection: LinkProjection<T>, slot: usize)
        requires projection.field(), self.unlink_state(previous, before, after, projection, slot, true),
            previous.ordered(before, projection), self.ordered(after, projection), previous.order().contains(slot),
        ensures Self::preserves_other_slots(before, after, previous.order()), self.writes_own_links(before, after, projection),
    {
        let old_order = previous.order();
        let order = self.order();
        let removed = old_order.index_of(slot);
        assert(projection.at(before, old_order[removed]) == Some(Self::expected_link(old_order, removed, previous.id)));
        let prev = Self::previous_slot(old_order, removed);
        let next = Self::next_slot(old_order, removed);
        let old_prev = projection.at(before, prev)->0;
        let w_prev = if prev == NONE { before } else { projection.set(before, prev, ListLink { next, ..old_prev }) };
        let old_next = projection.at(w_prev, next)->0;
        let w_next = if next == NONE { w_prev } else { projection.set(w_prev, next, ListLink { prev, ..old_next }) };
        old_order.remove_ensures(removed);
        assert(order == old_order.remove(removed));
        assert(after == projection.set(w_next, slot, ListLink::unlinked()));
        if prev != NONE { projection.at_set(before, prev, ListLink { next, ..old_prev }, slot); }
        if next != NONE { projection.at_set(w_prev, next, ListLink { prev, ..old_next }, slot); }
        assert(Self::preserves_other_slots(before, after, old_order)) by {
            reveal(ListHead::preserves_other_slots);
            assert forall|s: usize| s < before.len() && !old_order.contains(s)
                implies #[trigger] after[s as int] == before[s as int] by {
                if prev != NONE { assert(old_order[removed - 1] == prev); }
                if next != NONE { assert(old_order[removed + 1] == next); }
                assert(s != slot && (prev == NONE || s != prev) && (next == NONE || s != next));
            }
        }
        projection.at_set(w_next, slot, ListLink::unlinked(), slot);
        assert forall|s: usize| old_order.contains(s) && !order.contains(s) implies
            #[trigger] projection.at(after, s) == Some(ListLink::unlinked())
            || projection.at(after, s) == projection.at(before, s) by {
            let i = choose|i: int| 0 <= i < old_order.len() && old_order[i] == s;
            if i != removed {
                assert(order[if i < removed { i } else { i - 1 }] == s);
            }
        }
        self.writes_own_links_on(before, after, projection, old_order);
    }
}

} // verus!
