// verus: proven
use vstd::prelude::*;

use super::storage::selected_link;
use super::{ListHead, ListIdentity, ListLink, NONE, SlotStore};

#[cfg(verus_keep_ghost)]
use super::LinkProjection;

#[verus_verify]
impl ListHead {
    /// Appends `slot` to the back of the list.
    ///
    /// Returns `false` with the list and its slots unchanged if the slot is absent, already
    /// linked, or out of range, or if the current tail does not match the store.
    #[inline]
    #[verus_spec(pushed =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).identity() == old(self).identity(),
            final(self).push_state(old(self), old(store).slots(), final(store).slots(), projection, slot, true, pushed),
            old(self).ordered(old(store).slots(), projection) ==> final(self).ordered(final(store).slots(), projection),
            old(self).consistent(old(store).slots(), projection) ==> final(self).consistent(final(store).slots(), projection),
            old(self).ordered(old(store).slots(), projection) ==> {
                &&& pushed == old(self).accepts_slot(old(store).slots(), projection, slot)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order().push(slot))
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
            },
            !pushed ==> *final(self) == *old(self) && final(store).slots() == old(store).slots(),
            pushed ==> final(self).order() == old(self).order().push(slot),
    )]
    pub fn push_back<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        proof! { projection.selector_is_field(link); }
        let pushed = {
            proof_with! { Ghost(projection) }
            self.link_back(store, slot, None, link)
        };
        proof! { self.push_preserves(old(self), old(store).slots(), store.slots(), projection, slot, true, pushed); }
        pushed
    }

    #[inline]
    #[verus_spec(pushed =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
            owner is None || owner == Some(old(self).id),
        ensures final(store).valid_slots(),
            final(self).push_state(old(self), old(store).slots(), final(store).slots(), projection, slot, true, pushed),
    )]
    pub(super) fn link_back<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
        &mut self,
        store: &mut S,
        slot: usize,
        owner: Option<ListIdentity>,
        mut link: F,
    ) -> bool {
        proof! {
            use_type_invariant(&*self);
            projection.selector_is_field(link);
        }
        if slot >= NONE || self.len == usize::MAX {
            return false;
        }
        let Some(node_link) =
            verus_exec_expr!(selected_link(store, slot, &mut link, Ghost(projection)))
        else {
            return false;
        };
        proof! { projection.restore(old(store).slots(), slot); }
        if node_link.is_linked() {
            return false;
        }
        let end = self.tail;
        if end == NONE {
            node_link.prev = NONE;
            node_link.next = NONE;
            node_link.owner = Some(match owner {
                Some(owner) => owner,
                None => self.id.clone(),
            });
            self.head = slot;
            self.tail = slot;
            self.len += 1;
            proof! { self.order = Ghost(self.order().push(slot)); }
            return true;
        }
        let Some(end_link) =
            verus_exec_expr!(selected_link(store, end, &mut link, Ghost(projection)))
        else {
            return false;
        };
        proof! { projection.restore(old(store).slots(), end); }
        if !end_link.belongs_to(&self.id) || end_link.next != NONE {
            return false;
        }
        end_link.next = slot;
        let Some(node_link) =
            verus_exec_expr!(selected_link(store, slot, &mut link, Ghost(projection)))
        else {
            proof! { assert(false); }
            return false;
        };
        node_link.prev = end;
        node_link.next = NONE;
        node_link.owner = Some(match owner {
            Some(owner) => owner,
            None => self.id.clone(),
        });
        self.tail = slot;
        self.len += 1;
        proof! { self.order = Ghost(self.order().push(slot)); }
        true
    }

    /// Prepends `slot` to the front of the list.
    ///
    /// Returns `false` with the list and its slots unchanged if the slot is absent, already
    /// linked, or out of range, or if the current head does not match the store.
    #[inline]
    #[verus_spec(pushed =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).identity() == old(self).identity(),
            final(self).push_state(old(self), old(store).slots(), final(store).slots(), projection, slot, false, pushed),
            old(self).ordered(old(store).slots(), projection) ==> final(self).ordered(final(store).slots(), projection),
            old(self).consistent(old(store).slots(), projection) ==> final(self).consistent(final(store).slots(), projection),
            old(self).ordered(old(store).slots(), projection) ==> {
                &&& pushed == old(self).accepts_slot(old(store).slots(), projection, slot)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order().push(slot))
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
            },
            !pushed ==> *final(self) == *old(self) && final(store).slots() == old(store).slots(),
            pushed ==> final(self).order() == seq![slot] + old(self).order(),
    )]
    pub fn push_front<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        slot: usize,
        link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        proof! { projection.selector_is_field(link); }
        let pushed = {
            proof_with! { Ghost(projection) }
            self.link_front(store, slot, None, link)
        };
        proof! { self.push_preserves(old(self), old(store).slots(), store.slots(), projection, slot, false, pushed); }
        pushed
    }

    #[inline]
    #[verus_spec(pushed =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
            owner is None || owner == Some(old(self).id),
        ensures final(store).valid_slots(),
            final(self).push_state(old(self), old(store).slots(), final(store).slots(), projection, slot, false, pushed),
    )]
    pub(super) fn link_front<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
        &mut self,
        store: &mut S,
        slot: usize,
        owner: Option<ListIdentity>,
        mut link: F,
    ) -> bool {
        proof! {
            use_type_invariant(&*self);
            projection.selector_is_field(link);
        }
        if slot >= NONE || self.len == usize::MAX {
            return false;
        }
        let Some(node_link) =
            verus_exec_expr!(selected_link(store, slot, &mut link, Ghost(projection)))
        else {
            return false;
        };
        proof! { projection.restore(old(store).slots(), slot); }
        if node_link.is_linked() {
            return false;
        }
        let end = self.head;
        if end == NONE {
            node_link.prev = NONE;
            node_link.next = NONE;
            node_link.owner = Some(match owner {
                Some(owner) => owner,
                None => self.id.clone(),
            });
            self.head = slot;
            self.tail = slot;
            self.len += 1;
            proof! { self.order = Ghost(seq![slot] + self.order()); }
            return true;
        }
        let Some(end_link) =
            verus_exec_expr!(selected_link(store, end, &mut link, Ghost(projection)))
        else {
            return false;
        };
        proof! { projection.restore(old(store).slots(), end); }
        if !end_link.belongs_to(&self.id) || end_link.prev != NONE {
            return false;
        }
        end_link.prev = slot;
        let Some(node_link) =
            verus_exec_expr!(selected_link(store, slot, &mut link, Ghost(projection)))
        else {
            proof! { assert(false); }
            return false;
        };
        node_link.next = end;
        node_link.prev = NONE;
        node_link.owner = Some(match owner {
            Some(owner) => owner,
            None => self.id.clone(),
        });
        self.head = slot;
        self.len += 1;
        proof! { self.order = Ghost(seq![slot] + self.order()); }
        true
    }
}

verus! {

impl ListHead {
    #[verifier::spinoff_prover]
    #[verifier::rlimit(24)]
    pub(super) proof fn push_preserves<T>(&self, previous: &Self, before: Seq<Option<T>>, after: Seq<Option<T>>,
        projection: LinkProjection<T>, slot: usize, back: bool, pushed: bool)
        requires projection.field(), self.push_state(previous, before, after, projection, slot, back, pushed),
        ensures previous.ordered(before, projection) ==> self.ordered(after, projection),
            previous.consistent(before, projection) ==> self.consistent(after, projection),
            previous.ordered(before, projection) ==> pushed == previous.accepts_slot(before, projection, slot),
            previous.ordered(before, projection) ==> Self::preserves_other_slots(before, after, previous.order().push(slot)),
            previous.ordered(before, projection) ==> self.writes_own_links(before, after, projection),
    {
        reveal(ListHead::preserves_other_slots);
        if previous.ordered(before, projection) && previous.order().len() > 0 {
            let at = if back { previous.order().len() - 1 } else { 0 };
            let end = if back { previous.tail } else { previous.head };
            assert(previous.order()[at] == end);
            assert(projection.at(before, end) == Some(Self::expected_link(previous.order(), at, previous.id)));
        }
        if !previous.ordered(before, projection) { return; }
        if !pushed {
            self.unchanged_slots(before, projection, previous.order().push(slot));
            return;
        }
        let old_order = previous.order();
        let order = self.order();
        let end = if back { previous.tail } else { previous.head };
        let new_at = if back { old_order.len() as int } else { 0int };
        let neighbor = projection.at(before, end)->0;
        let adjusted = if back { ListLink { next: slot, ..neighbor } } else { ListLink { prev: slot, ..neighbor } };
        let inserted = ListLink { prev: if back { end } else { NONE }, next: if back { NONE } else { end }, owner: Some(previous.id) };
        let intermediate = if end == NONE { before } else { projection.set(before, end, adjusted) };
        assert forall|s: usize| s < before.len() && !old_order.push(slot).contains(s)
            implies #[trigger] after[s as int] == before[s as int] by {
            assert(old_order.push(slot)[old_order.len() as int] == slot);
            if end != NONE {
                let at = if back { old_order.len() - 1 } else { 0 };
                assert(old_order.push(slot)[at] == end);
            }
        }
        assert(!old_order.contains(slot)) by {
            if old_order.contains(slot) {
                let i = choose|i: int| 0 <= i < old_order.len() && old_order[i] == slot;
                assert(projection.at(before, old_order[i]) == Some(Self::expected_link(old_order, i, previous.id)));
            }
        }
        assert(order[new_at] == slot);
        assert forall|at: int| 0 <= at < order.len() && at != new_at implies {
            let i = if back { at } else { at - 1 };
            #[trigger] order[at] == old_order[i] && 0 <= i < old_order.len()
        } by {};
        assert forall|i: int, j: int| 0 <= i < j < order.len() implies #[trigger] order[i] != #[trigger] order[j] by {};
        assert forall|at: int| 0 <= at < order.len() implies {
            let s = #[trigger] order[at];
            s < NONE && projection.at(after, s) == Some(Self::expected_link(order, at, self.id))
        } by {
            let s = order[at];
            if end != NONE {
                projection.at_set(before, end, adjusted, s);
                projection.at_set(before, end, adjusted, slot);
            }
            projection.at_set(intermediate, slot, inserted, s);
            if at == new_at {
                assert(inserted == Self::expected_link(order, at, self.id));
            } else {
                let i = if back { at } else { at - 1 };
                assert(projection.at(before, old_order[i]) == Some(Self::expected_link(old_order, i, previous.id)));
                if s == end {
                    let edge_at = if back { old_order.len() - 1 } else { 0 };
                    assert(old_order[edge_at] == end);
                    assert(i == edge_at);
                }
            }
        }
        assert(self.ordered(after, projection));
        let changed = old_order.push(slot);
        assert forall|s: usize| #[trigger] changed.contains(s) implies order.contains(s) by {
            let i = choose|i: int| 0 <= i < changed.len() && changed[i] == s;
            assert(order[if i == old_order.len() { new_at } else if back { i } else { i + 1 }] == s);
        }
        self.writes_own_links_on(before, after, projection, changed);
        if previous.consistent(before, projection) {
            assert forall|s: usize| #[trigger] self.owns_slot(after, projection, s) implies order.contains(s) by {
                if end != NONE {
                    projection.at_set(before, end, adjusted, s);
                    projection.at_set(before, end, adjusted, slot);
                }
                projection.at_set(intermediate, slot, inserted, s);
                if s == slot {
                    assert(order[new_at] == s);
                } else {
                    if s == end && end != NONE {
                        assert(old_order[if back { old_order.len() - 1 } else { 0 }] == s);
                    }
                    assert(previous.owns_slot(before, projection, s));
                    let i = choose|i: int| 0 <= i < old_order.len() && old_order[i] == s;
                    assert(order[if back { i } else { i + 1 }] == s);
                }
            }
        }
    }
}

} // verus!
