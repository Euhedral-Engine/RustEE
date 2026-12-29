// verus: proven
use std::mem::swap;

use vstd::prelude::*;

use super::storage::selected_link;
use super::{LinkProjection, ListHead, ListIdentity, ListLink, NONE, SlotStore};

#[cfg(verus_keep_ghost)]
use crate::collections::verus::intrusive_list::{no_repeated_slots, scan, scan_properties};

#[verus_verify]
impl ListHead {
    /// Moves all nodes from `other` to the back of `self` and empties `other`.
    /// Returns false with both lists unchanged when a checked link disagrees with the store.
    /// An empty destination checks only the source endpoints. A populated destination checks
    /// its own tail and the full source chain.
    #[verus_spec(appended =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(),
            !appended ==> *final(self) == *old(self) && *final(other) == *old(other)
                && final(store).slots() == old(store).slots(),
            if appended && old(self).spec_len() == 0 && old(other).spec_len() > 0 {
                final(self).identity() == old(other).identity() && final(other).identity() == old(self).identity()
            } else {
                final(self).identity() == old(self).identity() && final(other).identity() == old(other).identity()
            },
            final(self).append_state(
                final(other), old(self), old(other), old(store).slots(), final(store).slots(), projection, appended,
            ),
            old(self).consistent(old(store).slots(), projection) && old(other).consistent(old(store).slots(), projection) ==> {
                &&& final(self).consistent(final(store).slots(), projection)
                &&& final(other).consistent(final(store).slots(), projection)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order() + old(other).order())
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
                &&& appended ==> final(self).order() == old(self).order() + old(other).order() && final(other).order().len() == 0
                &&& old(self).spec_len() + old(other).spec_len() <= usize::MAX ==> appended
            },
    )]
    pub fn append<S: SlotStore + ?Sized>(
        &mut self,
        other: &mut Self,
        store: &mut S,
        link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        proof! {
            projection.selector_is_field(link);
            use_type_invariant(&*self);
            use_type_invariant(&*other);
            if self.id == other.id {
                self.authority.borrow_mut().bounded_with(other.authority.borrow());
                assert(false);
            }
        }
        let appended =
            verus_exec_expr!(self.append_selected(other, store, link, Ghost(projection)));
        proof! {
            if old(self).consistent(old(store).slots(), projection)
                && old(other).consistent(old(store).slots(), projection) {
                self.append_preserves(other, old(self), old(other), old(store).slots(), store.slots(), projection, appended);
                self.append_preserves_slots(other, old(self), old(other), old(store).slots(), store.slots(), projection, appended);
            }
        }
        appended
    }

    /// Unlinks every node in `O(len)` time, resetting each node's [`ListLink`].
    /// Returns false with the state unchanged if its chain does not match the store.
    #[verus_spec(cleared =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).identity() == old(self).identity(), final(self).clear_state(old(self), old(store).slots(), final(store).slots(), projection, cleared),
            old(self).consistent(old(store).slots(), projection) ==> {
                &&& cleared && final(self).consistent(final(store).slots(), projection)
                &&& Self::preserves_other_slots(old(store).slots(), final(store).slots(), old(self).order())
                &&& final(self).writes_own_links(old(store).slots(), final(store).slots(), projection)
            },
            !cleared ==> *final(self) == *old(self) && final(store).slots() == old(store).slots(),
            cleared ==> final(self).order().len() == 0,
    )]
    pub fn clear<S: SlotStore + ?Sized>(
        &mut self,
        store: &mut S,
        link: impl FnMut(&mut S::Item) -> &mut ListLink,
    ) -> bool {
        proof! { projection.selector_is_field(link); }
        let cleared = verus_exec_expr!(self.clear_selected(store, link, Ghost(projection)));
        proof! {
            if old(self).consistent(old(store).slots(), projection) {
                self.clear_preserves(old(self), old(store).slots(), store.slots(), projection, cleared);
            }
        }
        cleared
    }
}

verus! {

impl ListHead {
    #[inline]
    fn write_link<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink, const CLEAR: bool>(
        store: &mut S, index: usize, link: &mut F, owner: &ListIdentity,
        Ghost(projection): Ghost<LinkProjection<S::Item>>,
    ) -> (next: Option<usize>)
        requires old(store).valid_slots(), projection.selects(*old(link)),
        ensures final(store).valid_slots(), projection.selects(*final(link)),
            match projection.at(old(store).slots(), index) {
                Some(old_link) => next == Some(old_link.next)
                    && final(store).slots() == projection.set(
                        old(store).slots(), index, Self::rewritten_node(old_link, *owner, CLEAR)),
                None => next is None && final(store).slots() == old(store).slots(),
            },
    {
        let node = selected_link(store, index, link, Ghost(projection))?;
        let next = node.next;
        if CLEAR {
            let _owner = node.detach();
        } else {
            node.owner = Some(owner.clone());
        }
        Some(next)
    }

    #[inline]
    #[verifier::rlimit(18)]
    fn rewrite_chain<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink, const CLEAR: bool>(
        &self, store: &mut S, link: &mut F, owner: &ListIdentity,
        Ghost(projection): Ghost<LinkProjection<S::Item>>,
    ) -> (rewritten: bool)
        requires old(store).valid_slots(), projection.selects(*old(link)),
            self.selected_chain(old(store).slots(), projection) is Some,
        ensures rewritten, final(store).valid_slots(), projection.selects(*final(link)),
            final(store).slots() == projection.rewrite(old(store).slots(), self.selected_chain(old(store).slots(), projection)->0,
                Self::transformation(*owner, CLEAR)),
    {
        let ghost before = old(store).slots();
        let ghost order = self.selected_chain(before, projection)->0;
        let ghost transform = Self::transformation(*owner, CLEAR);
        proof {
            scan_properties(projection, before, self.id, self.head, NONE, self.tail, self.len as nat);
            no_repeated_slots(projection, before, order);
            assert(order.take(0) =~= Seq::<usize>::empty());
            projection.rewrite_empty(before, transform);
        }
        let mut cursor = self.head;
        let mut count = 0;
        while count < self.len
            invariant
                before == old(store).slots(), transform == Self::transformation(*owner, CLEAR),
                order == self.selected_chain(before, projection)->0,
                order.len() == self.len, order.no_duplicates(),
                forall|i: int| 0 <= i < order.len() ==> {
                    let index = #[trigger] order[i];
                    let selected = projection.at(before, index);
                    selected is Some && selected->0.next == if i + 1 == order.len() { NONE } else { order[i + 1] }
                },
                count <= order.len(), cursor == if count < order.len() { order[count as int] } else { NONE },
                store.slots() == projection.rewrite(before, order.take(count as int), transform),
                store.valid_slots(), projection.selects(*link),
            decreases self.len - count,
        {
            let ghost at = count as int;
            let ghost index = cursor;
            let ghost original = projection.at(before, index);
            let ghost prior = store.slots();
            proof {
                assert(index == order[at]);
                projection.rewrite_step(before, order, at, transform);
                assert(projection.at(prior, index) == original);
                assert(original is Some);
            }
            let Some(next) = Self::write_link::<S, F, CLEAR>(store, cursor, link, owner, Ghost(projection)) else {
                proof { assert(false); }
                return false;
            };
            cursor = next;
            count += 1;
            proof {
                assert(store.slots() == projection.set(prior, index, transform(original->0)));
                assert(cursor == (if count < order.len() { order[count as int] } else { NONE }));
                assert(store.slots() == projection.rewrite(before, order.take(count as int), transform));
            }
        }
        proof { assert(order.take(order.len() as int) =~= order); }
        true
    }

    #[inline]
    #[verifier::rlimit(18)]
    fn append_selected<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
        &mut self,
        other: &mut Self,
        store: &mut S,
        mut link: F,
        Ghost(projection): Ghost<LinkProjection<S::Item>>,
    ) -> (appended: bool)
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).append_state(
            final(other), old(self), old(other), old(store).slots(), final(store).slots(), projection, appended),
    {
        proof { projection.selector_is_field(link); }
        if other.is_empty() {
            return true;
        }
        if self.is_empty() {
            if !other.checked_end(store, &mut link, false, Ghost(projection))
                || !other.checked_end(store, &mut link, true, Ghost(projection)) {
                return false;
            }
            swap(self, other);
            return true;
        }
        let Some(len) = self.len.checked_add(other.len) else {
            return false;
        };
        if !self.checked_end(store, &mut link, true, Ghost(projection))
            || !other.chain_matches(store, &mut link, Ghost(projection)) {
            return false;
        }
        let ghost before = old(store).slots();
        let ghost chain = other.selected_chain(before, projection)->0;
        let ghost owner = self.id;
        let ghost relabel = Self::transformation(self.id, false);
        proof {
            use_type_invariant(&*self);
            use_type_invariant(&*other);
            if self.id == other.id {
                self.authority.borrow_mut().bounded_with(other.authority.borrow());
                assert(false);
            }
            scan_properties(projection, before, other.id, other.head, NONE, other.tail, other.len as nat);
            assert(!chain.contains(self.tail)) by {
                if chain.contains(self.tail) {
                    let at = choose|i: int| 0 <= i < chain.len() && chain[i] == self.tail;
                    assert(projection.at(before, chain[at])->0.owner == Some(other.id));
                }
            }
        }
        if !other.rewrite_chain::<S, F, false>(store, &mut link, &self.id, Ghost(projection)) {
            return false;
        }
        let ghost relabeled = projection.rewrite(before, chain, relabel);
        proof {
            assert(store.slots() == relabeled);
            projection.rewritten_at(before, chain, relabel, self.tail);
            assert(chain[0] == other.head);
            projection.rewritten_at(before, chain, relabel, other.head);
        }
        let Some(tail) = selected_link(store, self.tail, &mut link, Ghost(projection)) else {
            proof { assert(false); }
            return false;
        };
        tail.next = other.head;
        proof {
            let updated = ListLink { next: other.head, ..projection.at(relabeled, self.tail)->0 };
            projection.at_set(relabeled, self.tail, updated, other.head);
            assert(store.slots() == projection.set(relabeled, self.tail, updated));
        }
        let Some(head) = selected_link(store, other.head, &mut link, Ghost(projection)) else {
            proof { assert(false); }
            return false;
        };
        head.prev = self.tail;
        self.tail = other.tail;
        self.len = len;
        other.head = NONE;
        other.tail = NONE;
        other.len = 0;
        proof {
            self.order = Ghost(self.order() + chain);
            other.order = Ghost(Seq::empty());
        }
        true
    }

    fn chain_matches<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
        &self,
        store: &mut S,
        link: &mut F,
        Ghost(projection): Ghost<LinkProjection<S::Item>>,
    ) -> (matches: bool)
        requires old(store).valid_slots(), projection.selects(*old(link)),
        ensures final(store).valid_slots(), final(store).slots() == old(store).slots(),
            projection.selects(*final(link)), matches == (self.selected_chain(old(store).slots(), projection) is Some),
    {
        proof { projection.selector_is_field(*old(link)); }
        let mut cursor = self.head;
        let mut previous = NONE;
        let mut remaining = self.len;
        let ghost original = old(store).slots();
        while remaining != 0
            invariant
                original == store.slots(), original == old(store).slots(),
                store.valid_slots(), projection.selects(*link), projection.field(),
                (self.selected_chain(original, projection) is Some)
                    == (scan(projection, original, self.id, cursor, previous, self.tail, remaining as nat) is Some),
            decreases remaining,
        {
            reveal(scan);
            if cursor >= NONE {
                return false;
            }
            let Some(current) = selected_link(store, cursor, link, Ghost(projection)) else {
                return false;
            };
            proof { projection.restore(original, cursor); }
            if !current.belongs_to(&self.id) || current.prev != previous {
                return false;
            }
            previous = cursor;
            cursor = current.next;
            remaining -= 1;
        }
        proof { reveal(scan); }
        previous == self.tail && cursor == NONE
    }

    #[inline]
    #[verifier::rlimit(18)]
    fn clear_selected<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
        &mut self,
        store: &mut S,
        mut link: F,
        Ghost(projection): Ghost<LinkProjection<S::Item>>,
    ) -> (cleared: bool)
        requires old(store).valid_slots(), projection.selects(link),
        ensures final(store).valid_slots(), final(self).clear_state(old(self), old(store).slots(), final(store).slots(), projection, cleared),
    {
        proof { use_type_invariant(&*self); }
        if !self.chain_matches(store, &mut link, Ghost(projection)) {
            return false;
        }
        if !self.rewrite_chain::<S, F, true>(store, &mut link, &self.id, Ghost(projection)) {
            return false;
        }
        self.head = NONE;
        self.tail = NONE;
        self.len = 0;
        proof { self.order = Ghost(Seq::empty()); }
        true
    }

    proof fn scan_from_order<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, at: int)
        requires self.ordered(slots, projection), 0 <= at <= self.order().len(),
        ensures ({
            let order = self.order();
            let cursor = if at == order.len() { NONE } else { order[at] };
            let previous = if at == 0 { NONE } else { order[at - 1] };
            scan(projection, slots, self.id, cursor, previous, self.tail, (order.len() - at) as nat) == Some(order.skip(at))
        }),
        decreases self.order().len() - at,
    {
        reveal(scan);
        let order = self.order();
        if at < order.len() {
            assert(projection.at(slots, order[at]) == Some(Self::expected_link(order, at, self.id)));
            self.scan_from_order(slots, projection, at + 1);
            assert(seq![order[at]] + order.skip(at + 1) =~= order.skip(at));
        } else {
            assert(order.skip(at) =~= Seq::<usize>::empty());
        }
    }

    proof fn ordered_chain<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>)
        requires self.ordered(slots, projection),
        ensures self.selected_chain(slots, projection) == Some(self.order()),
    {
        self.scan_from_order(slots, projection, 0);
        assert(self.order().skip(0) =~= self.order());
    }

    #[verifier::rlimit(20)]
    proof fn clear_preserves<T>(&self, previous: &Self, before: Seq<Option<T>>, after: Seq<Option<T>>,
        projection: LinkProjection<T>, cleared: bool)
        requires projection.field(), self.clear_state(previous, before, after, projection, cleared),
            previous.consistent(before, projection),
        ensures cleared, self.consistent(after, projection),
            Self::preserves_other_slots(before, after, previous.order()),
            self.writes_own_links(before, after, projection),
    {
        previous.ordered_chain(before, projection);
        self.empty_ordered(after, projection);
        let order = previous.order();
        let detach = Self::transformation(previous.id, true);
        projection.rewrite_preserves_slots(before, order, detach);
        assert forall|slot: usize| order.contains(slot) && !self.order().contains(slot) implies
            #[trigger] projection.at(after, slot) == Some(ListLink::unlinked())
            || projection.at(after, slot) == projection.at(before, slot) by {
            previous.consistent_member(before, projection, slot);
            projection.rewritten_at(before, order, detach, slot);
        }
        self.writes_own_links_on(before, after, projection, order);
        assert forall|slot: usize| #[trigger] self.owns_slot(after, projection, slot)
            implies self.order().contains(slot) by {
            if order.contains(slot) {
                previous.consistent_member(before, projection, slot);
                projection.rewritten_at(before, order, detach, slot);
                assert(false);
            } else {
                projection.rewrite_keeps_unselected(before, order, detach, slot);
                assert(previous.owns_slot(before, projection, slot));
                assert(false);
            }
        }
    }

    proof fn append_preserves_slots<T>(&self, source: &Self, previous: &Self, old_source: &Self,
        before: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>, appended: bool)
        requires self.append_state(source, previous, old_source, before, after, projection, appended),
            previous.ordered(before, projection), old_source.ordered(before, projection), self.ordered(after, projection),
        ensures Self::preserves_other_slots(before, after, previous.order() + old_source.order()),
            self.writes_own_links(before, after, projection),
    {
        let left = previous.order();
        let right = old_source.order();
        let changed = left + right;
        if !appended || left.len() == 0 || right.len() == 0 {
            self.unchanged_slots(before, projection, changed);
            return;
        }
        old_source.ordered_chain(before, projection);
        assert(self.order() == changed);
        let tail = previous.tail;
        let head = old_source.head;
        assert(changed[left.len() - 1] == tail && changed[left.len() as int] == head);
        assert(changed.contains(tail) && changed.contains(head));
        let relay = Self::transformation(previous.id, false);
        let relabeled = projection.rewrite(before, right, relay);
        let joined = projection.set(relabeled, tail, ListLink { next: head, ..projection.at(relabeled, tail)->0 });
        assert(after == projection.set(joined, head, ListLink { prev: tail, ..projection.at(joined, head)->0 }));
        projection.rewrite_preserves_slots(before, right, relay);
        assert(Self::preserves_other_slots(before, after, changed)) by {
            reveal(ListHead::preserves_other_slots);
            assert forall|s: usize| s < before.len() && !changed.contains(s)
                implies #[trigger] after[s as int] == before[s as int] by {
                if right.contains(s) {
                    let i = choose|i: int| 0 <= i < right.len() && right[i] == s;
                    assert(changed[left.len() + i] == s);
                    assert(changed.contains(s));
                }
                assert(s != tail && s != head);
                assert(relabeled[s as int] == before[s as int]);
                assert(joined[s as int] == relabeled[s as int]);
            }
        }
        self.writes_own_links_on(before, after, projection, changed);
    }

    #[verifier::spinoff_prover]
    proof fn append_preserves_ordered<T>(&self, source: &Self, previous: &Self, old_source: &Self,
        before: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>)
        requires projection.field(), previous.id != old_source.id,
            previous.order().len() > 0, old_source.order().len() > 0,
            old_source.selected_chain(before, projection) == Some(old_source.order()),
            self.append_state(source, previous, old_source, before, after, projection, true),
            previous.consistent(before, projection), old_source.consistent(before, projection),
        ensures self.ordered(after, projection),
    {
        let left = previous.order();
        let right = old_source.order();
        let order = self.order();
        let relay = Self::transformation(previous.id, false);
        let relabeled = projection.rewrite(before, right, relay);
        let tail = previous.tail;
        let head = old_source.head;
        let end = ListLink { next: head, ..projection.at(relabeled, tail)->0 };
        let joined = projection.set(relabeled, tail, end);
        let start = ListLink { prev: tail, ..projection.at(joined, head)->0 };
        assert(tail == left[left.len() - 1]);
        assert(head == right[0]);
        previous.consistent_member(before, projection, tail);
        old_source.consistent_member(before, projection, tail);
        previous.consistent_member(before, projection, head);
        old_source.consistent_member(before, projection, head);
        assert(!right.contains(tail) && !left.contains(head) && tail != head);
        projection.rewritten_at(before, right, relay, tail);
        projection.rewritten_at(before, right, relay, head);
        assert(projection.at(before, tail) == Some(Self::expected_link(left, left.len() - 1, previous.id)));
        assert(projection.at(before, head) == Some(Self::expected_link(right, 0, old_source.id)));
        projection.at_set(relabeled, tail, end, head);
        assert forall|i: int| 0 <= i < order.len() implies {
            let s = #[trigger] order[i];
            s < NONE && projection.at(after, s) == Some(Self::expected_link(order, i, self.id))
        } by {
            let s = order[i];
            previous.consistent_member(before, projection, s);
            old_source.consistent_member(before, projection, s);
            projection.rewritten_at(before, right, relay, s);
            projection.at_set(relabeled, tail, end, s);
            projection.at_set(joined, head, start, s);
            if i < left.len() {
                assert(s == left[i] && left.contains(s) && !right.contains(s) && s != head);
                assert(projection.at(before, s) == Some(Self::expected_link(left, i, previous.id)));
                assert((s == tail) == (i == left.len() - 1));
            } else {
                let k = i - left.len();
                assert(s == right[k] && right.contains(s) && !left.contains(s) && s != tail);
                assert(projection.at(before, s) == Some(Self::expected_link(right, k, old_source.id)));
                assert((s == head) == (k == 0));
            }
        }
        assert(order.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < j < order.len()
                implies #[trigger] order[i] != #[trigger] order[j] by {
                if i < left.len() && j >= left.len() && order[i] == order[j] {
                    previous.consistent_member(before, projection, order[i]);
                    old_source.consistent_member(before, projection, order[j]);
                }
            }
        }
        assert(projection.path(after, order));
        assert(self.ordered(after, projection));
    }

    #[verifier::spinoff_prover]
    proof fn append_preserves_ownership<T>(&self, source: &Self, previous: &Self, old_source: &Self,
        before: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>)
        requires projection.field(), previous.id != old_source.id,
            previous.order().len() > 0, old_source.order().len() > 0,
            old_source.selected_chain(before, projection) == Some(old_source.order()),
            self.append_state(source, previous, old_source, before, after, projection, true),
            previous.consistent(before, projection), old_source.consistent(before, projection),
        ensures
            forall|slot: usize| #[trigger] self.owns_slot(after, projection, slot)
                ==> self.order().contains(slot),
            forall|slot: usize| #[trigger] source.owns_slot(after, projection, slot)
                ==> source.order().contains(slot),
    {
        let left = previous.order();
        let right = old_source.order();
        let order = self.order();
        let relay = Self::transformation(previous.id, false);
        let relabeled = projection.rewrite(before, right, relay);
        let tail = previous.tail;
        let head = old_source.head;
        let end = ListLink { next: head, ..projection.at(relabeled, tail)->0 };
        let joined = projection.set(relabeled, tail, end);
        let start = ListLink { prev: tail, ..projection.at(joined, head)->0 };
        previous.consistent_member(before, projection, tail);
        old_source.consistent_member(before, projection, tail);
        projection.rewritten_at(before, right, relay, tail);
        projection.rewritten_at(before, right, relay, head);
        projection.at_set(relabeled, tail, end, head);
        assert forall|slot: usize| #[trigger] self.owns_slot(after, projection, slot)
            implies order.contains(slot) by {
            projection.at_set(relabeled, tail, end, slot);
            projection.at_set(joined, head, start, slot);
            if right.contains(slot) {
                let i = choose|i: int| 0 <= i < right.len() && right[i] == slot;
                assert(order[left.len() + i] == slot);
            } else {
                projection.rewrite_keeps_unselected(before, right, relay, slot);
                assert(previous.owns_slot(before, projection, slot));
                let i = choose|i: int| 0 <= i < left.len() && left[i] == slot;
                assert(order[i] == slot);
            }
        }
        assert forall|slot: usize| #[trigger] source.owns_slot(after, projection, slot)
            implies source.order().contains(slot) by {
            projection.at_set(relabeled, tail, end, slot);
            projection.at_set(joined, head, start, slot);
            if right.contains(slot) {
                old_source.consistent_member(before, projection, slot);
                projection.rewritten_at(before, right, relay, slot);
                assert(false);
            } else {
                projection.rewrite_keeps_unselected(before, right, relay, slot);
                assert(old_source.owns_slot(before, projection, slot));
                assert(false);
            }
        }
    }

    #[verifier::rlimit(85)]
    #[verifier::spinoff_prover]
    proof fn append_preserves<T>(&self, source: &Self, previous: &Self, old_source: &Self,
        before: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>, appended: bool)
        requires projection.field(), previous.id != old_source.id,
            self.append_state(source, previous, old_source, before, after, projection, appended),
            previous.consistent(before, projection), old_source.consistent(before, projection),
        ensures self.consistent(after, projection), source.consistent(after, projection),
            appended ==> self.order() == previous.order() + old_source.order() && source.order().len() == 0,
            previous.spec_len() + old_source.spec_len() <= usize::MAX ==> appended,
    {
        let left = previous.order();
        let right = old_source.order();
        if right.len() == 0 || left.len() == 0 {
            if right.len() > 0 {
                assert(projection.at(before, right.first()) == Some(Self::expected_link(right, 0, old_source.id)));
                assert(projection.at(before, right.last()) == Some(Self::expected_link(right, right.len() - 1, old_source.id)));
            }
            assert(self.order() =~= left + right);
            return;
        }
        assert(projection.at(before, left.last()) == Some(Self::expected_link(left, left.len() - 1, previous.id)));
        old_source.ordered_chain(before, projection);
        if !appended { return; }
        self.append_preserves_ordered(source, previous, old_source, before, after, projection);
        source.empty_ordered(after, projection);
        self.append_preserves_ownership(source, previous, old_source, before, after, projection);
    }
}

} // verus!
