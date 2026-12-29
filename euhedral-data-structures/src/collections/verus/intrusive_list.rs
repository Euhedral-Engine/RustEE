// verus: proven
use super::super::intrusive_list::{
    LinkProjection, ListHead, ListIdentity, ListIter, ListLink, NONE, SlotStore,
};
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpecImpl;
use vstd::std_specs::iter::DoubleEndedIteratorSpecImpl;
use vstd::std_specs::iter::IteratorSpecImpl;

verus! {

impl<T> LinkProjection<T> {
    pub open spec fn field(self) -> bool {
        &&& forall|item: T| #[trigger] (self.write)(item, (self.read)(item)) == item
        &&& forall|item: T, link: ListLink|
            (self.read)(#[trigger] (self.write)(item, link)) == link
    }

    #[verifier::prophetic]
    #[verifier::opaque]
    pub open spec fn selects<F: FnMut(&mut T) -> &mut ListLink>(self, select: F) -> bool {
        &&& self.field()
        &&& forall|item: &mut T| #[trigger] call_requires(select, (item,))
        &&& forall|item: &mut T, link: &mut ListLink|
            #[trigger] call_ensures(select, (item,), link) ==> {
                &&& *link == (self.read)(*item)
                &&& *final(item) == (self.write)(*item, *final(link))
            }
    }

    pub proof fn selector_is_field<F: FnMut(&mut T) -> &mut ListLink>(self, select: F)
        requires self.selects(select),
        ensures self.field(),
    { reveal(LinkProjection::selects); }

    #[verifier::prophetic]
    pub open spec fn reads<F: Fn(&T) -> &ListLink>(self, select: F) -> bool {
        &&& forall|item: &T| #[trigger] call_requires(select, (item,))
        &&& forall|item: &T, link: &ListLink|
            #[trigger] call_ensures(select, (item,), link) ==> *link == (self.read)(*item)
    }

    pub(in crate::collections) open spec fn span(self, slots: Seq<Option<T>>, order: Seq<usize>, first: usize, last: usize, len: usize) -> bool {
        &&& len == order.len()
        &&& first == if len == 0 { NONE } else { order.first() }
        &&& last == if len == 0 { NONE } else { order.last() }
        &&& self.path(slots, order)
    }

    pub(in crate::collections) open spec fn path(self, slots: Seq<Option<T>>, order: Seq<usize>) -> bool {
        forall|i: int| 0 <= i < order.len() ==> {
            let index = #[trigger] order[i];
            let link = self.at(slots, index);
            &&& index < NONE && link is Some
            &&& i > 0 ==> link->0.link_before() == order[i - 1]
            &&& i + 1 < order.len() ==> link->0.link_after() == order[i + 1]
        }
    }

    pub(in crate::collections) proof fn shorten(self, slots: Seq<Option<T>>, order: Seq<usize>, from_front: bool)
        requires self.path(slots, order), 0 < order.len() <= usize::MAX,
        ensures {
            let rest = if from_front { order.drop_first() } else { order.drop_last() };
            self.span(slots, rest,
                if rest.len() == 0 { NONE } else { rest.first() },
                if rest.len() == 0 { NONE } else { rest.last() },
                rest.len() as usize)
        },
    {
        let rest = if from_front { order.drop_first() } else { order.drop_last() };
        assert forall|i: int| 0 <= i < rest.len() implies {
            let index = #[trigger] rest[i];
            let link = self.at(slots, index);
            &&& index < NONE && link is Some
            &&& i > 0 ==> link->0.link_before() == rest[i - 1]
            &&& i + 1 < rest.len() ==> link->0.link_after() == rest[i + 1]
        } by {
            let at = if from_front { i + 1 } else { i };
            assert(rest[i] == order[at]);
        }
    }

    pub(in crate::collections) closed spec fn rewrite(
        self, slots: Seq<Option<T>>, indices: Seq<usize>, transform: spec_fn(ListLink) -> ListLink,
    ) -> Seq<Option<T>> {
        Seq::new(slots.len(), |i: int| if i <= usize::MAX && indices.contains(i as usize) {
            let item = slots[i]->0;
            Some((self.write)(item, transform((self.read)(item))))
        } else { slots[i] })
    }

    pub(in crate::collections) proof fn rewrite_empty(self, slots: Seq<Option<T>>, transform: spec_fn(ListLink) -> ListLink)
        ensures self.rewrite(slots, Seq::empty(), transform) == slots,
    {
        assert(self.rewrite(slots, Seq::empty(), transform) =~= slots);
    }

    pub(in crate::collections) proof fn rewrite_preserves_slots(
        self, slots: Seq<Option<T>>, indices: Seq<usize>, transform: spec_fn(ListLink) -> ListLink,
    )
        ensures ListHead::preserves_other_slots(slots, self.rewrite(slots, indices, transform), indices),
    {
        reveal(ListHead::preserves_other_slots);
        let updated = self.rewrite(slots, indices, transform);
        assert forall|slot: usize| slot < slots.len() && !indices.contains(slot)
            implies #[trigger] updated[slot as int] == slots[slot as int] by {}
    }

    pub(in crate::collections) proof fn rewrite_keeps_unselected(
        self, slots: Seq<Option<T>>, indices: Seq<usize>, transform: spec_fn(ListLink) -> ListLink, slot: usize,
    )
        requires !indices.contains(slot),
        ensures self.at(self.rewrite(slots, indices, transform), slot) == self.at(slots, slot),
    {}

    pub(in crate::collections) proof fn rewritten_at(
        self, slots: Seq<Option<T>>, indices: Seq<usize>, transform: spec_fn(ListLink) -> ListLink, slot: usize,
    )
        requires self.field(), self.at(slots, slot) is Some,
        ensures self.at(self.rewrite(slots, indices, transform), slot) == Some(
            if indices.contains(slot) { transform(self.at(slots, slot)->0) } else { self.at(slots, slot)->0 }),
    {
        let item = slots[slot as int]->0;
        let link = transform((self.read)(item));
        assert((self.read)((self.write)(item, link)) == link);
    }

    pub(in crate::collections) proof fn rewrite_step(
        self, slots: Seq<Option<T>>, indices: Seq<usize>, count: int, transform: spec_fn(ListLink) -> ListLink,
    )
        requires 0 <= count < indices.len(), indices.no_duplicates(), self.at(slots, indices[count]) is Some,
        ensures ({
            let index = indices[count];
            let done = self.rewrite(slots, indices.take(count), transform);
            &&& self.at(done, index) == self.at(slots, index)
            &&& self.set(done, index, transform(self.at(slots, index)->0)) == self.rewrite(slots, indices.take(count + 1), transform)
        }),
    {
        broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
        broadcast use vstd::seq_lib::lemma_seq_take_contains;
        broadcast use vstd::seq_lib::lemma_seq_take_len;
        broadcast use vstd::seq_lib::lemma_seq_take_index;
        let index = indices[count];
        let prefix = indices.take(count);
        let extended = indices.take(count + 1);
        assert(!prefix.contains(index)) by {
            if prefix.contains(index) {
                let i = choose|i: int| 0 <= i < prefix.len() && prefix[i] == index;
                assert(prefix[i] == indices[i]);
            }
        }
        assert(extended == prefix.push(index)) by {
            assert(extended =~= prefix.push(index));
        }
        let done = self.rewrite(slots, prefix, transform);
        let next = self.rewrite(slots, extended, transform);
        let updated = self.set(done, index, transform(self.at(slots, index)->0));
        assert forall|i: int| 0 <= i < slots.len() implies #[trigger] updated[i] == next[i] by {
            if i == index {
                assert(done[i] == slots[i]);
                assert(extended.contains(index));
            } else if i <= usize::MAX {
                assert(i as usize != index);
                assert(extended.contains(i as usize) == prefix.contains(i as usize));
            }
        }
        assert(updated =~= next);
    }

    pub proof fn restore(self, slots: Seq<Option<T>>, index: usize)
        requires self.field(), self.at(slots, index) is Some,
        ensures self.set(slots, index, self.at(slots, index)->0) == slots,
    {
        let old_item = slots[index as int]->0;
        assert((self.write)(old_item, (self.read)(old_item)) == old_item);
        assert(slots.update(index as int, slots[index as int]) =~= slots);
    }

    pub proof fn at_set(self, slots: Seq<Option<T>>, index: usize, link: ListLink, observed: usize)
        requires self.field(), index < slots.len(), slots[index as int] is Some,
        ensures self.at(self.set(slots, index, link), observed) ==
            (if observed == index { Some(link) } else { self.at(slots, observed) }),
    {
        let old_item = slots[index as int]->0;
        assert((self.read)((self.write)(old_item, link)) == link);
    }

    pub open spec fn at(self, slots: Seq<Option<T>>, index: usize) -> Option<ListLink> {
        if index < slots.len() && slots[index as int] is Some {
            Some((self.read)(slots[index as int]->0))
        } else {
            None
        }
    }

    pub open spec fn set(self, slots: Seq<Option<T>>, index: usize, link: ListLink) -> Seq<Option<T>> {
        slots.update(index as int, Some((self.write)(slots[index as int]->0, link)))
    }
}

#[verifier::opaque]
pub(in crate::collections) open spec fn scan<T>(
    projection: LinkProjection<T>, slots: Seq<Option<T>>, owner: ListIdentity,
    cursor: usize, previous: usize, tail: usize, remaining: nat,
) -> Option<Seq<usize>>
    decreases remaining,
{
    if remaining == 0 {
        if cursor == NONE && previous == tail { Some(Seq::empty()) } else { None }
    } else if cursor >= NONE {
        None
    } else {
        match projection.at(slots, cursor) {
            Some(link) if link.owned_by(owner) && link.link_before() == previous =>
                match scan(projection, slots, owner, link.link_after(), cursor, tail, (remaining - 1) as nat) {
                    Some(rest) => Some(seq![cursor] + rest),
                    None => None,
                },
            _ => None,
        }
    }
}

pub(in crate::collections) proof fn scan_properties<T>(
    projection: LinkProjection<T>, slots: Seq<Option<T>>, owner: ListIdentity,
    cursor: usize, previous: usize, tail: usize, remaining: nat,
)
    requires scan(projection, slots, owner, cursor, previous, tail, remaining) is Some,
    ensures ({
        let order = scan(projection, slots, owner, cursor, previous, tail, remaining)->0;
        &&& order.len() == remaining
        &&& if remaining == 0 { cursor == NONE && previous == tail }
            else { order.first() == cursor && order.last() == tail }
        &&& forall|i: int| 0 <= i < order.len() ==> {
            let index = #[trigger] order[i];
            let link = projection.at(slots, index);
            &&& index < NONE && link is Some
            &&& link->0.owned_by(owner)
            &&& link->0.link_before() == if i == 0 { previous } else { order[i - 1] }
            &&& link->0.link_after() == if i + 1 == order.len() { NONE } else { order[i + 1] }
        }
    }),
    decreases remaining,
{
    reveal(scan);
    if remaining == 0 {
        return;
    }
    let link = projection.at(slots, cursor)->0;
    let rest = scan(projection, slots, owner, link.link_after(), cursor, tail, (remaining - 1) as nat)->0;
    scan_properties(projection, slots, owner, link.link_after(), cursor, tail, (remaining - 1) as nat);
    let order = seq![cursor] + rest;
    assert forall|i: int| 0 <= i < order.len() implies {
        let index = #[trigger] order[i];
        let observed = projection.at(slots, index);
        &&& index < NONE && observed is Some
        &&& observed->0.owned_by(owner)
        &&& observed->0.link_before() == if i == 0 { previous } else { order[i - 1] }
        &&& observed->0.link_after() == if i + 1 == order.len() { NONE } else { order[i + 1] }
    } by {
        if i == 0 {
            assert(order[i] == cursor);
        } else {
            assert(order[i] == rest[i - 1]);
        }
    }
}

/// The boundary predecessor is the sentinel and every stored predecessor is structural.
pub(in crate::collections) proof fn no_repeated_slots<T>(projection: LinkProjection<T>, slots: Seq<Option<T>>, order: Seq<usize>)
    requires forall|i: int| 0 <= i < order.len() ==> {
        let slot = #[trigger] order[i];
        &&& slot < NONE
        &&& projection.at(slots, slot)->0.link_before() == if i == 0 { NONE } else { order[i - 1] }
    },
    ensures order.no_duplicates(),
{
    assert forall |i: int, j: int| 0 <= i < j < order.len()
        implies #[trigger] order[i] != #[trigger] order[j] by {
        unique_at(projection, slots, order, i, j);
    }
}

proof fn unique_at<T>(projection: LinkProjection<T>, slots: Seq<Option<T>>, order: Seq<usize>, i: int, j: int)
    requires 0 <= i < j < order.len(), forall|k: int| 0 <= k < order.len() ==> {
        let slot = #[trigger] order[k];
        &&& slot < NONE
        &&& projection.at(slots, slot)->0.link_before() == if k == 0 { NONE } else { order[k - 1] }
    },
    ensures order[i] != order[j],
    decreases i,
{
    if i == 0 {
        assert(order[j - 1] < NONE);
    } else {
        unique_at(projection, slots, order, i - 1, j - 1);
    }
}

impl PartialEqSpecImpl for ListIdentity {
    open spec fn obeys_eq_spec() -> bool { true }

    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}

impl PartialEqSpecImpl for ListLink {
    open spec fn obeys_eq_spec() -> bool { true }

    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}

impl PartialEqSpecImpl for ListHead {
    open spec fn obeys_eq_spec() -> bool { true }

    open spec fn eq_spec(&self, other: &Self) -> bool { self.spec_eq(other) }
}

impl<S: SlotStore + ?Sized, F: Fn(&S::Item) -> &ListLink> IteratorSpecImpl for ListIter<'_, S, F> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { self.recorded_order() is Some }

    open spec fn remaining(&self) -> Seq<usize> { self.recorded_order()->0 }

    open spec fn produces(&self) -> Seq<bool> { Seq::new(self.recorded_order()->0.len(), |_i: int| true) }

    open spec fn decrease(&self) -> Option<nat> { Some(self.available() as nat) }

    open spec fn peek(&self, index: int) -> Option<usize> {
        if self.recorded_order() is Some && 0 <= index < self.recorded_order()->0.len() {
            Some(self.recorded_order()->0[index])
        } else { None }
    }
}

impl<S: SlotStore + ?Sized, F: Fn(&S::Item) -> &ListLink> DoubleEndedIteratorSpecImpl for ListIter<'_, S, F> {
    open spec fn peek_back(&self, index: int) -> Option<usize> {
        if self.recorded_order() is Some && 0 <= index < self.recorded_order()->0.len() {
            Some(self.recorded_order()->0[self.recorded_order()->0.len() - 1 - index])
        } else { None }
    }
}

} // verus!
