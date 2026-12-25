// verus: proven
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::LinkProjection;
use super::trusted::StoredProjection;
use super::{ListHead, ListLink, NONE, SlotStore};

#[verus_verify]
impl ListHead {
    /// Iterates over slot indices from front to back, with double-ended iteration from the back.
    ///
    /// Use the store and link selection associated with this list to traverse its contents.
    /// Iteration reads links lazily. If an index has no link to follow, the iterator yields that
    /// index and then stops in that direction. The size hint gives an upper bound.
    #[verus_spec(iter =>
        with Ghost(projection): Ghost<LinkProjection<S::Item>>
        requires projection.reads(link),
        ensures
            iter.available() == self.spec_len(),
            iter.recorded_order() == if self.ordered(store.slots(), projection) { Some(self.order()) } else { None },
    )]
    pub fn iter<'a, S, F>(&self, store: &'a S, link: F) -> ListIter<'a, S, F>
    where
        S: SlotStore + ?Sized,
        F: Fn(&S::Item) -> &ListLink,
    {
        ListIter {
            store,
            link,
            cursor: ListCursor {
                front: self.head,
                back: self.tail,
                remaining: self.len,
                order: verus_exec_expr! {
                    Ghost(if self.ordered(store.slots(), projection) { Some(self.order()) } else { None })
                },
            },
            projection: verus_exec_expr! { Ghost(projection) },
        }
    }
}

verus! {

/// Double-ended iterator over slot indices in a [`ListHead`].
pub struct ListIter<'a, S: SlotStore + ?Sized, F: Fn(&S::Item) -> &ListLink> {
    store: &'a S,
    link: F,
    cursor: ListCursor,
    #[allow(dead_code, reason = "the selected projection is only used in proofs")]
    projection: Ghost<StoredProjection<S::Item>>,
}

struct ListCursor {
    front: usize,
    back: usize,
    remaining: usize,
    #[allow(dead_code, reason = "the recorded order is only used in proofs")]
    order: Ghost<Option<Seq<usize>>>,
}

impl<'a, S: SlotStore + ?Sized, F: Fn(&S::Item) -> &ListLink> ListIter<'a, S, F> {
    pub closed spec fn available(&self) -> usize { self.cursor.remaining }

    pub closed spec fn recorded_order(&self) -> Option<Seq<usize>> { self.cursor.order@ }

    #[verifier::type_invariant]
    #[verifier::prophetic]
    closed spec fn reliable(&self) -> bool {
        &&& self.projection@.reads(self.link)
        &&& self.recorded_order() is Some ==>
            self.projection@.span(self.store.slots(), self.recorded_order()->0, self.cursor.front, self.cursor.back, self.cursor.remaining)
    }

    pub closed spec fn first_slot(&self) -> Option<usize> {
        if self.cursor.remaining > 0 && self.cursor.front < NONE { Some(self.cursor.front) } else { None }
    }

    pub closed spec fn last_slot(&self) -> Option<usize> {
        if self.cursor.remaining > 0 && self.cursor.back < NONE { Some(self.cursor.back) } else { None }
    }
}



impl<S, F> Iterator for ListIter<'_, S, F>
where
    S: SlotStore + ?Sized,
    F: Fn(&S::Item) -> &ListLink,
{
    type Item = usize;

    fn next(&mut self) -> (value: Option<usize>)
        ensures value == old(self).first_slot(),
            final(self).available() + (if value is Some { 1int } else { 0int }) == old(self).available(),
    {
        proof { use_type_invariant(&*self); }
        if self.cursor.remaining == 0 || self.cursor.front >= NONE {
            return None;
        }
        let ghost order = self.recorded_order();
        let current = self.cursor.front;
        let remaining = self.cursor.remaining - 1;
        let (front, back) = if remaining == 0 {
            (NONE, NONE)
        } else {
            let next = match self.store.get_slot(current) {
                Some(item) => (self.link)(item).next,
                None => NONE,
            };
            (next, self.cursor.back)
        };
        let ghost shortened = if order is Some { Some(order->0.drop_first()) } else { None };
        proof {
            if order is Some {
                self.projection@.shorten(self.store.slots(), order->0, true);
                assert(Seq::new(order->0.len(), |_i: int| true).drop_first()
                    =~= Seq::new(shortened->0.len(), |_i: int| true));
            }
        }
        self.cursor = ListCursor {
            front, back, remaining,
            order: Ghost(shortened),
        };
        Some(current)
    }

    fn size_hint(&self) -> (hint: (usize, Option<usize>))
        ensures hint == (0, Some(self.available())),
    {
        proof { use_type_invariant(self); }
        (0, Some(self.cursor.remaining))
    }
}

impl<S, F> DoubleEndedIterator for ListIter<'_, S, F>
where
    S: SlotStore + ?Sized,
    F: Fn(&S::Item) -> &ListLink,
{
    fn next_back(&mut self) -> (value: Option<usize>)
        ensures value == old(self).last_slot(),
            final(self).available() + (if value is Some { 1int } else { 0int }) == old(self).available(),
    {
        proof { use_type_invariant(&*self); }
        if self.cursor.remaining == 0 || self.cursor.back >= NONE {
            return None;
        }
        let ghost order = self.recorded_order();
        let current = self.cursor.back;
        let remaining = self.cursor.remaining - 1;
        let (back, front) = if remaining == 0 {
            (NONE, NONE)
        } else {
            let next = match self.store.get_slot(current) {
                Some(item) => (self.link)(item).prev,
                None => NONE,
            };
            (next, self.cursor.front)
        };
        let ghost shortened = if order is Some { Some(order->0.drop_last()) } else { None };
        proof {
            if order is Some {
                self.projection@.shorten(self.store.slots(), order->0, false);
                assert(Seq::new(order->0.len(), |_i: int| true).drop_last()
                    =~= Seq::new(shortened->0.len(), |_i: int| true));
            }
        }
        self.cursor = ListCursor {
            front, back, remaining,
            order: Ghost(shortened),
        };
        Some(current)
    }
}

} // verus!
