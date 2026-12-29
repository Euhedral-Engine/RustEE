// verus: proven
//! Intrusive index-based doubly-linked list operating over a [`Slab`](super::Slab) or slice.

use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::frac::FracGhost;

#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

use storage::selected_link;
use trusted::same_allocation;

mod bulk;
mod debug;
mod insertion;
mod iteration;
mod relocation;
mod removal;
mod storage;
mod trusted;

pub use iteration::ListIter;
pub use storage::SlotStore;

#[cfg(verus_keep_ghost)]
use super::verus::intrusive_list::scan;

verus! {

/// Sentinel stored in [`ListLink`] when a node is not linked into any list.
const UNLINKED: usize = usize::MAX;
/// Sentinel marking the absent predecessor of a list head or successor of a list tail.
pub(super) const NONE: usize = usize::MAX - 1;
struct ListStamp {
    #[allow(dead_code, reason = "the identity resource is only used in proofs")]
    authority: Tracked<FracGhost<()>>,
}

impl ListStamp {
    #[verifier::type_invariant]
    spec fn live_resource(&self) -> bool {
        self.authority@.frac() == 1real / 4real
    }
}

pub(super) struct ListIdentity(Arc<ListStamp>);

impl Clone for ListIdentity {
    fn clone(&self) -> (copy: Self)
        ensures copy == *self,
    {
        Self(self.0.clone())
    }
}


impl PartialEq for ListIdentity {
    fn eq(&self, other: &Self) -> (same: bool)
        ensures same == (*self == *other),
    {
        same_allocation(&self.0, &other.0)
    }
}

impl Eq for ListIdentity {}

impl ListIdentity {
    spec fn generation(&self) -> Loc {
        self.0.authority@.id()
    }

    fn allocate(authority: Tracked<FracGhost<()>>) -> (identity: Self)
        requires authority@.frac() == 1real / 4real,
        ensures identity.generation() == authority@.id(),
    {
        Self(Arc::new(ListStamp { authority }))
    }
}

/// Describes the field selected by a list operation in an arbitrary stored item.
#[verifier::reject_recursive_types(T)]
pub ghost struct LinkProjection<T> {
    pub read: spec_fn(T) -> ListLink,
    pub write: spec_fn(T, ListLink) -> T,
}

/// Intrusive doubly-linked list pointers embedded inside a node stored in a [`SlotStore`].
///
/// A struct may contain multiple `ListLink` fields to participate in independent lists over the
/// same storage (selected by the accessor closure passed to [`ListHead`] methods).
///
/// `ListLink` is intentionally neither `Copy` nor `Clone` so linked pointers cannot be duplicated
/// accidentally across slots.
#[derive(PartialEq, Eq)]
pub struct ListLink {
    prev: usize,
    next: usize,
    owner: Option<ListIdentity>,
}

impl Default for ListLink {
    fn default() -> (link: Self)
        ensures link == ListLink::unlinked(),
    {
        Self::new()
    }
}

impl ListLink {
    pub closed spec fn unlinked() -> Self {
        Self { prev: UNLINKED, next: UNLINKED, owner: None }
    }

    pub(super) closed spec fn link_before(&self) -> usize { self.prev }

    pub(super) closed spec fn link_after(&self) -> usize { self.next }

    pub(super) closed spec fn owned_by(&self, owner: ListIdentity) -> bool { self.owner == Some(owner) }

    /// A freshly detached link has neither an owner nor neighbors.
    pub proof fn detached_properties(&self)
        requires *self == Self::unlinked(),
        ensures !self.spec_is_linked(), self.spec_prev() is None, self.spec_next() is None,
    {}

    /// The generation retained by this link while it is linked.
    pub closed spec fn retained_identity(&self) -> Option<Loc> {
        match self.owner {
            Some(owner) => Some(owner.generation()),
            None => None,
        }
    }

    /// Borrows the identity resource retained by a linked node, even after its head drops.
    pub proof fn retained_witness(tracked &self) -> (tracked witness: &FracGhost<()>)
        requires self.retained_identity() is Some,
        ensures self.retained_identity() == Some(witness.id()),
    {
        let tracked owner = self.owner.tracked_borrow();
        let tracked stamp = &*owner.0;
        stamp.authority.borrow()
    }

    pub closed spec fn spec_is_linked(&self) -> bool {
        self.owner.is_some()
    }

    pub closed spec fn spec_prev(&self) -> Option<usize> {
        if self.prev >= NONE { None } else { Some(self.prev) }
    }

    pub closed spec fn spec_next(&self) -> Option<usize> {
        if self.next >= NONE { None } else { Some(self.next) }
    }

    /// Creates an unlinked `ListLink`.
    pub const fn new() -> (link: Self)
        ensures link == Self::unlinked(),
    {
        Self {
            prev: UNLINKED,
            next: UNLINKED,
            owner: None,
        }
    }

    /// Returns `true` if this link is currently part of a list.
    #[inline]
    pub const fn is_linked(&self) -> (linked: bool)
        ensures linked == self.spec_is_linked(),
    {
        self.owner.is_some()
    }

    /// Returns the slot index of the predecessor node, or `None` if unlinked or at the head.
    #[inline]
    pub const fn prev(&self) -> (slot: Option<usize>)
        ensures slot == self.spec_prev(),
    {
        if self.prev >= NONE {
            None
        } else {
            Some(self.prev)
        }
    }

    /// Returns the slot index of the successor node, or `None` if unlinked or at the tail.
    #[inline]
    pub const fn next(&self) -> (slot: Option<usize>)
        ensures slot == self.spec_next(),
    {
        if self.next >= NONE {
            None
        } else {
            Some(self.next)
        }
    }

    #[inline]
    fn belongs_to(&self, id: &ListIdentity) -> (belongs: bool)
        ensures belongs == (self.owner == Some(*id)),
    {
        match &self.owner {
            Some(owner) => owner == id,
            None => false,
        }
    }

    #[inline]
    fn detach(&mut self) -> (owner: Option<ListIdentity>)
        ensures owner == old(self).owner, *final(self) == Self::unlinked(),
    {
        self.prev = UNLINKED;
        self.next = UNLINKED;
        self.owner.take()
    }
}

/// Head of an intrusive doubly-linked list whose nodes live in a [`SlotStore`] (such as a
/// [`Slab`](super::Slab) or slice).
///
/// Multiple independent `ListHead`s may share one backing storage (for example, a ready queue and
/// per-resource waiter lists over a single `Slab<Op>`). Push, pop, unlink, and LRU move operations
/// run in `O(1)` time; [`clear`](Self::clear) runs in `O(len)` time; [`append`](Self::append) runs
/// in `O(1)` time when either list is empty and `O(other.len())` time when both are non-empty to
/// transfer node ownership. Construction allocates the ownership identity. List operations reuse it.
///
/// # Structural invariant checks
///
/// - Equality includes identity. Use [`is_empty`](Self::is_empty) to check for an empty list.
/// - Each `ListHead` has a distinct identity. Each linked node holds its identity until unlinked,
///   relabeled by [`append`](Self::append), or dropped. A retained link keeps that identity live
///   after its head is dropped.
/// - [`push_back`](Self::push_back) and [`push_front`](Self::push_front) return `false` without
///   modifying the list if `slot` is out of bounds, vacant, already linked, or collides with an
///   internal sentinel (`>= usize::MAX - 1`).
/// - [`unlink`](Self::unlink), [`move_to_back`](Self::move_to_back), and
///   [`move_to_front`](Self::move_to_front) return `false` without modifying anything if the list
///   is empty, `slot` is absent or unlinked, `slot` belongs to a different list (including
///   interior nodes), or its boundary/neighbor links disagree with this list.
/// - `ListHead` is intentionally neither `Copy` nor `Clone` so two heads cannot alias the same
///   linked nodes.
///
/// Keep each linked node in its original slot and use the same selected link for this list.
/// Unlink the node before removing or replacing its item, moving it to another slot or store, or
/// replacing its selected link. Separate lists can use distinct link fields in the same items.
///
/// Plain single-owner structure: all mutations require `&mut self`.
pub struct ListHead {
    head: usize,
    tail: usize,
    len: usize,
    id: ListIdentity,
    #[allow(dead_code, reason = "the recorded order is only used in proofs")]
    order: Ghost<Seq<usize>>,
    #[allow(dead_code, reason = "the identity resource is only used in proofs")]
    authority: Tracked<FracGhost<()>>,
}


impl PartialEq for ListHead {
    fn eq(&self, other: &Self) -> (same: bool)
        ensures same == self.spec_eq(other), same ==> self.identity() == other.identity(),
    {
        self.head == other.head && self.tail == other.tail && self.len == other.len && self.id == other.id
    }
}

impl Eq for ListHead {}


impl ListHead {
    pub closed spec fn spec_eq(&self, other: &Self) -> bool {
        self.head == other.head && self.tail == other.tail && self.len == other.len && self.id == other.id
    }

    #[verifier::type_invariant]
    closed spec fn owns_identity(&self) -> bool {
        self.authority@.id() == self.id.generation() && self.authority@.frac() == 3real / 4real
    }

    /// The identity remains reserved while any linked node retains it.
    pub closed spec fn identity(&self) -> Loc {
        self.id.generation()
    }

    /// Borrows this head's share of its identity while allocating another head.
    pub proof fn identity_witness(tracked &self) -> (tracked witness: &FracGhost<()>)
        ensures witness.id() == self.identity(),
    {
        use_type_invariant(self);
        self.authority.borrow()
    }

    fn allocate_head(Tracked(retained): Tracked<Option<&FracGhost<()>>>) -> (list: Self)
        ensures list.spec_front() == None, list.spec_back() == None, list.spec_len() == 0, list.order().len() == 0,
            retained matches Some(resource) ==> list.identity() != resource.id(),
    {
        // The Arc retains part of the identity after the head drops. A head's share is exclusive.
        let tracked mut authority = FracGhost::new(());
        proof {
            if retained is Some {
                let tracked resource = retained.tracked_borrow();
                resource.bounded();
                if authority.id() == resource.id() {
                    authority.bounded_with(*resource);
                    assert(false);
                }
            }
        }
        let tracked shared_authority = authority.split_to(1real / 4real);
        Self {
            head: NONE,
            tail: NONE,
            len: 0,
            id: ListIdentity::allocate(Tracked(shared_authority)),
            order: Ghost(Seq::empty()),
            authority: Tracked(authority),
        }
    }

    /// The linked slot indices in order from front to back.
    pub closed spec fn order(&self) -> Seq<usize> {
        self.order@
    }

    /// Returns the slot index at the front of the list, or `None` if empty.
    #[inline]
    pub const fn front(&self) -> (slot: Option<usize>)
        ensures slot == self.spec_front(),
    {
        if self.head == NONE {
            None
        } else {
            Some(self.head)
        }
    }

    /// Returns the slot index at the back of the list, or `None` if empty.
    #[inline]
    pub const fn back(&self) -> (slot: Option<usize>)
        ensures slot == self.spec_back(),
    {
        if self.tail == NONE {
            None
        } else {
            Some(self.tail)
        }
    }

    /// Returns the number of linked nodes.
    #[inline]
    pub const fn len(&self) -> (len: usize)
        ensures len == self.spec_len(),
    {
        self.len
    }

    /// Returns `true` if the list contains no nodes.
    #[inline]
    pub const fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.spec_len() == 0),
    {
        self.len == 0
    }

    pub closed spec fn spec_front(&self) -> Option<usize> {
        if self.head == NONE { None } else { Some(self.head) }
    }

    pub closed spec fn spec_back(&self) -> Option<usize> {
        if self.tail == NONE { None } else { Some(self.tail) }
    }

    pub closed spec fn spec_len(&self) -> usize {
        self.len
    }
}

} // verus!

#[verus_verify]
impl Default for ListHead {
    #[verus_spec(list =>
        ensures list.spec_front() is None, list.spec_back() is None, list.spec_len() == 0, list.order().len() == 0,
    )]
    fn default() -> Self {
        proof_with! { Tracked(None) }
        Self::new()
    }
}

#[verus_verify]
impl ListHead {
    /// Creates an empty list head with its own identity.
    #[verus_spec(list =>
        with Tracked(retained): Tracked<Option<&FracGhost<()>>>
        ensures list.spec_front() is None, list.spec_back() is None, list.spec_len() == 0, list.order().len() == 0,
            retained matches Some(resource) ==> list.identity() != resource.id(),
    )]
    pub fn new() -> Self {
        verus_exec_expr!(Self::allocate_head(Tracked(retained)))
    }
}

verus! {

impl ListHead {
    /// Whether a free, representable slot can be inserted into an ordered list.
    pub open spec fn accepts_slot<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, slot: usize) -> bool {
        &&& slot < usize::MAX - 1
        &&& self.spec_len() < usize::MAX
        &&& projection.at(slots, slot) matches Some(link) && !link.spec_is_linked()
    }

    pub closed spec fn push_state<T>(
        &self,
        previous: &Self,
        before: Seq<Option<T>>,
        after: Seq<Option<T>>,
        projection: LinkProjection<T>,
        slot: usize,
        back: bool,
        pushed: bool,
    ) -> bool {
        let end = if back { previous.tail } else { previous.head };
        let neighbor = projection.at(before, end);
        let candidate = projection.at(before, slot);
        let expected = slot < NONE && previous.len < usize::MAX
            && candidate is Some && candidate->0.owner is None
            && (end == NONE || (neighbor is Some && neighbor->0.owner == Some(previous.id)
                && (if back { neighbor->0.next } else { neighbor->0.prev }) == NONE));
        &&& pushed == expected
        &&& if pushed {
            let with_neighbor = if end == NONE { before } else {
                let neighbor = neighbor->0;
                projection.set(before, end, if back {
                    ListLink { next: slot, ..neighbor }
                } else {
                    ListLink { prev: slot, ..neighbor }
                })
            };
            let candidate = ListLink {
                prev: if back { end } else { NONE },
                next: if back { NONE } else { end },
                owner: Some(previous.id),
            };
            &&& self.id == previous.id
            &&& self.len == previous.len + 1
            &&& self.head == if !back || end == NONE { slot } else { previous.head }
            &&& self.tail == if back || end == NONE { slot } else { previous.tail }
            &&& self.order() == if back { previous.order().push(slot) } else { seq![slot] + previous.order() }
            &&& after == projection.set(with_neighbor, slot, candidate)
        } else {
            *self == *previous && before == after
        }
    }

    spec fn may_detach<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, slot: usize) -> bool {
        let node = projection.at(slots, slot);
        let current = node->0;
        let previous = projection.at(slots, current.prev);
        let next = projection.at(slots, current.next);
        &&& self.len > 0 && slot < NONE && node is Some && current.owner == Some(self.id)
        &&& (current.prev == NONE) == (self.head == slot)
        &&& (current.next == NONE) == (self.tail == slot)
        &&& self.len as int >= 1int + (if current.prev != NONE { 1int } else { 0int }) + (if current.next != NONE { 1int } else { 0int })
        &&& current.prev != NONE ==> previous is Some && previous->0.owner == Some(self.id) && previous->0.next == slot
        &&& current.next != NONE ==> next is Some && next->0.owner == Some(self.id) && next->0.prev == slot
    }

    spec fn detach_slots<T>(slots: Seq<Option<T>>, projection: LinkProjection<T>, slot: usize) -> Seq<Option<T>> {
        let current = projection.at(slots, slot)->0;
        let prev = current.prev;
        let next = current.next;
        let with_prev = if prev == NONE { slots } else {
            projection.set(slots, prev, ListLink { next, ..projection.at(slots, prev)->0 })
        };
        let with_next = if next == NONE { with_prev } else {
            projection.set(with_prev, next, ListLink { prev, ..projection.at(with_prev, next)->0 })
        };
        projection.set(with_next, slot, ListLink::unlinked())
    }

    pub open spec fn order_without(self, slot: usize) -> Seq<usize> {
        if self.order().contains(slot) { self.order().remove(self.order().index_of(slot)) } else { self.order() }
    }

    spec fn same_topology(self, other: Self) -> bool {
        self.id == other.id && self.len == other.len && self.head == other.head
            && self.tail == other.tail && self.order() == other.order()
    }

    spec fn detached_head<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, slot: usize) -> Self {
        let link = projection.at(slots, slot)->0;
        Self {
            head: if link.prev == NONE { link.next } else { self.head },
            tail: if link.next == NONE { link.prev } else { self.tail },
            len: (self.len - 1) as usize,
            id: self.id,
            order: Ghost(self.order_without(slot)),
            authority: self.authority,
        }
    }

    pub closed spec fn unlink_state<T>(
        &self, previous: &Self, before: Seq<Option<T>>, after: Seq<Option<T>>,
        projection: LinkProjection<T>, slot: usize, unlinked: bool,
    ) -> bool {
        &&& unlinked == previous.may_detach(before, projection, slot)
        &&& if unlinked {
            &&& self.same_topology(previous.detached_head(before, projection, slot))
            &&& after == Self::detach_slots(before, projection, slot)
        } else {
            *self == *previous && before == after
        }
    }

    #[inline]
    fn checked_end<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
        &self, store: &mut S, link: &mut F, back: bool,
        Ghost(projection): Ghost<LinkProjection<S::Item>>,
    ) -> (matches: bool)
        requires old(store).valid_slots(), projection.selects(*old(link)),
        ensures final(store).valid_slots(), projection.selects(*final(link)),
            final(store).slots() == old(store).slots(), matches == self.end_matches(old(store).slots(), projection, back),
    {
        proof { projection.selector_is_field(*old(link)); }
        let endpoint = if back { self.tail } else { self.head };
        if endpoint >= NONE {
            return false;
        }
        let Some(node) = selected_link(store, endpoint, link, Ghost(projection)) else {
            return false;
        };
        proof { projection.restore(old(store).slots(), endpoint); }
        node.belongs_to(&self.id) && (if back { node.next } else { node.prev }) == NONE
    }

    spec fn end_matches<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, back: bool) -> bool {
        let end = if back { self.tail } else { self.head };
        let candidate = projection.at(slots, end);
        end < NONE && candidate is Some && candidate->0.owner == Some(self.id)
            && (if back { candidate->0.next } else { candidate->0.prev }) == NONE
    }

    /// The recorded order changes only by relocating the selected slot.
    pub closed spec fn move_state<T>(
        &self, previous: &Self, before: Seq<Option<T>>, after: Seq<Option<T>>,
        projection: LinkProjection<T>, slot: usize, back: bool, moved: bool,
    ) -> bool {
        let end = if back { previous.tail } else { previous.head };
        let matches = previous.end_matches(before, projection, back);
        &&& moved == (previous.may_detach(before, projection, slot) && (end == slot || matches))
        &&& if !moved || end == slot {
            *self == *previous && before == after
        } else {
            let removed = previous.order_without(slot);
            let detached = previous.detached_head(before, projection, slot);
            &&& self.order() == if back { removed.push(slot) } else { seq![slot] + removed }
            &&& self.len == previous.len
            &&& self.push_state(&detached, Self::detach_slots(before, projection, slot), after, projection, slot, back, true)
        }
    }

    spec fn selected_chain<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>) -> Option<Seq<usize>> {
        scan(projection, slots, self.id, self.head, NONE, self.tail, self.len as nat)
    }

    /// The destination receives the complete source chain in order and the source becomes empty.
    pub closed spec fn append_state<T>(
        &self, source: &Self, previous: &Self, old_source: &Self,
        before: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>, appended: bool,
    ) -> bool {
        let chain = old_source.selected_chain(before, projection);
        let total = previous.len + old_source.len;
        &&& appended == (old_source.len == 0 || if previous.len == 0 {
            old_source.end_matches(before, projection, false) && old_source.end_matches(before, projection, true)
        } else {
            total <= usize::MAX && previous.end_matches(before, projection, true) && chain is Some
        })
        &&& if !appended || old_source.len == 0 {
            *self == *previous && *source == *old_source && after == before
        } else if previous.len == 0 {
            *self == *old_source && *source == *previous && after == before
        } else {
            let relabeled = projection.rewrite(before, chain->0, Self::transformation(previous.id, false));
            let joined_tail = projection.set(relabeled, previous.tail, ListLink {
                next: old_source.head,
                ..projection.at(relabeled, previous.tail)->0
            });
            &&& after == projection.set(joined_tail, old_source.head, ListLink {
                prev: previous.tail,
                ..projection.at(joined_tail, old_source.head)->0
            })
            &&& self.id == previous.id && self.len == total && self.head == previous.head && self.tail == old_source.tail
            &&& self.order() == previous.order() + chain->0
            &&& source.id == old_source.id && source.len == 0 && source.head == NONE && source.tail == NONE
            &&& source.order() == Seq::empty()
        }
    }

    spec fn rewritten_node(node: ListLink, owner: ListIdentity, clear: bool) -> ListLink {
        if clear { ListLink::unlinked() } else { ListLink { owner: Some(owner), ..node } }
    }

    spec fn transformation(owner: ListIdentity, clear: bool) -> spec_fn(ListLink) -> ListLink {
        |node: ListLink| Self::rewritten_node(node, owner, clear)
    }

    /// A successful clear detaches exactly the stored chain and empties its head.
    pub closed spec fn clear_state<T>(
        &self, previous: &Self, before: Seq<Option<T>>, after: Seq<Option<T>>,
        projection: LinkProjection<T>, cleared: bool,
    ) -> bool {
        let chain = previous.selected_chain(before, projection);
        &&& cleared == (chain is Some)
        &&& if cleared {
            &&& self.id == previous.id && self.len == 0 && self.head == NONE && self.tail == NONE
            &&& self.order() == Seq::empty()
            &&& after == projection.rewrite(before, chain->0, Self::transformation(previous.id, true))
        } else {
            *self == *previous && after == before
        }
    }

    spec fn previous_slot(order: Seq<usize>, at: int) -> usize {
        if at == 0 { NONE } else { order[at - 1] }
    }

    spec fn next_slot(order: Seq<usize>, at: int) -> usize {
        if at + 1 == order.len() { NONE } else { order[at + 1] }
    }

    spec fn expected_link(order: Seq<usize>, at: int, id: ListIdentity) -> ListLink {
        ListLink { prev: Self::previous_slot(order, at), next: Self::next_slot(order, at), owner: Some(id) }
    }

    /// An empty head has a complete chain for every store and selector.
    pub proof fn empty_ordered<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>)
        requires self.spec_front() is None, self.spec_back() is None, self.spec_len() == 0, self.order().len() == 0,
        ensures self.ordered(slots, projection),
    {}

    /// An empty head is consistent with storage whose selected links are detached.
    pub proof fn empty_consistent<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>)
        requires self.spec_front() is None, self.spec_back() is None, self.spec_len() == 0, self.order().len() == 0,
            forall|slot: usize| #[trigger] projection.at(slots, slot) matches Some(link) ==> !link.spec_is_linked(),
        ensures self.consistent(slots, projection),
    {
        self.empty_ordered(slots, projection);
        assert forall|slot: usize| #[trigger] self.owns_slot(slots, projection, slot) implies self.order().contains(slot) by {
            assert(projection.at(slots, slot)->0.spec_is_linked());
        }
    }

    /// Checks whether a stored slot is tagged with this head's identity.
    pub closed spec fn owns_slot<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, slot: usize) -> bool {
        let link = projection.at(slots, slot);
        link is Some && link->0.owner == Some(self.id)
    }

    /// A retained link can identify its owning head only while the generations agree.
    pub proof fn owned_slot_identity<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, slot: usize)
        requires self.owns_slot(slots, projection, slot),
        ensures projection.at(slots, slot) matches Some(link) && link.retained_identity() == Some(self.identity()),
    {}

    /// The store has this list's complete chain and no other slot carries its identity.
    pub closed spec fn consistent<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>) -> bool {
        &&& self.ordered(slots, projection)
        &&& forall|slot: usize| #[trigger] self.owns_slot(slots, projection, slot) ==> self.order().contains(slot)
    }

    /// Consistency guarantees a complete chain, with its exact length and endpoints.
    pub proof fn consistent_layout<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>)
        requires self.consistent(slots, projection),
        ensures self.ordered(slots, projection), self.spec_len() == self.order().len(),
            self.spec_front() == if self.order().len() == 0 { None } else { Some(self.order().first()) },
            self.spec_back() == if self.order().len() == 0 { None } else { Some(self.order().last()) },
    {}

    /// Every occupied or vacant slot outside the given indices retains its value.
    #[verifier::opaque]
    pub open spec fn preserves_other_slots<T>(before: Seq<Option<T>>, after: Seq<Option<T>>, changed: Seq<usize>) -> bool {
        &&& before.len() == after.len()
        &&& forall|slot: usize| slot < before.len() && !changed.contains(slot)
            ==> #[trigger] after[slot as int] == before[slot as int]
    }

    /// An outside index retains its slot and projected link.
    pub proof fn preserved_slot<T>(before: Seq<Option<T>>, after: Seq<Option<T>>, changed: Seq<usize>,
        projection: LinkProjection<T>, slot: usize)
        requires Self::preserves_other_slots(before, after, changed), !changed.contains(slot),
        ensures
            slot < before.len() ==> after[slot as int] == before[slot as int],
            projection.at(after, slot) == projection.at(before, slot),
    {
        reveal(ListHead::preserves_other_slots);
    }

    /// A changed projected link is detached or belongs to the writing head.
    #[verifier::opaque]
    pub closed spec fn writes_own_links<T>(&self, before: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>) -> bool {
        forall|slot: usize| #[trigger] projection.at(after, slot) != projection.at(before, slot) ==> {
            let link = projection.at(after, slot);
            link == Some(ListLink::unlinked())
                || link is Some && link->0.retained_identity() == Some(self.identity())
        }
    }

    proof fn writes_own_links_on<T>(&self,
        before: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>, changed: Seq<usize>)
        requires self.ordered(after, projection), Self::preserves_other_slots(before, after, changed),
            forall|slot: usize| changed.contains(slot) && !self.order().contains(slot) ==>
                #[trigger] projection.at(after, slot) == Some(ListLink::unlinked())
                || projection.at(after, slot) == projection.at(before, slot),
        ensures self.writes_own_links(before, after, projection),
    {
        reveal(ListHead::preserves_other_slots);
        reveal(ListHead::writes_own_links);
        assert forall|slot: usize| #[trigger] projection.at(after, slot) != projection.at(before, slot) implies {
            let link = projection.at(after, slot);
            link == Some(ListLink::unlinked())
                || link is Some && link->0.retained_identity() == Some(self.identity())
        } by {
            assert(slot < before.len());
            assert(changed.contains(slot));
            if self.order().contains(slot) {
                let i = choose|i: int| 0 <= i < self.order().len() && self.order()[i] == slot;
                assert(projection.at(after, slot) == Some(Self::expected_link(self.order(), i, self.id)));
            }
        }
    }

    /// A different list using the same field can update disjoint slots without affecting this list.
    pub proof fn consistent_after_disjoint_update<T>(
        &self, before: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>,
        changed: Seq<usize>, writer: &Self,
    )
        requires self.consistent(before, projection), Self::preserves_other_slots(before, after, changed),
            self.identity() != writer.identity(), writer.writes_own_links(before, after, projection),
            forall|slot: usize| #[trigger] changed.contains(slot) ==> !self.order().contains(slot),
        ensures self.consistent(after, projection),
    {
        reveal(ListHead::preserves_other_slots);
        reveal(ListHead::writes_own_links);
        let order = self.order();
        assert forall|i: int| 0 <= i < order.len() implies {
            let slot = #[trigger] order[i];
            slot < NONE && projection.at(after, slot) == Some(Self::expected_link(order, i, self.id))
        } by {
            let slot = order[i];
            assert(order.contains(slot));
            assert(!changed.contains(slot));
            assert(projection.at(before, slot) == Some(Self::expected_link(order, i, self.id)));
            assert(slot < before.len());
            assert(after[slot as int] == before[slot as int]);
        }
        assert(self.ordered(after, projection));
        assert forall|slot: usize| #[trigger] self.owns_slot(after, projection, slot) implies order.contains(slot) by {
            self.owned_slot_identity(after, projection, slot);
            assert(projection.at(after, slot) == projection.at(before, slot));
            assert(self.owns_slot(before, projection, slot));
        }
    }

    proof fn unchanged_slots<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, changed: Seq<usize>)
        ensures Self::preserves_other_slots(slots, slots, changed), self.writes_own_links(slots, slots, projection),
    {
        reveal(ListHead::preserves_other_slots);
        reveal(ListHead::writes_own_links);
    }

    /// An owned slot in a consistent store is exactly a member of this list.
    pub proof fn consistent_member<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, slot: usize)
        requires self.consistent(slots, projection),
        ensures self.owns_slot(slots, projection, slot) == self.order().contains(slot),
    {
        if self.order().contains(slot) {
            let at = choose|at: int| 0 <= at < self.order().len() && self.order()[at] == slot;
            assert(projection.at(slots, self.order()[at]) == Some(Self::expected_link(self.order(), at, self.id)));
        }
    }

    /// The selected stored links describe exactly this list's slot order.
    pub closed spec fn ordered<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>) -> bool {
        &&& self.order().no_duplicates()
        &&& projection.span(slots, self.order(), self.head, self.tail, self.len)
        &&& forall|i: int| 0 <= i < self.order().len() ==> {
            let slot = #[trigger] self.order()[i];
            slot < NONE && projection.at(slots, slot) == Some(Self::expected_link(self.order(), i, self.id))
        }
    }
}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/collections/intrusive_list.rs"]
mod tests;
