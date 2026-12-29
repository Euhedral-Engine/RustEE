// verus: proven
//! Intrusive index-based doubly-linked list operating over a [`Slab`] or slice.

use std::mem::swap;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::frac::FracGhost;

#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

use super::Slab;
use super::vec_support::vec_as_mut_slice;
use trusted::{StoredProjection, same_allocation};

mod debug;
mod trusted;

#[cfg(verus_keep_ghost)]
use super::verus::intrusive_list::{no_repeated_slots, scan, scan_properties};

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

/// Indexed storage whose elements can be reached by dense `usize` slot index.
///
/// Implemented for [`Slab<T>`](super::Slab), `[T]`, and `Vec<T>`.
///
/// During a list operation, each slot must consistently identify the same item and distinct
/// occupied slots must identify distinct items. A mutable borrow writes back to that slot, leaving
/// other slots and the set of occupied indices unchanged.
///
/// A list's link accessor must return normally, consistently select the same link in each item,
/// and leave the item unchanged apart from writes through the returned borrow.
pub trait SlotStore {
    /// Element type stored in each slot.
    type Item;

    /// Slots in index order, including vacancies.
    spec fn slots(&self) -> Seq<Option<Self::Item>>;

    /// Storage whose slots support repeatable exclusive borrowing.
    spec fn valid_slots(&self) -> bool;

    /// Returns a reference to the element at `index`, or `None` if vacant or out of bounds.
    fn get_slot(&self, index: usize) -> (value: Option<&Self::Item>)
        ensures
            match value {
                Some(item) => index < self.slots().len() && self.slots()[index as int] == Some(*item),
                None => index >= self.slots().len() || self.slots()[index as int] is None,
            },
    ;

    /// Returns a mutable reference to the element at `index`, or `None` if vacant or out of bounds.
    fn get_slot_mut(&mut self, index: usize) -> (value: Option<&mut Self::Item>)
        requires old(self).valid_slots(),
        ensures
            final(self).valid_slots(),
            match value {
                Some(item) => index < old(self).slots().len()
                    && old(self).slots()[index as int] == Some(*item)
                    && final(self).slots() == old(self).slots().update(index as int, Some(*final(item))),
                None => (index >= old(self).slots().len() || old(self).slots()[index as int] is None)
                    && final(self).slots() == old(self).slots(),
            },
    ;
}

impl<T> SlotStore for Slab<T> {
    type Item = T;

    open spec fn slots(&self) -> Seq<Option<T>> {
        self.slots_model()
    }

    open spec fn valid_slots(&self) -> bool {
        self.well_formed()
    }

    #[inline]
    fn get_slot(&self, index: usize) -> Option<&T> {
        self.get(index)
    }

    #[inline]
    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        self.get_mut(index)
    }
}

impl<T> SlotStore for [T] {
    type Item = T;

    open spec fn slots(&self) -> Seq<Option<T>> {
        self@.map_values(|item: T| Some(item))
    }

    open spec fn valid_slots(&self) -> bool { true }

    #[inline]
    fn get_slot(&self, index: usize) -> Option<&T> {
        self.get(index)
    }

    #[inline]
    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        let ghost before = self@;
        match self.get_mut(index) {
            Some(item) => {
                proof {
                    let updated = before.update(index as int, *final(item));
                    assert(updated.map_values(|value: T| Some(value)) =~=
                        before.map_values(|value: T| Some(value)).update(index as int, Some(*final(item))));
                }
                Some(item)
            },
            None => None,
        }
    }
}

impl<T> SlotStore for Vec<T> {
    type Item = T;

    open spec fn slots(&self) -> Seq<Option<T>> {
        self@.map_values(|item: T| Some(item))
    }

    open spec fn valid_slots(&self) -> bool { true }

    #[inline]
    fn get_slot(&self, index: usize) -> Option<&T> {
        self.as_slice().get_slot(index)
    }

    #[inline]
    fn get_slot_mut(&mut self, index: usize) -> Option<&mut T> {
        vec_as_mut_slice(self).get_slot_mut(index)
    }
}

#[inline]
fn selected_link<'a, S, F>(
    store: &'a mut S,
    index: usize,
    select: &mut F,
    Ghost(projection): Ghost<LinkProjection<S::Item>>,
) -> (result: Option<&'a mut ListLink>)
where
    S: SlotStore + ?Sized,
    F: FnMut(&mut S::Item) -> &mut ListLink,
    requires old(store).valid_slots(), projection.selects(*old(select)),
    ensures
        final(store).valid_slots(),
        projection.selects(*final(select)),
        match result {
            Some(link) => projection.at(old(store).slots(), index) == Some(*link)
                && index < old(store).slots().len()
                && old(store).slots()[index as int] is Some
                && final(store).slots() == projection.set(old(store).slots(), index, *final(link)),
            None => projection.at(old(store).slots(), index) is None
                && final(store).slots() == old(store).slots(),
        },
{
    proof { reveal(LinkProjection::selects); }
    let item = store.get_slot_mut(index)?;
    Some(select(item))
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
/// [`Slab`] or slice).
///
/// Multiple independent `ListHead`s may share one backing storage (for example, a ready queue and
/// per-resource waiter lists over a single `Slab<Op>`). Push, pop, unlink, and LRU move operations
/// run in `O(1)` time; [`clear`](Self::clear) runs in `O(len)` time; [`append`](Self::append) runs
/// in `O(1)` time when either list is empty and `O(other.len())` time when both are non-empty to
/// transfer node ownership. Construction allocates the ownership identity. List operations reuse it.
///
/// # Structural invariant checks
///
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
        ensures same == self.spec_eq(other),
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

}

} // verus!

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
    fn link_back<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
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
    fn link_front<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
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

    #[inline]
    fn checked_neighbors<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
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

}

} // verus!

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
    fn detach<S: SlotStore + ?Sized, F: FnMut(&mut S::Item) -> &mut ListLink>(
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
}

} // verus!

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
}

} // verus!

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

impl ListHead {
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

    proof fn combine_own_writes<T>(&self,
        before: Seq<Option<T>>, intermediate: Seq<Option<T>>, after: Seq<Option<T>>, projection: LinkProjection<T>, writer: &Self)
        requires self.identity() == writer.identity(),
            writer.writes_own_links(before, intermediate, projection),
            self.writes_own_links(intermediate, after, projection),
        ensures self.writes_own_links(before, after, projection),
    { reveal(ListHead::writes_own_links); }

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

    proof fn detachable_member<T>(&self, slots: Seq<Option<T>>, projection: LinkProjection<T>, slot: usize)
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

    #[verifier::spinoff_prover]
    #[verifier::rlimit(24)]
    proof fn push_preserves<T>(&self, previous: &Self, before: Seq<Option<T>>, after: Seq<Option<T>>,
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

#[cfg(test)]
#[path = "../../tests/unit/collections/intrusive_list.rs"]
mod tests;
