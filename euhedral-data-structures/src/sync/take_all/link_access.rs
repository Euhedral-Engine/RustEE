// verus: proven
//! Reads, constructs, and changes the intrusive link under its actual cell permission.

use super::{Link, LinkWord};
use crate::sync::owned::Owned;
use core::ptr;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::links::{NodeLease, next_pointer, owns_link};
use super::types::LinkLease;
#[cfg(verus_keep_ghost)]
use crate::sync::owned::OwnedPermission;

verus! {

/// A node of a [`TakeAllStack`](super::TakeAllStack).
///
/// # Safety
///
/// [`link`](Self::link) always returns the same link for this node alone. No other node shares it,
/// and only the stack uses it. The pushing and sealing threads can both call `link`.
pub unsafe trait Linked: Sized {
    /// Stable identity of this node's intrusive field.
    spec fn link_id(&self) -> vstd::resource::Loc;

    /// The node's link to the next node of the stack it is in.
    fn link(&self) -> (field: &Link<Self>)
        ensures field.id() == self.link_id(),
        opens_invariants any;
}

impl<N> Link<N> {
    pub closed spec fn has_initial_link(&self) -> bool {
        &&& self.1@.is_some()
        &&& self.1@.unwrap().0.id() == self.id()
        &&& self.1@.unwrap().0.fraction() == 1real
        &&& self.1@.unwrap().0.value().0 == ptr::null_mut::<N>()
        &&& self.1@.unwrap().0.thread_view() == self.1@.unwrap().1@
    }

    /// Takes the default constructor's link permission once.
    pub proof fn take_initial_link(tracked &mut self)
        -> (tracked created: (OwnedPermission<LinkWord<N>>, ViewSeen))
        requires old(self).has_initial_link(),
        ensures
            !final(self).has_initial_link(),
            final(self).id() == old(self).id(),
            created.0.id() == final(self).id(),
            created.0.fraction() == 1real,
            created.0.value().0 == ptr::null_mut::<N>(),
            created.0.thread_view() == created.1@,
    {
        self.1.borrow_mut().tracked_take()
    }
}

impl<N: Linked> Link<N> {
    /// The selector on the live allocation must designate this very cell.
    pub proof fn bind_lease(
        &self,
        tracked node: NodeLease<N>,
        tracked permission: OwnedPermission<LinkWord<N>>,
        tracked seen: ViewSeen,
    ) -> (tracked (lease, ready): (LinkLease<N>, ViewSeen))
        requires
            self.id() == node.value().link_id(),
            permission.id() == self.id(),
            permission.fraction() == 1real,
            seen@.contains(permission.thread_view()),
            seen@.contains(node.initialized_at()),
        ensures
            owns_link(lease),
            lease.1.1.value() == node,
            lease.0@.node == node.pointer(),
            lease.0@.cell == self.id(),
            next_pointer(lease) == permission.value().0,
            lease.1.0.thread_view() == ready@, ready@.contains(seen@),
    {
        broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
        let tracked (live, initialized) = euhedral_weak_memory::thread_view::ViewAt::new(node);
        let tracked ready = initialized.join(seen);
        ((Ghost(node@), (permission.freeze().weaken(ready@), live)), ready)
    }

    /// Recover the original allocation and exclusive permission together.
    pub proof fn unbind_lease(tracked lease: LinkLease<N>, tracked seen: ViewSeen)
        -> (tracked returned: (NodeLease<N>, OwnedPermission<LinkWord<N>>))
        requires owns_link(lease), seen@.contains(lease.1.0.thread_view()),
        ensures
            returned.0 == lease.1.1.value(),
            returned.1.id() == lease.0@.cell,
            returned.1.fraction() == 1real,
            returned.1.value().0 == next_pointer(lease),
            returned.1.thread_view() == lease.1.0.thread_view(),
    {
        euhedral_weak_memory::thread_view::ThreadView::contains_trans(seen@, lease.1.0.thread_view(), lease.1.1.thread_view());
        (lease.1.1.into_inner(seen), OwnedPermission::from_frozen(lease.1.0))
    }
}

} // verus!

#[verus_verify]
impl<N> Link<N> {
    #[verus_spec(link =>
        with -> created: Tracked<(OwnedPermission<LinkWord<N>>, ViewSeen)>
        ensures
            created@.0.id() == link.id(),
            created@.0.value().0 == ptr::null_mut::<N>(),
            created@.0.fraction() == 1real,
            created@.0.thread_view() == created@.1@,
    )]
    pub fn new() -> Self {
        proof_decl! {
            let tracked created: (OwnedPermission<LinkWord<N>>, ViewSeen);
        }
        let cell = {
            proof_with! { => Tracked(created) }
            Owned::new(LinkWord(ptr::null_mut()))
        };
        proof_with! { |= Tracked(created) }
        Self(cell, verus_exec_expr! { Tracked(None) })
    }
}

#[verus_verify]
impl<N: Linked> Link<N> {
    #[inline]
    #[verus_spec((value, lease, view) =>
        requires
            owns_link(_before@),
            _before@.0@.cell == self.id(),
            _seen@@.contains(_before@.1.0.thread_view()),
        ensures
            value == next_pointer(_before@),
            owns_link(lease@),
            lease@.0 == _before@.0,
            next_pointer(lease@) == value,
            lease@.1.0.thread_view() == view@@,
            view@@.contains(_seen@@),
        no_unwind
    )]
    pub(super) unsafe fn read_link(
        &self,
        _before: Tracked<LinkLease<N>>,
        _seen: Tracked<ViewSeen>,
    ) -> (*mut N, Tracked<LinkLease<N>>, Tracked<ViewSeen>) {
        proof_decl! {
            let tracked (binding, (permission, live)) = _before.get();
            let tracked ready = OwnedPermission::from_frozen(permission);
            let tracked after: (OwnedPermission<LinkWord<N>>, ViewSeen);
        }
        // SAFETY: The lease holds the full permission at the observed view.
        let value = unsafe {
            proof_with! { Tracked(ready), _seen => Tracked(after) }
            self.0.get()
        };
        proof_decl! {
            let tracked (updated, view) = after;
            broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
            assert(view@.contains(_before@.1.0.thread_view()));
            assert(view@.contains(live.thread_view()));
            assert(view@.contains(live.value().initialized_at()));
            let tracked lease = (binding, (updated.freeze(), live));
        }
        (
            value.0,
            verus_exec_expr! { Tracked(lease) },
            verus_exec_expr! { Tracked(view) },
        )
    }

    #[inline]
    #[verus_spec((lease, view) =>
        requires
            owns_link(_before@),
            _before@.0@.cell == self.id(),
            _seen@@.contains(_before@.1.0.thread_view()),
        ensures
            owns_link(lease@),
            lease@.0 == _before@.0,
            next_pointer(lease@) == next,
            lease@.1.0.thread_view() == view@@,
            view@@.contains(_seen@@),
    )]
    pub(super) unsafe fn write_link(
        &self,
        next: *mut N,
        _before: Tracked<LinkLease<N>>,
        _seen: Tracked<ViewSeen>,
    ) -> (Tracked<LinkLease<N>>, Tracked<ViewSeen>) {
        proof_decl! {
            let tracked (binding, (permission, live)) = _before.get();
            let tracked ready = OwnedPermission::from_frozen(permission);
            let tracked after: (OwnedPermission<LinkWord<N>>, ViewSeen);
        }
        // SAFETY: The lease holds the full permission at the observed view.
        unsafe {
            proof_with! { Tracked(ready), _seen => Tracked(after) }
            self.0.set(LinkWord(next))
        };
        proof_decl! {
            let tracked (updated, view) = after;
            broadcast use euhedral_weak_memory::thread_view::group_thread_view_axioms;
            assert(view@.contains(_before@.1.0.thread_view()));
            assert(view@.contains(live.thread_view()));
            assert(view@.contains(live.value().initialized_at()));
            let tracked lease = (binding, (updated.freeze(), live));
        }
        (
            verus_exec_expr! { Tracked(lease) },
            verus_exec_expr! { Tracked(view) },
        )
    }
}

#[verus_verify]
impl<N> Default for Link<N> {
    #[verus_spec(link =>
        ensures link.has_initial_link(),
    )]
    fn default() -> Self {
        proof_decl! { let tracked created: (OwnedPermission<LinkWord<N>>, ViewSeen); }
        #[allow(unused_mut, reason = "stores only the erased link permission")]
        let mut link = {
            proof_with! { => Tracked(created) }
            Self::new()
        };
        proof! { *link.1.borrow_mut() = Some(created); }
        link
    }
}
