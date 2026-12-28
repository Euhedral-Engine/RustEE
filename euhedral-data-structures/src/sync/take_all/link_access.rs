// verus: proven
//! Reads, constructs, and changes the intrusive link under its actual cell permission.

use super::{Link, LinkWord};
use crate::sync::owned::Owned;
use core::ptr;
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::links::{LinkBinding, next_pointer, owns_link};
use super::types::LinkLease;
#[cfg(verus_keep_ghost)]
use crate::sync::owned::OwnedPermission;

verus! {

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

    /// Converts exclusive `OwnedPermission` for this link into a `LinkLease` bound to `node`.
    pub proof fn bind_lease(
        &self,
        node: *mut N,
        tracked permission: OwnedPermission<LinkWord<N>>,
    ) -> (tracked lease: LinkLease<N>)
        requires
            permission.id() == self.id(),
            permission.fraction() == 1real,
        ensures
            owns_link(lease),
            lease.0@.node == node,
            lease.0@.cell == self.id(),
            next_pointer(lease) == permission.value().0,
            lease.1.thread_view() == permission.thread_view(),
    {
        (Ghost(LinkBinding { node, cell: self.id() }), permission.freeze())
    }

    /// Recovers exclusive `OwnedPermission` from a returned `LinkLease`.
    pub proof fn unbind_lease(
        tracked lease: LinkLease<N>,
    ) -> (tracked permission: OwnedPermission<LinkWord<N>>)
        requires owns_link(lease),
        ensures
            permission.id() == lease.0@.cell,
            permission.fraction() == 1real,
            permission.value().0 == next_pointer(lease),
            permission.thread_view() == lease.1.thread_view(),
    {
        OwnedPermission::from_frozen(lease.1)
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

    #[inline]
    #[verus_spec((value, lease, view) =>
        requires
            owns_link(_before@),
            _before@.0@.cell == self.id(),
            _seen@@.contains(_before@.1.thread_view()),
        ensures
            value == next_pointer(_before@),
            owns_link(lease@),
            lease@.0 == _before@.0,
            next_pointer(lease@) == value,
            lease@.1.thread_view() == view@@,
            view@@.contains(_seen@@),
        no_unwind
    )]
    pub(super) unsafe fn read_link(
        &self,
        _before: Tracked<LinkLease<N>>,
        _seen: Tracked<ViewSeen>,
    ) -> (*mut N, Tracked<LinkLease<N>>, Tracked<ViewSeen>) {
        proof_decl! {
            let tracked (binding, permission) = _before.get();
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
            let tracked lease = (binding, updated.freeze());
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
            _seen@@.contains(_before@.1.thread_view()),
        ensures
            owns_link(lease@),
            lease@.0 == _before@.0,
            next_pointer(lease@) == next,
            lease@.1.thread_view() == view@@,
            view@@.contains(_seen@@),
    )]
    pub(super) unsafe fn write_link(
        &self,
        next: *mut N,
        _before: Tracked<LinkLease<N>>,
        _seen: Tracked<ViewSeen>,
    ) -> (Tracked<LinkLease<N>>, Tracked<ViewSeen>) {
        proof_decl! {
            let tracked (binding, permission) = _before.get();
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
            let tracked lease = (binding, updated.freeze());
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
