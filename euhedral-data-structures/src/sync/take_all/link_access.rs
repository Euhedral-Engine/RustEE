// verus: proven
//! Reads and changes the intrusive link under its actual cell permission.

use super::{Link, LinkWord};
use euhedral_weak_memory::thread_view::ViewSeen;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::links::{next_pointer, owns_link};
use super::types::LinkLease;
#[cfg(verus_keep_ghost)]
use crate::sync::owned::OwnedPermission;

#[verus_verify]
impl<N> Link<N> {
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
