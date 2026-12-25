// verus: proven
//! Plain state handed from owner to owner by an ordering the surrounding code establishes.

#![allow(
    unsafe_code,
    reason = "`Owned` hands plain state from owner to owner under an ordering its callers state"
)]

#[cfg(verus_keep_ghost)]
use euhedral_weak_memory::thread_view::{ThreadView, ViewAt, ViewSeen};
#[cfg(verus_keep_ghost)]
use trusted::FracGhost;
use trusted::RawCell;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::resource::Loc;

mod trusted;

#[cfg(verus_keep_ghost)]
pub use trusted::OwnedPermission;

verus! {

/// State that one thread or one stage owns at a time, handed from owner to owner by an ordering the code around it
/// establishes (a count, a queue, a closed stack). It is plain: no atomic, no lock. Every access is `unsafe`, and
/// states what ordered it.
///
/// Thread safe only through that ordering: the cell is `Sync` so that it can sit in state the threads share, and the
/// ordering that hands it over is what makes each access sound.
pub struct Owned<T>(RawCell<T>);
impl<T> Owned<T> {
    pub closed spec fn id(&self) -> Loc {
        self.0.id()
    }

    #[verifier::prophetic]
    pub open spec fn write_transition<R, F: FnOnce(&mut T) -> R>(f: F, before: T, after: T, result: R) -> bool {
        exists|argument: &mut T| *argument == before && *final(argument) == after
            && #[trigger] f.ensures((argument,), result)
    }
}

#[inline]
fn apply_write<T, R, F: FnOnce(&mut T) -> R>(value: &mut T, f: F) -> (result: R)
    requires forall|argument: &mut T| *argument == *old(value) ==> #[trigger] f.requires((argument,)),
    ensures Owned::<T>::write_transition(f, *old(value), *final(value), result),
{
    f(value)
}
} // verus!

#[verus_verify]
impl<T> Owned<T> {
    #[verus_spec(cell =>
        with -> created: Tracked<(OwnedPermission<T>, ViewSeen)>
        ensures
            created@.0.id() == cell.id(),
            created@.0.value() == value,
            created@.0.fraction() == 1real,
            created@.0.thread_view() == created@.1@,
    )]
    pub fn new(value: T) -> Self {
        let (cell, _resource) = RawCell::new(value);
        proof_decl! {
            let tracked (permission, seen) = OwnedPermission::publish(_resource.get(), ViewSeen::new());
        }
        let cell = Self(cell);
        proof_with! { |= Tracked((permission, seen)) }
        cell
    }

    /// Reads the value with `f`.
    ///
    /// # Safety
    ///
    /// The value has no active mutable access while `f` runs, including on this thread. Every write that precedes
    /// it in the value's hand-over order happens before this call.
    #[inline]
    #[verus_spec(result =>
        with Tracked(permission): Tracked<OwnedPermission<T>>, Tracked(seen): Tracked<ViewSeen>
            -> updated: Tracked<(OwnedPermission<T>, ViewSeen)>
        requires
            permission.id() == self.id(),
            permission.fraction() > 0real,
            seen@.contains(permission.thread_view()),
            forall|value: &T| *value == permission.value() ==> #[trigger] f.requires((value,)),
        ensures
            forall|value: &T| *value == permission.value() ==> f.ensures((value,), result),
            updated@.0.id() == permission.id(),
            updated@.0.value() == permission.value(),
            updated@.0.fraction() == permission.fraction(),
            updated@.0.thread_view() == updated@.1@,
            updated@.1@.contains(seen@),
    )]
    pub unsafe fn read<R>(&self, f: impl FnOnce(&T) -> R) -> R {
        proof_decl! {
            let tracked held = permission.acquire(seen);
        }
        let result = {
            // SAFETY: the caller's contract and the read permission.
            let access = verus_exec_expr! { unsafe { self.0.read(Tracked(&held)) } };
            f(verus_exec_expr! { access.borrow(Tracked(&held)) })
        };
        proof_decl! {
            let tracked (updated, after) = OwnedPermission::publish(held, seen);
        }
        proof_with! { |= Tracked((updated, after)) }
        result
    }

    /// Changes the value with `f`.
    ///
    /// # Safety
    ///
    /// While `f` runs, the value may only be accessed through the reference passed to `f`, including on this thread.
    /// Every access that precedes it in the value's hand-over order happens before this call.
    #[inline]
    #[verus_spec(result =>
        with Tracked(permission): Tracked<OwnedPermission<T>>, Tracked(seen): Tracked<ViewSeen>
            -> updated: Tracked<(OwnedPermission<T>, ViewSeen)>
        requires
            permission.id() == self.id(),
            permission.fraction() == 1real,
            seen@.contains(permission.thread_view()),
            forall|value: &mut T| *value == permission.value() ==> #[trigger] f.requires((value,)),
        ensures
            Self::write_transition(f, permission.value(), updated@.0.value(), result),
            updated@.0.id() == self.id(),
            updated@.0.fraction() == 1real,
            updated@.0.thread_view() == updated@.1@,
            updated@.1@.contains(seen@),
    )]
    pub unsafe fn write<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        proof_decl! {
            let tracked mut held = permission.acquire(seen);
        }
        let result = {
            // SAFETY: the caller's contract and the exclusive permission.
            let mut access = verus_exec_expr! { unsafe { self.0.write(Tracked(&held)) } };
            apply_write(verus_exec_expr! { access.borrow(Tracked(&mut held)) }, f)
        };
        proof_decl! {
            let tracked (updated, after) = OwnedPermission::publish(held, seen);
            assert(Self::write_transition(f, permission.value(), updated.value(), result));
        }
        proof_with! { |= Tracked((updated, after)) }
        result
    }
}

#[verus_verify]
impl<T: Copy> Owned<T> {
    /// A copy of the value.
    ///
    /// # Safety
    ///
    /// As [`read`](Self::read).
    #[inline]
    #[verus_spec(value =>
        with Tracked(permission): Tracked<OwnedPermission<T>>, Tracked(seen): Tracked<ViewSeen>
            -> updated: Tracked<(OwnedPermission<T>, ViewSeen)>
        requires
            permission.id() == self.id(),
            permission.fraction() > 0real,
            seen@.contains(permission.thread_view()),
        ensures
            value == permission.value(),
            updated@.0.id() == permission.id(),
            updated@.0.value() == permission.value(),
            updated@.0.fraction() == permission.fraction(),
            updated@.0.thread_view() == updated@.1@,
            updated@.1@.contains(seen@),
        no_unwind
    )]
    pub unsafe fn get(&self) -> T {
        proof_decl! {
            let tracked held = permission.acquire(seen);
        }
        let value = {
            // SAFETY: the caller's contract and the read permission.
            let access = verus_exec_expr! { unsafe { self.0.read(Tracked(&held)) } };
            *verus_exec_expr! { access.borrow(Tracked(&held)) }
        };
        proof_decl! {
            let tracked (updated, after) = OwnedPermission::publish(held, seen);
        }
        proof_with! { |= Tracked((updated, after)) }
        value
    }

    /// Replaces the value.
    ///
    /// # Safety
    ///
    /// As [`write`](Self::write).
    #[inline]
    #[allow(
        clippy::unused_unit,
        reason = "verus_spec attaches the proof result to the tail expression"
    )]
    #[verus_spec(_ =>
        with Tracked(permission): Tracked<OwnedPermission<T>>, Tracked(seen): Tracked<ViewSeen>
            -> updated: Tracked<(OwnedPermission<T>, ViewSeen)>
        requires
            permission.id() == self.id(),
            permission.fraction() == 1real,
            seen@.contains(permission.thread_view()),
        ensures
            updated@.0.id() == self.id(),
            updated@.0.value() == value,
            updated@.0.fraction() == 1real,
            updated@.0.thread_view() == updated@.1@,
            updated@.1@.contains(seen@),
    )]
    pub unsafe fn set(&self, value: T) {
        proof_decl! {
            let tracked mut held = permission.acquire(seen);
        }
        {
            // SAFETY: the caller's contract and the exclusive permission.
            let mut access = verus_exec_expr! { unsafe { self.0.write(Tracked(&held)) } };
            *verus_exec_expr! { access.borrow(Tracked(&mut held)) } = value;
        }
        proof_decl! {
            let tracked (updated, after) = OwnedPermission::publish(held, seen);
        }
        proof_with! { |= Tracked((updated, after)) }
        ()
    }
}
