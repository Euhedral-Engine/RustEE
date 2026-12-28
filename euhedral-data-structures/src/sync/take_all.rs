// verus: trusted
//! A stack that any thread pushes to and one thread takes whole, then seals (Java's `StageFrame.externals`: a CAS
//! stack closed by `getAndSet(sentinel)`).
//!
//! Thread safe: [`push`](TakeAllStack::push) may be called from any thread, and the sealing thread takes the list.
//! Lock-free; no call waits.
//!
//! - **Intrusive:** the nodes are the caller's own, pooled objects, each holding its link, so a push allocates nothing.
//!   Nodes need at least four-byte alignment and stay in place until the stack gives them back.
//! - **Sealed by a sentinel:** [`seal`](TakeAllStack::seal) swaps the head for a sentinel that names why the stack is
//!   closed, and hands back everything pushed so far. A push after that fails and returns the sentinel, so the pusher
//!   acts at once on what the sealing meant. Every node ends in exactly one place: in the list a seal returned, or
//!   refused by the push that tried it.
//! - **No ABA:** nothing is popped one at a time. The list is taken whole, by the one thread whose swap closed it.

#![allow(
    unsafe_code,
    reason = "the nodes are the caller's, linked by their own cells; a node is read only after the sealing swap handed its list to one thread"
)]

use std::ptr;
#[cfg(test)]
use std::ptr::NonNull;
use vstd::prelude::*;

use super::owned::Owned;

mod checked;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/epoch_access.rs"]
mod epoch_access;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/epochs.rs"]
mod epochs;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/handoff.rs"]
mod handoff;
mod head;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/head_state.rs"]
mod head_state;
mod link_access;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/links.rs"]
mod links;
mod operations;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/order.rs"]
mod order;
#[path = "../../tests/unit/sync/take_all/ownership.rs"]
mod ownership;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/permission.rs"]
mod permission;
mod raw;

mod types {
    #[cfg(verus_keep_ghost)]
    pub(super) use super::epoch_access::EpochUse;
    #[cfg(verus_keep_ghost)]
    pub use super::epochs::EpochPublication;
    #[cfg(verus_keep_ghost)]
    pub(super) use super::head_state::HeadInvariant;
    #[cfg(verus_keep_ghost)]
    pub(super) use super::links::{LinkBinding, LinkLease, TakenLinks};

    #[cfg(verus_keep_ghost)]
    pub(super) type InitialLink<N> = (
        crate::sync::owned::OwnedPermission<super::LinkWord<N>>,
        euhedral_weak_memory::thread_view::ViewSeen,
    );
    #[cfg(not(verus_keep_ghost))]
    pub(super) type InitialLink<N> = core::marker::PhantomData<fn() -> N>;

    #[cfg(verus_keep_ghost)]
    pub(super) type OrderInstance = super::order::StackOrder::Instance;
    #[cfg(verus_keep_ghost)]
    pub(super) type Versions = super::epochs::HeadVersions::Instance;
    #[cfg(verus_keep_ghost)]
    pub type HeadRead = super::epochs::HeadVersions::reads;
    #[cfg(verus_keep_ghost)]
    pub(super) type EpochInstance = super::epoch_access::EpochAccess::Instance;
    #[cfg(verus_keep_ghost)]
    pub(super) type Offer = super::order::StackOrder::offers;
    #[cfg(verus_keep_ghost)]
    pub type Admission = super::order::StackOrder::admissions;
    #[cfg(verus_keep_ghost)]
    pub type Seal = super::order::StackOrder::seals;
    #[cfg(verus_keep_ghost)]
    pub type Winner = super::order::StackOrder::winners;
    #[cfg(verus_keep_ghost)]
    pub type SealAttempt = super::order::StackOrder::attempts;
    #[cfg(verus_keep_ghost)]
    pub type Reset = super::epoch_access::EpochAccess::reset;
    #[cfg(verus_keep_ghost)]
    pub use super::permission::StackAccess;
    #[cfg(not(verus_keep_ghost))]
    pub(super) type StackAccess<'a> = core::marker::PhantomData<&'a ()>;

    #[cfg(not(verus_keep_ghost))]
    pub(super) type OrderInstance = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type Versions = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type HeadRead = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type Offer = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type Admission = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type Seal = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type Winner = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type SealAttempt = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type Reset = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type LinkBinding<N> = core::marker::PhantomData<N>;
    #[cfg(not(verus_keep_ghost))]
    pub(super) type LinkLease<N> = core::marker::PhantomData<N>;
    #[cfg(not(verus_keep_ghost))]
    pub(super) type TakenLinks<N> = core::marker::PhantomData<N>;
    #[cfg(not(verus_keep_ghost))]
    pub(super) type HeadInvariant<N> = core::marker::PhantomData<fn() -> N>;
    #[cfg(not(verus_keep_ghost))]
    pub(super) type EpochUse = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type EpochInstance = ();
    #[cfg(not(verus_keep_ghost))]
    pub(super) type EpochPublication = ();
}

#[cfg(verus_keep_ghost)]
pub use checked::{HandedBack, Refusal};
#[cfg(verus_keep_ghost)]
pub use epochs::{HeadVersion, version};
#[cfg(verus_keep_ghost)]
pub use head::FreshLink;
#[cfg(verus_keep_ghost)]
pub use head_state::{pointer_origins, sealed_address};
#[cfg(verus_keep_ghost)]
pub use link_word::LinkWord;
#[cfg(verus_keep_ghost)]
pub use links::{LinkBinding, LinkLease, next_pointer, owns_link};
#[cfg(verus_keep_ghost)]
pub use order::SealRecord;
#[cfg(verus_keep_ghost)]
pub use permission::Loans;
#[cfg(verus_keep_ghost)]
pub use types::{
    Admission, EpochPublication, HeadRead, Reset, Seal, SealAttempt, StackAccess, Winner,
};

mod link_word {
    use vstd::prelude::*;

    verus! {
        #[repr(transparent)]
        #[verifier::accept_recursive_types(N)]
        pub struct LinkWord<N>(pub *mut N);
    }
}

#[cfg(not(verus_keep_ghost))]
use link_word::LinkWord;

verus! {
    /// Why a stack was sealed.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Sealed {
        /// The producer of what the nodes wait for delivered it.
        Delivered,
        /// The producer can never deliver it.
        Abandoned,
    }

    pub(super) const DELIVERED: usize = 1;
    pub(super) const ABANDONED: usize = 2;

    #[inline]
    #[verifier::external_body]
    fn sentinel<N>(sealed: Sealed) -> (pointer: *mut N)
        ensures pointer.addr() == head_state::sealed_address(sealed),
        opens_invariants none
        no_unwind
    {
        ptr::without_provenance_mut(match sealed {
            Sealed::Delivered => DELIVERED,
            Sealed::Abandoned => ABANDONED,
        })
    }

    #[inline]
    fn sealed_by<N>(head: *mut N) -> (sealed: Option<Sealed>)
        ensures
            sealed.is_some() ==> head.addr() == head_state::sealed_address(sealed.unwrap()),
            sealed.is_none() ==> head.addr() != DELIVERED && head.addr() != ABANDONED,
        opens_invariants none
        no_unwind
    {
        match head.addr() {
            DELIVERED => Some(Sealed::Delivered),
            ABANDONED => Some(Sealed::Abandoned),
            _ => None,
        }
    }

}

verus! {

    /// The link a node of a [`TakeAllStack`] holds to the next node of the stack it is in.
    ///
    /// Written before publishing the node and read by the thread whose seal took the list.
    #[verifier::accept_recursive_types(N)]
    pub struct Link<N>(
        Owned<LinkWord<N>>,
        #[allow(dead_code, reason = "only proofs use the default link permission")]
        Tracked<Option<types::InitialLink<N>>>,
    );

    impl<N> Link<N> {
        pub closed spec fn id(&self) -> vstd::resource::Loc {
            self.0.id()
        }
    }

} // verus!

impl<N> Copy for LinkWord<N> {}

impl<N> Clone for LinkWord<N> {
    fn clone(&self) -> Self {
        *self
    }
}

// SAFETY: Moving a link word only copies the pointer and its provenance. Link cell access and
// pointee access still require the stack's independent permissions.
unsafe impl<N> Send for LinkWord<N> {}
// SAFETY: Sharing the word grants neither permission.
unsafe impl<N> Sync for LinkWord<N> {}

/// A node of a [`TakeAllStack`].
///
/// # Safety
///
/// [`link`](Self::link) always returns the same link for this node alone. No other node shares it,
/// and only the stack uses it. The pushing and sealing threads can both call `link`.
pub unsafe trait Linked: Sized {
    /// The node's link to the next node of the stack it is in.
    fn link(&self) -> &Link<Self>;
}

verus! {

/// A lock-free intrusive stack, sealed and taken whole.
///
/// Node types need at least four-byte alignment. Use `#[repr(align(4))]` if the type
/// does not already meet that requirement.
#[doc = include_str!("../../tests/compile_fail/take_all_unaligned.md")]
#[verifier::reject_recursive_types(N)]
pub struct TakeAllStack<N: Linked> {
    /// Null (open, empty), a node (open), or a sentinel (sealed).
    head: head::Head<N>,
    #[allow(dead_code, reason = "only proofs use the default stack permission")]
    initial_access: Tracked<Option<(euhedral_weak_memory::thread_view::ViewSeen, types::StackAccess<'static>)>>,
}

} // verus!

#[cfg(verus_keep_ghost)]
const _: fn() = || {
    fn require_send_sync<T: Send + Sync>() {}
    #[allow(
        dead_code,
        reason = "the compiler checks sharing for every linked node type"
    )]
    fn check_stack<N: Linked>() {
        require_send_sync::<TakeAllStack<N>>();
    }
    require_send_sync::<head::Head<u64>>();
};

impl<N: Linked> std::fmt::Debug for TakeAllStack<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TakeAllStack")
            .field("sealed", &self.sealed())
            .finish_non_exhaustive()
    }
}

/// The nodes a [`seal`](TakeAllStack::seal) took, newest first. Each node is yielded after its link was read, so the
/// receiver of a node may let it go at once.
pub use checked::Taken;

const _: () = assert!(core::mem::size_of::<head::Head<u8>>() == core::mem::size_of::<*mut u8>());

#[cfg(test)]
#[path = "../../tests/unit/sync/take_all.rs"]
mod tests;
