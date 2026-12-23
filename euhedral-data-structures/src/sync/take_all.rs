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

use std::ptr::{self, NonNull};
use vstd::prelude::*;

#[cfg(loom)]
use super::loom::{AtomicPtr, Ordering};
use super::owned::Owned;

#[cfg(not(loom))]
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
#[cfg(not(loom))]
mod head;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/head_state.rs"]
mod head_state;
#[cfg(not(loom))]
mod link_access;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/links.rs"]
mod links;
#[cfg(verus_keep_ghost)]
#[path = "take_all/verus/order.rs"]
mod order;
#[cfg(not(loom))]
mod raw;

#[cfg(not(loom))]
mod types {
    #[cfg(verus_keep_ghost)]
    pub(super) use super::epoch_access::EpochUse;
    #[cfg(verus_keep_ghost)]
    pub(super) use super::epochs::EpochPublication;
    #[cfg(verus_keep_ghost)]
    pub(super) use super::head_state::HeadInvariant;
    #[cfg(verus_keep_ghost)]
    pub(super) use super::links::{LinkBinding, LinkLease, TakenLinks};

    #[cfg(verus_keep_ghost)]
    pub(super) type OrderInstance = super::order::StackOrder::Instance;
    #[cfg(verus_keep_ghost)]
    pub(super) type Versions = super::epochs::HeadVersions::Instance;
    #[cfg(verus_keep_ghost)]
    pub(super) type HeadRead = super::epochs::HeadVersions::reads;
    #[cfg(verus_keep_ghost)]
    pub(super) type EpochInstance = super::epoch_access::EpochAccess::Instance;
    #[cfg(verus_keep_ghost)]
    pub(super) type Offer = super::order::StackOrder::offers;
    #[cfg(verus_keep_ghost)]
    pub(super) type Admission = super::order::StackOrder::admissions;
    #[cfg(verus_keep_ghost)]
    pub(super) type Seal = super::order::StackOrder::seals;
    #[cfg(verus_keep_ghost)]
    pub(super) type Winner = super::order::StackOrder::winners;
    #[cfg(verus_keep_ghost)]
    pub(super) type SealAttempt = super::order::StackOrder::attempts;
    #[cfg(verus_keep_ghost)]
    pub(super) type Reset = super::epoch_access::EpochAccess::reset;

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

mod link_word {
    use vstd::prelude::*;

    verus! {
        #[repr(transparent)]
        #[verifier::accept_recursive_types(N)]
        pub struct LinkWord<N>(pub *mut N);
    }
}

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
    pub struct Link<N>(Owned<LinkWord<N>>);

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

impl<N> Link<N> {
    pub fn new() -> Self {
        Self(Owned::new(LinkWord(ptr::null_mut())))
    }

    /// # Safety
    ///
    /// The node is not yet visible to any other thread.
    #[cfg(any(loom, test))]
    unsafe fn set(&self, next: *mut N) {
        // SAFETY: the caller's contract.
        unsafe { self.0.set(LinkWord(next)) }
    }

    /// # Safety
    ///
    /// The caller has exclusive access to the link before publishing the node or after taking its list.
    #[cfg(any(loom, test))]
    unsafe fn get(&self) -> *mut N {
        // SAFETY: the caller's contract.
        unsafe { self.0.get() }.0
    }
}

impl<N> Default for Link<N> {
    fn default() -> Self {
        Self::new()
    }
}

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

/// A lock-free intrusive stack, sealed and taken whole.
pub struct TakeAllStack<N: Linked> {
    /// Null (open, empty), a node (open), or a sentinel (sealed).
    #[cfg(loom)]
    head: AtomicPtr<N>,
    #[cfg(not(loom))]
    head: head::Head<N>,
}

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

impl<N: Linked> TakeAllStack<N> {
    /// An open, empty stack.
    ///
    /// Node types need at least four-byte alignment. Use `#[repr(align(4))]` if the type
    /// does not already meet that requirement.
    #[doc = include_str!("../../tests/compile_fail/take_all_unaligned.md")]
    pub fn new() -> Self {
        const {
            assert!(
                std::mem::align_of::<N>() >= 4,
                "TakeAllStack nodes need at least four-byte alignment"
            )
        };
        Self {
            #[cfg(loom)]
            head: AtomicPtr::new(ptr::null_mut()),
            #[cfg(not(loom))]
            head: head::Head::new(ptr::null_mut(), Ghost::assume_new()).0,
        }
    }

    /// Opens the stack again, empty.
    ///
    /// # Safety
    ///
    /// The stack is empty. All earlier uses of the stack happen before this call, and this call
    /// happens before any later use. If a seal took a list, its nodes must have been handed back.
    pub unsafe fn reopen(&self) {
        #[cfg(loom)]
        self.head.store(ptr::null_mut(), Ordering::Release);
        #[cfg(not(loom))]
        // SAFETY: the caller orders the empty stack between its previous and next users.
        unsafe {
            let (reset, view) = raw::ready_to_reopen(&self.head);
            checked::reopen(&self.head, reset, view)
        };
    }

    /// Why the stack is sealed, if it is.
    pub fn sealed(&self) -> Option<Sealed> {
        #[cfg(loom)]
        {
            sealed_by(self.head.load(Ordering::Acquire))
        }
        #[cfg(not(loom))]
        {
            checked::sealed(&self.head, verus_exec_expr! { Tracked(None) }).0
        }
    }

    /// Pushes `node`, or returns why the stack is sealed and leaves the node untouched.
    ///
    /// # Safety
    ///
    /// `node` is valid, is in no stack, and has no other outstanding push. It stays valid and in
    /// place until this call refuses it or a seal yields it. These handoffs order exclusive link
    /// access before, during, and after the stack owns the node.
    pub unsafe fn push(&self, node: NonNull<N>) -> Result<(), Sealed> {
        #[cfg(not(loom))]
        {
            // SAFETY: the caller owns this node's link and keeps the node valid.
            unsafe {
                let (lease, seen, fresh) = raw::incoming_link(node);
                checked::push(&self.head, node, lease, seen, fresh).0
            }
        }
        #[cfg(loom)]
        {
            let mut head = self.head.load(Ordering::Acquire);
            if let Some(sealed) = sealed_by(head) {
                return Err(sealed);
            }
            // SAFETY: the node is valid and its link is exclusively available until a successful CAS.
            let link = unsafe { node.as_ref().link() };
            // SAFETY: this push still owns the node's link.
            let previous = unsafe { link.get() };
            loop {
                // SAFETY: no thread can see the link before the CAS publishes the node.
                unsafe { link.set(head) };
                match self.head.compare_exchange_weak(
                    head,
                    node.as_ptr(),
                    Ordering::Release,
                    Ordering::Acquire,
                ) {
                    Ok(_) => return Ok(()),
                    Err(now) => {
                        if let Some(sealed) = sealed_by(now) {
                            // SAFETY: the failed CAS left the node exclusively available to this push.
                            unsafe { link.set(previous) };
                            return Err(sealed);
                        }
                        head = now;
                    }
                }
            }
        }
    }

    /// Seals the stack and takes everything pushed so far, newest first. A stack that is sealed already stays as it
    /// was and yields nothing: the sealing that came first wins.
    pub fn seal(&self, sealed: Sealed) -> Taken<N> {
        #[cfg(not(loom))]
        {
            checked::seal(&self.head, sealed, self.head.begin_seal()).0
        }
        #[cfg(loom)]
        {
            let mut head = self.head.load(Ordering::Acquire);
            loop {
                if sealed_by(head).is_some() {
                    return Taken {
                        next: ptr::null_mut(),
                    };
                }
                match self.head.compare_exchange_weak(
                    head,
                    sentinel(sealed),
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(previous) => return Taken { next: previous },
                    Err(now) => head = now,
                }
            }
        }
    }
}

impl<N: Linked> Default for TakeAllStack<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<N: Linked> std::fmt::Debug for TakeAllStack<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TakeAllStack")
            .field("sealed", &self.sealed())
            .finish_non_exhaustive()
    }
}

/// The nodes a [`seal`](TakeAllStack::seal) took, newest first. Each node is yielded after its link was read, so the
/// receiver of a node may let it go at once.
#[cfg(not(loom))]
pub use checked::Taken;

#[cfg(not(loom))]
const _: () = assert!(core::mem::size_of::<head::Head<u8>>() == core::mem::size_of::<*mut u8>());

#[cfg(not(loom))]
impl<N: Linked> Iterator for Taken<N> {
    type Item = NonNull<N>;

    #[inline]
    fn next(&mut self) -> Option<NonNull<N>> {
        self.next_owned().0
    }
}

#[cfg(loom)]
#[must_use = "the nodes taken are lost if the list is not iterated"]
pub struct Taken<N: Linked> {
    next: *mut N,
}

#[cfg(loom)]
impl<N: Linked> Iterator for Taken<N> {
    type Item = NonNull<N>;

    fn next(&mut self) -> Option<NonNull<N>> {
        let node = NonNull::new(self.next)?;
        // SAFETY: the seal's swap gave this thread the whole list, and `push`'s contract keeps every node valid until
        // it is yielded here. The nodes after this one are not yielded yet, so they are valid too.
        self.next = unsafe { node.as_ref().link().get() };
        Some(node)
    }
}

#[cfg(all(test, not(loom)))]
#[path = "../../tests/unit/sync/take_all.rs"]
mod tests;

#[cfg(all(loom, test))]
#[path = "../../tests/unit/sync/take_all_loom.rs"]
mod loom_tests;
