//! A stack that any thread pushes to and one thread takes whole, then seals (Java's `StageFrame.externals`: a CAS
//! stack closed by `getAndSet(sentinel)`).
//!
//! Thread safe: [`push`](TakeAllStack::push) may be called from any thread, and the sealing thread takes the list.
//! Lock-free; no call waits.
//!
//! - **Intrusive:** the nodes are the caller's own, pooled objects, each holding its link, so a push allocates nothing.
//!   A node must stay where it is until the stack gives it back.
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

use super::loom::{AtomicPtr, Ordering};
use super::owned::Owned;

/// Why a stack was sealed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sealed {
    /// The producer of what the nodes wait for delivered it.
    Delivered,
    /// The producer can never deliver it.
    Abandoned,
}

const DELIVERED: usize = 1;
const ABANDONED: usize = 2;

fn sentinel<N>(sealed: Sealed) -> *mut N {
    ptr::without_provenance_mut(match sealed {
        Sealed::Delivered => DELIVERED,
        Sealed::Abandoned => ABANDONED,
    })
}

fn sealed_by<N>(head: *mut N) -> Option<Sealed> {
    match head.addr() {
        DELIVERED => Some(Sealed::Delivered),
        ABANDONED => Some(Sealed::Abandoned),
        _ => None,
    }
}

/// The link a node of a [`TakeAllStack`] holds to the next node of the stack it is in.
///
/// Written by the push, before the exchange that publishes the node; read by the thread whose seal took the list.
pub struct Link<N>(Owned<*mut N>);

// SAFETY: the pointer is only read and written under the stack's ordering, and only dereferenced by the stack, whose
// `push` contract makes the node valid.
unsafe impl<N> Send for Link<N> {}
// SAFETY: as above.
unsafe impl<N> Sync for Link<N> {}

impl<N> Link<N> {
    pub fn new() -> Self {
        Self(Owned::new(ptr::null_mut()))
    }

    /// # Safety
    ///
    /// The node is not yet visible to any other thread.
    unsafe fn set(&self, next: *mut N) {
        // SAFETY: the caller's contract.
        unsafe { self.0.set(next) }
    }

    /// # Safety
    ///
    /// The calling thread took the list this node is in, and no thread writes the link.
    unsafe fn get(&self) -> *mut N {
        // SAFETY: the caller's contract.
        unsafe { self.0.get() }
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
/// [`link`](Self::link) returns a link that belongs to this node alone and that nothing but the stack uses. It is
/// called on the pushing thread and on the sealing thread, so it must be safe to call from either.
pub unsafe trait Linked: Sized {
    /// The node's link to the next node of the stack it is in.
    fn link(&self) -> &Link<Self>;
}

/// A lock-free intrusive stack, sealed and taken whole. See the [module documentation](self).
pub struct TakeAllStack<N: Linked> {
    /// Null (open, empty), a node (open), or a sentinel (sealed).
    head: AtomicPtr<N>,
}

impl<N: Linked> TakeAllStack<N> {
    /// An open, empty stack.
    pub fn new() -> Self {
        Self {
            head: AtomicPtr::new(ptr::null_mut()),
        }
    }

    /// Opens the stack again, empty.
    ///
    /// # Safety
    ///
    /// No thread uses the stack meanwhile, no node is in it, and the seal that closed it has taken its nodes (a
    /// node pushed before the reopen would be lost).
    pub unsafe fn reopen(&self) {
        self.head.store(ptr::null_mut(), Ordering::Release);
    }

    /// Why the stack is sealed, if it is.
    pub fn sealed(&self) -> Option<Sealed> {
        sealed_by(self.head.load(Ordering::Acquire))
    }

    /// Pushes `node`, or returns why the stack is sealed (the node is then not in it).
    ///
    /// # Safety
    ///
    /// `node` is valid, and stays valid and in place until the stack hands it back (in a seal's list, or by this
    /// call's `Err`). It is in no stack.
    pub unsafe fn push(&self, node: NonNull<N>) -> Result<(), Sealed> {
        let mut head = self.head.load(Ordering::Acquire);
        loop {
            if let Some(sealed) = sealed_by(head) {
                return Err(sealed);
            }
            // SAFETY: `node` is valid (the caller's contract), and no other thread can see it before the exchange
            // below publishes it.
            unsafe { node.as_ref().link().set(head) };
            match self.head.compare_exchange_weak(
                head,
                node.as_ptr(),
                Ordering::Release,
                Ordering::Acquire,
            ) {
                Ok(_) => return Ok(()),
                Err(now) => head = now,
            }
        }
    }

    /// Seals the stack and takes everything pushed so far, newest first. A stack that is sealed already stays as it
    /// was and yields nothing: the sealing that came first wins.
    pub fn seal(&self, sealed: Sealed) -> Taken<N> {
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
                Ok(_) => return Taken { next: head },
                Err(now) => head = now,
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
#[must_use = "the nodes taken are lost if the list is not iterated"]
pub struct Taken<N: Linked> {
    next: *mut N,
}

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
