//! The slot a device retirement fills, and the frame that waits in it.

#![allow(
    unsafe_code,
    reason = "the parked node is the slot's own, taken back by the one party the stack hands it to"
)]

use std::fmt;
use std::ptr::NonNull;
use std::sync::Arc;

use euhedral_core::frames::FrameBox;

use crate::sync::{AtomicU64, Ordering};
use euhedral_data_structures::sync::{Link, Linked, Owned, Sealed, TakeAllStack};

/// Where the frame a retirement's slot holds goes once the retirement arrived.
pub trait RetireTarget: Send + Sync {
    /// Takes the frame. Runs on the thread that fills the slot, which is the driver's callback thread when the lane
    /// is a device's: it must make no driver call, take no lock, and neither drop nor run the frame.
    fn hand_back(&self, frame: FrameBox);
}

/// The frame a slot parks, and who takes it back.
struct Parked {
    link: Link<Parked>,
    held: Owned<Option<(FrameBox, Arc<dyn RetireTarget>)>>,
}

// SAFETY: `held` is written by one party at a time: the parker before its push, the filler after its seal, or the
// parker again when the push was refused.
unsafe impl Sync for Parked {}

// SAFETY: the link belongs to this node alone.
unsafe impl Linked for Parked {
    fn link(&self) -> &Link<Self> {
        &self.link
    }
}

/// Where a lane's retirement callback leaves its status ([`LaneControl::notify_retired`](crate::LaneControl)), and
/// where one frame waits for it: the callback hands that frame to its `RetireTarget`, so nothing polls.
///
/// The graph arms it once at a time and parks at most one frame in it, in either order with the callback. The callback makes no driver call, takes no lock, and arming and handing a frame back allocate nothing (a dead-letter handle, if set, allocates the letter of a refused frame). Thread
/// safe.
pub struct RetireSlot {
    node: Parked,
    stack: TakeAllStack<Parked>,
    /// The status as `u32`; written before the seal, read after it.
    status: AtomicU64,
}

impl RetireSlot {
    /// A slot no callback has filled.
    pub fn new() -> Self {
        Self {
            node: Parked {
                link: Link::new(),
                held: Owned::new(None),
            },
            stack: TakeAllStack::new(),
            status: AtomicU64::new(0),
        }
    }

    /// The callback's one call: stores the status of the work before the retirement (0 for success) and hands the
    /// parked frame, if there is one, to its target.
    pub fn arrive(&self, status: i32) {
        self.status
            .store(u64::from(status as u32), Ordering::Relaxed);
        for node in self.stack.seal(Sealed::Delivered) {
            // SAFETY: the seal gave this thread the node, which the parker wrote before its push published it.
            let parked = unsafe { node.as_ref().held.write(Option::take) };
            let (frame, target) = parked.expect("a node in the stack holds its frame");
            target.hand_back(frame);
        }
    }

    /// Parks `frame` until the callback arrives, then hands it to `target`; if it arrived already, hands it over at
    /// once, here.
    ///
    /// # Safety
    ///
    /// At most once per arming of this slot, by the one party that waits for it, and never concurrently with another
    /// `park` on the same slot: the slot has one node, and a second `park` before the callback arrives would write
    /// it while it is in use and push it twice.
    pub unsafe fn park(&self, frame: FrameBox, target: Arc<dyn RetireTarget>) {
        // SAFETY: no thread reads the node before the push below publishes it.
        unsafe { self.node.held.write(|held| *held = Some((frame, target))) };
        // SAFETY: the node is the slot's and stays in place until the seal hands it back or this push refuses it.
        if unsafe { self.stack.push(NonNull::from(&self.node)) }.is_err() {
            // SAFETY: the push refused the node, so it is ours again.
            let parked = unsafe { self.node.held.write(Option::take) };
            let (frame, target) = parked.expect("the refused node holds its frame");
            target.hand_back(frame);
        }
    }

    /// Whether the callback arrived.
    pub fn arrived(&self) -> bool {
        self.stack.sealed().is_some()
    }

    /// The status the callback stored, once it arrived.
    pub fn status(&self) -> Option<i32> {
        self.stack
            .sealed()
            .map(|_| self.status.load(Ordering::Relaxed) as u32 as i32)
    }

    /// Readies the slot for another retirement.
    ///
    /// # Safety
    ///
    /// The last retirement arrived and was settled (its seal took the nodes), or none was ever armed, and no thread
    /// uses the slot meanwhile.
    pub(crate) unsafe fn rearm(&self) {
        // SAFETY: the caller's contract.
        unsafe { self.stack.reopen() };
    }
}

impl Default for RetireSlot {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for RetireSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RetireSlot")
            .field("status", &self.status())
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
#[path = "../tests/unit/retire_slot.rs"]
mod tests;
