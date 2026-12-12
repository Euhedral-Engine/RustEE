//! A source its owner pushes frames into by hand.
//!
//! The source keeps its state in one word, `downstream`: null while it is open with no receiver, a [`Link`] while a
//! receiver is attached, and [`COMPLETE`] once it has completed. Java keeps two words, `complete` and `downstream`,
//! and sets them in two steps; with one word `complete` and `add_downstream` are each a single atomic step, so
//! however they race, a receiver is either refused, or attached and told `on_complete` once if the source ends
//! complete.
//!
//! A receiver that is detached may still be in the hands of a pusher that read it just before, and Java's collector
//! keeps it alive; here every receiver the source installs stays in a [`Link`] until the source drops. A link is
//! installed once, removed once (by `complete`), and then pushed onto the `retired` stack, which only grows and is read
//! again only when the source drops. A source attached `k` times holds `k` retired receivers, and what they own,
//! until it drops.

// The links the source installed are freed only when it drops, so a pusher may read one through a shared reference.
#![allow(
    unsafe_code,
    reason = "links are kept until the source drops, so the pointer a pusher read stays valid"
)]

use crate::frames::{Failure, FrameBox, FrameError};
use crate::generics::{AlreadyAttached, FastReceiver, LatticeReceiver, LatticeSource};
use euhedral_data_structures::sync::{Callback, CompletionHook};
use std::panic::{self, AssertUnwindSafe};
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicPtr, Ordering};
use std::thread;

type BeforeEach = Box<dyn Fn(&FrameBox) + Send + Sync>;
type AfterEach = Box<dyn Fn() + Send + Sync>;

/// The `downstream` word of a completed source. Never the address of a link: no allocation sits at address 8.
const COMPLETE: *mut Link = ptr::without_provenance_mut(8);

/// A receiver the source installed. Its allocation lives until the source drops.
struct Link {
    receiver: FastReceiver,
    /// The link retired before this one. Stored once, before this link is published on `retired`.
    next: AtomicPtr<Link>,
}

// A pusher on any thread reads `receiver` through a shared reference to the link.
const _: () = {
    const fn shared<T: Send + Sync>() {}
    shared::<Link>();
};

/// The link a `downstream` word holds, if it holds one.
///
/// # Safety
/// `word` was read from a source's `downstream`, which the caller still borrows.
unsafe fn link_in<'a>(word: *mut Link) -> Option<&'a Link> {
    if word.is_null() || word == COMPLETE {
        return None;
    }
    // SAFETY: every other value of the word is a link that was published by a compare-and-set, and a published link
    // is freed only when the source drops.
    Some(unsafe { &*word })
}

/// Runs the after-hook when dropped, so it follows the before-hook whether or not the push returns.
struct AfterGuard<'a>(Option<&'a AfterEach>);

#[cold]
#[inline(never)]
fn fail_no_downstream(frame: FrameBox) {
    frame.do_finally_with_error(FrameError::failed("the source has no downstream"));
}

#[cold]
#[inline(never)]
fn fail_batch_no_downstream(frames: &mut Vec<FrameBox>) {
    for frame in frames.drain(..) {
        fail_no_downstream(frame);
    }
}

impl Drop for AfterGuard<'_> {
    fn drop(&mut self) {
        let Some(after_each) = self.0 else {
            return;
        };
        if thread::panicking() {
            // A second panic during unwinding would abort; the first one is the one that goes on.
            let _ = panic::catch_unwind(AssertUnwindSafe(after_each));
        } else {
            after_each();
        }
    }
}

/// A source its owner pushes frames into by hand, one stage handing frames to the next. It has at
/// most one downstream and pushes without waiting for demand; one thread is expected to do the
/// pushing.
///
/// Optional hooks run around each push, for example to time it. They are set when the source is
/// built and called without a lock, so they are `Fn` and `Sync`. The after-hook follows every
/// before-hook that returned, also when the push panics.
///
/// Every state change of the source is an atomic operation: attaching, completing and pushing take no lock,
/// and a call that detaches a receiver does not free it.
#[derive(Default)]
pub struct LatticeHotSource {
    before_each: Option<BeforeEach>,
    after_each: Option<AfterEach>,
    /// Null, a published link, or [`COMPLETE`].
    downstream: AtomicPtr<Link>,
    /// Links that were installed and then removed, newest first.
    retired: AtomicPtr<Link>,
    /// Fires at each completion; `add_downstream` re-arms it when it reopens a complete source.
    hook: CompletionHook,
}

impl LatticeHotSource {
    pub fn new() -> Self {
        Self::default()
    }

    /// Runs `hook` with each frame just before it is pushed.
    pub fn before_each(mut self, hook: impl Fn(&FrameBox) + Send + Sync + 'static) -> Self {
        self.before_each = Some(Box::new(hook));
        self
    }

    /// Runs `hook` just after each push returns.
    pub fn after_each(mut self, hook: impl Fn() + Send + Sync + 'static) -> Self {
        self.after_each = Some(Box::new(hook));
        self
    }

    /// Pushes `frame` to the downstream. Without a downstream, or once the source is complete, the
    /// frame is finished with an error instead. A before-hook that panics finishes the frame with an
    /// error too, and the panic goes on.
    ///
    /// A frame accepted while another thread completes the source may still reach the downstream
    /// being detached.
    #[inline]
    pub fn accept(&self, frame: FrameBox) {
        // SAFETY: `&self` borrows the source.
        let link = unsafe { link_in(self.downstream.load(Ordering::Acquire)) };
        if self.before_each.is_none() && self.after_each.is_none() {
            match link {
                Some(link) => link.receiver.push(frame),
                None => fail_no_downstream(frame),
            }
            return;
        }
        self.accept_with_hooks(frame, link);
    }

    /// Pushes every frame in `frames` to the downstream in order, draining `frames` while
    /// preserving its capacity. Without a downstream, or once the source is complete, each frame
    /// is finished with an error instead.
    #[inline]
    pub fn accept_batch(&self, frames: &mut Vec<FrameBox>) {
        if frames.is_empty() {
            return;
        }
        // SAFETY: `&self` borrows the source.
        let link = unsafe { link_in(self.downstream.load(Ordering::Acquire)) };
        if self.before_each.is_none() && self.after_each.is_none() {
            match link {
                Some(link) => link.receiver.push_batch(frames),
                None => fail_batch_no_downstream(frames),
            }
            return;
        }
        self.accept_batch_with_hooks(frames);
    }

    #[cold]
    #[inline(never)]
    fn accept_with_hooks(&self, frame: FrameBox, link: Option<&Link>) {
        if link.is_none() {
            fail_no_downstream(frame);
            return;
        }
        if let Some(before_each) = &self.before_each
            && let Err(panic) = panic::catch_unwind(AssertUnwindSafe(|| before_each(&frame)))
        {
            frame.do_finally_with_error(FrameError::failed("the source's before-hook panicked"));
            panic::resume_unwind(panic);
        }
        let _after = AfterGuard(self.after_each.as_ref());
        // Read again after the hook, as Java does: the source may have completed meanwhile.
        // SAFETY: `&self` borrows the source.
        match unsafe { link_in(self.downstream.load(Ordering::Acquire)) } {
            Some(link) => link.receiver.push(frame),
            None => fail_no_downstream(frame),
        }
    }

    #[cold]
    #[inline(never)]
    fn accept_batch_with_hooks(&self, frames: &mut Vec<FrameBox>) {
        for frame in frames.drain(..) {
            // SAFETY: `&self` borrows the source.
            let link = unsafe { link_in(self.downstream.load(Ordering::Acquire)) };
            self.accept_with_hooks(frame, link);
        }
    }

    /// Keeps `link`, which this call has just removed from `downstream`, until the source drops.
    fn retire(&self, link: *mut Link) {
        // SAFETY: the caller removed the link from `downstream`, so it is no one's but the stack's from here on, and
        // it is kept until the source drops.
        let link_ref = unsafe { &*link };
        let mut head = self.retired.load(Ordering::Relaxed);
        loop {
            link_ref.next.store(head, Ordering::Relaxed);
            match self.retired.compare_exchange_weak(
                head,
                link,
                Ordering::Release,
                Ordering::Relaxed,
            ) {
                Ok(_) => return,
                Err(observed) => head = observed,
            }
        }
    }
}

impl Drop for LatticeHotSource {
    fn drop(&mut self) {
        let installed = *self.downstream.get_mut();
        let installed = if installed == COMPLETE {
            ptr::null_mut()
        } else {
            installed
        };
        for head in [
            installed,
            std::mem::replace(self.retired.get_mut(), ptr::null_mut()),
        ] {
            let mut next = head;
            while !next.is_null() {
                // SAFETY: `&mut self` means no pusher or lifecycle call is running. Each link is either installed
                // or on the stack, never both, and was made by `Box::into_raw`.
                let link = unsafe { Box::from_raw(next) };
                next = link.next.load(Ordering::Relaxed);
            }
        }
    }
}

impl LatticeSource for LatticeHotSource {
    /// Attaches `downstream` if the source has none, or reopens a complete source with it. Otherwise
    /// `downstream` is told of the error and the current one is kept: also while a completion has swapped the
    /// source complete and not yet fired its callback.
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        let link = Box::into_raw(Box::new(Link {
            receiver: FastReceiver::from_receiver(downstream.clone()),
            next: AtomicPtr::new(ptr::null_mut()),
        }));
        let mut observed = self.downstream.load(Ordering::Acquire);
        loop {
            // SAFETY: `self` borrows the source.
            if unsafe { link_in(observed) }.is_some() {
                // SAFETY: the link was made above and no compare-and-set installed it.
                drop(unsafe { Box::from_raw(link) });
                downstream.on_error(Failure::from(AlreadyAttached));
                return;
            }
            if observed == COMPLETE {
                if !self.hook.is_fired() {
                    // The completion is still firing: the reopen would be lost to it.
                    // SAFETY: the link was made above and no compare-and-set installed it.
                    drop(unsafe { Box::from_raw(link) });
                    downstream.on_error(Failure::from(AlreadyAttached));
                    return;
                }
                // The source is live again: a registration now waits for the next completion.
                self.hook.rearm();
            }
            match self.downstream.compare_exchange(
                observed,
                link,
                Ordering::SeqCst,
                Ordering::SeqCst,
            ) {
                Ok(_) => break,
                Err(current) => observed = current,
            }
        }
        downstream.add_upstream(self);
    }

    /// Frames are only pushed, so there is never anything to pull.
    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    /// The source pushes regardless of demand.
    fn request(&self, _demand: u64) {}

    /// Detaches the downstream and tells it the source is complete.
    fn complete(&self) {
        let word = self.downstream.swap(COMPLETE, Ordering::SeqCst);
        if word != COMPLETE {
            // Nothing is held to release, so the fire comes before the receiver is told; a reopen from there
            // finds it fired.
            self.hook.fire();
        }
        // SAFETY: `&self` borrows the source.
        if let Some(removed) = unsafe { link_in(word) } {
            // The swap made this call the link's remover.
            let receiver = removed.receiver.clone();
            self.retire(word);
            receiver.on_complete();
        }
    }

    fn is_complete(&self) -> bool {
        self.downstream.load(Ordering::Acquire) == COMPLETE
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.hook.register(callback)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/flow_control/hot_source.rs"]
mod tests;
