//! The one receiver a source pushes to.

use super::{AbstractExecutor, LatticeReceiver, LatticeSource, contain_completion_panic};
use crate::flow_control::UpstreamInterceptor;
use crate::frames::{Failure, FrameBox};
use crate::impls::DefaultExecutor;
use euhedral_data_structures::sync::{Callback, CompletionHook};
use std::cell::UnsafeCell;
use std::error::Error;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// Concrete dispatch handle for a [`LatticeReceiver`], resolved once at attach time.
#[derive(Clone)]
pub(crate) enum FastReceiver {
    Interceptor(Arc<UpstreamInterceptor>),
    DefaultExec(Arc<DefaultExecutor>),
    Custom(Arc<dyn LatticeReceiver>),
}

impl FastReceiver {
    /// Resolves `receiver` into a concrete built-in variant when possible, falling back to
    /// `Custom`.
    pub(crate) fn from_receiver(receiver: Arc<dyn LatticeReceiver>) -> Self {
        if let Some(erased) = receiver.fast_receiver_erased() {
            let erased = match erased.downcast::<Arc<UpstreamInterceptor>>() {
                Ok(interceptor) => return Self::Interceptor(*interceptor),
                Err(erased) => erased,
            };
            if let Ok(executor) = erased.downcast::<Arc<DefaultExecutor>>() {
                return Self::DefaultExec(*executor);
            }
        }
        Self::Custom(receiver)
    }

    #[inline]
    pub(crate) fn push(&self, frame: FrameBox) {
        match self {
            Self::Interceptor(interceptor) => interceptor.push_direct(frame),
            Self::DefaultExec(executor) => executor.run(frame),
            Self::Custom(receiver) => receiver.push(frame),
        }
    }

    #[inline]
    pub(crate) fn push_batch(&self, frames: &mut Vec<FrameBox>) {
        match self {
            Self::DefaultExec(executor) => executor.run_batch(frames),
            Self::Interceptor(interceptor) => {
                for frame in frames.drain(..) {
                    interceptor.push_direct(frame);
                }
            }
            Self::Custom(receiver) => {
                for frame in frames.drain(..) {
                    receiver.push(frame);
                }
            }
        }
    }

    pub(crate) fn on_complete(&self) {
        match self {
            Self::Interceptor(interceptor) => interceptor.on_complete(),
            Self::DefaultExec(_) => {}
            Self::Custom(receiver) => receiver.on_complete(),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum FastReceiverKind<'a> {
    Interceptor(&'a UpstreamInterceptor),
    DefaultExec(&'a DefaultExecutor),
    Custom(&'a dyn LatticeReceiver),
}

/// Borrowed push handle for the live receiver installed in a [`DownstreamSlot`].
///
/// Obtained from [`DownstreamSlot::fast_receiver`] while the slot is live. Thread safe (`Copy`,
/// `Send`, `Sync`).
#[derive(Clone, Copy)]
pub struct FastReceiverRef<'a>(FastReceiverKind<'a>);

impl<'a> FastReceiverRef<'a> {
    /// Pushes `frame` to the attached receiver.
    ///
    /// Thread safe: safe to call concurrently from any thread while the borrowed slot lives.
    #[inline]
    pub fn push(self, frame: FrameBox) {
        match self.0 {
            FastReceiverKind::Interceptor(interceptor) => interceptor.push_direct(frame),
            FastReceiverKind::DefaultExec(executor) => executor.run(frame),
            FastReceiverKind::Custom(receiver) => receiver.push(frame),
        }
    }

    #[inline]
    pub(crate) fn kind(self) -> FastReceiverKind<'a> {
        self.0
    }
}

impl fmt::Debug for FastReceiverRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FastReceiverRef").finish_non_exhaustive()
    }
}

/// Concrete receiver variant cached inside [`DownstreamSlot`] beside the trait object.
/// `Custom` holds no extra `Arc` so the caller's strong count is unchanged.
enum FastTarget {
    Custom,
    Interceptor(Arc<UpstreamInterceptor>),
    DefaultExec(Arc<DefaultExecutor>),
}

impl FastTarget {
    fn from_receiver(receiver: &dyn LatticeReceiver) -> Self {
        if let Some(erased) = receiver.fast_receiver_erased() {
            let erased = match erased.downcast::<Arc<UpstreamInterceptor>>() {
                Ok(interceptor) => return Self::Interceptor(*interceptor),
                Err(erased) => erased,
            };
            if let Ok(executor) = erased.downcast::<Arc<DefaultExecutor>>() {
                return Self::DefaultExec(*executor);
            }
        }
        Self::Custom
    }
}

/// Returned to a receiver that attaches to a source that already has one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlreadyAttached;

impl fmt::Display for AlreadyAttached {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the source already has a downstream")
    }
}

impl Error for AlreadyAttached {}

/// Returned to a receiver that attaches to a source that has already completed and takes no new downstream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceComplete;

impl fmt::Display for SourceComplete {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the source is complete")
    }
}

impl Error for SourceComplete {}

/// A source's receiver, installed once, completed once, and read without a lock.
///
/// - `attached` admits one receiver.
/// - `complete` is the source finishing.
/// - `live` is "a receiver is installed and not yet told the source completed". Whichever side
///   clears it, [`attach`](Self::attach) or [`complete`](Self::complete), owns the receiver's
///   `on_complete`, so the receiver hears it exactly once however the two race.
///
/// The receiver's `Arc` stays in the slot until the slot drops. A worker may be reading it through
/// [`receiver`](Self::receiver) when the source completes, and clearing it under that reader would
/// need reclamation; `live` is what ends its use.
///
/// The `Arc` sits inline in the slot, with no atomic of its own: `attached` admits one writer, which writes it before
/// it stores `live` (sequentially consistent, so a release), and every reader gets to it through a `live` it saw set
/// (an acquire load, or the swap in `complete`). A read costs the `live` load and no pointer hop.
///
/// Every method touches atomics only. A source's lifecycle calls (`complete`, and any clear or kill
/// it offers) may arrive from any thread while a worker is inside its `request` or `pull`, so they
/// set atomic state, and the work that needs the source's plain state ([`SourceCell`](super::SourceCell))
/// happens in the source's next `request` or `pull`, where it is the only user.
pub struct DownstreamSlot {
    attached: AtomicBool,
    complete: AtomicBool,
    live: AtomicBool,
    /// Written once, by the attach that won `attached`, before it sets `live`; read only after a `live` that was set.
    receiver: UnsafeCell<Option<Arc<dyn LatticeReceiver>>>,
    /// Concrete dispatch target for `receiver`, written once alongside `receiver` before `live` is set.
    fast: UnsafeCell<FastTarget>,
    /// Fires when the slot completes.
    hook: CompletionHook,
}

// SAFETY: `receiver` and `fast` are written once, before the release store of `live` that every
// reader acquires, and are shared only by `&` after that, which `Send + Sync` on both allows.
unsafe impl Sync for DownstreamSlot {}

impl DownstreamSlot {
    #[cfg(not(loom))]
    pub const fn new() -> Self {
        Self {
            attached: AtomicBool::new(false),
            complete: AtomicBool::new(false),
            live: AtomicBool::new(false),
            receiver: UnsafeCell::new(None),
            fast: UnsafeCell::new(FastTarget::Custom),
            hook: CompletionHook::new(),
        }
    }

    /// The hook's loom build is not `const`.
    #[cfg(loom)]
    pub fn new() -> Self {
        Self {
            attached: AtomicBool::new(false),
            complete: AtomicBool::new(false),
            live: AtomicBool::new(false),
            receiver: UnsafeCell::new(None),
            fast: UnsafeCell::new(FastTarget::Custom),
            hook: CompletionHook::new(),
        }
    }

    /// Takes `receiver` as the downstream of `source`.
    ///
    /// - A second receiver is told [`on_error`](LatticeReceiver::on_error) and the first is left
    ///   alone.
    /// - Once the slot is complete, a receiver is told [`on_complete`](LatticeReceiver::on_complete)
    ///   and nothing is installed.
    /// - Otherwise the receiver is installed and `live` is set. If the slot completed meanwhile,
    ///   the attach that clears `live` delivers `on_complete`. The receiver is then handed
    ///   `source` through [`add_upstream`](super::LatticeTerminal::add_upstream).
    pub fn attach(&self, source: Arc<dyn LatticeSource>, receiver: Arc<dyn LatticeReceiver>) {
        if self
            .attached
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            receiver.on_error(Failure::from(AlreadyAttached));
            return;
        }
        if self.is_complete() {
            receiver.on_complete();
            return;
        }
        let fast = FastTarget::from_receiver(&*receiver);
        // SAFETY: `attached` admitted this call alone, and no reader looks before `live` is set below.
        unsafe {
            *self.receiver.get() = Some(receiver.clone());
            *self.fast.get() = fast;
        }
        self.live.store(true, Ordering::SeqCst);
        // `complete` may have run between the check above and the store. Whichever side clears
        // `live` owns the notification.
        if self.complete.load(Ordering::SeqCst)
            && self
                .live
                .compare_exchange(true, false, Ordering::SeqCst, Ordering::SeqCst)
                .is_ok()
        {
            receiver.on_complete();
        }
        receiver.add_upstream(source);
    }

    /// The receiver while the slot is live: installed and not completed.
    #[inline]
    pub fn receiver(&self) -> Option<&Arc<dyn LatticeReceiver>> {
        if self.live.load(Ordering::Acquire) {
            // SAFETY: `live` was set after the receiver was written, and nothing writes it again.
            unsafe { (*self.receiver.get()).as_ref() }
        } else {
            None
        }
    }

    /// Returns a borrowed push handle for the live receiver while the slot is attached and not
    /// completed, or `None` before attach or after completion.
    ///
    /// Thread safe: lock-free and safe to call concurrently from any thread.
    #[inline]
    pub fn fast_receiver(&self) -> Option<FastReceiverRef<'_>> {
        if self.live.load(Ordering::Acquire) {
            // SAFETY: `live` was set after both `receiver` and `fast` were written, and nothing
            // writes them again.
            unsafe {
                match &*self.fast.get() {
                    FastTarget::Interceptor(interceptor) => {
                        Some(FastReceiverRef(FastReceiverKind::Interceptor(interceptor)))
                    }
                    FastTarget::DefaultExec(executor) => {
                        Some(FastReceiverRef(FastReceiverKind::DefaultExec(executor)))
                    }
                    FastTarget::Custom => (*self.receiver.get())
                        .as_deref()
                        .map(|receiver| FastReceiverRef(FastReceiverKind::Custom(receiver))),
                }
            }
        } else {
            None
        }
    }

    /// Completes the slot; the call that does so tells a live receiver `on_complete`. Returns whether this call
    /// completed it. A panic from the receiver is logged and goes no further.
    ///
    /// It does not run the callback of [`on_complete`](Self::on_complete): the source calls
    /// [`fire_completion`](Self::fire_completion) once it has released what it holds.
    pub fn complete(&self) -> bool {
        if self
            .complete
            .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            return false;
        }
        if self.live.swap(false, Ordering::SeqCst) {
            // SAFETY: the swap saw `live` set, which was after the receiver was written; nothing writes it again.
            if let Some(receiver) = unsafe { (*self.receiver.get()).as_ref() } {
                contain_completion_panic(|| receiver.on_complete());
            }
        }
        true
    }

    /// Completes the slot and fires the completion notification for a source with nothing left to
    /// release. Returns what [`complete`](Self::complete) does.
    pub fn complete_and_fire(&self) -> bool {
        let completed = self.complete();
        self.fire_completion();
        completed
    }

    /// Fires the completion notification after the source finishes releasing what it holds. A callback
    /// panic on this path is caught and logged. An overlapping registration can run the stored callback
    /// after this call returns.
    pub fn fire_completion(&self) {
        contain_completion_panic(|| {
            self.hook.fire();
        });
    }

    /// Registers a callback for [`fire_completion`](Self::fire_completion). The firing thread or an
    /// overlapping registering thread can run a stored callback. After firing, the registering thread
    /// runs its own callback during registration.
    ///
    /// On normal return, a refusal hands back the supplied callback unrun. The callback must handle
    /// its own panics and must not wait.
    pub fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.hook.register(callback)
    }

    #[inline]
    pub fn is_complete(&self) -> bool {
        self.complete.load(Ordering::Acquire)
    }
}

impl Default for DownstreamSlot {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for DownstreamSlot {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DownstreamSlot")
            .field("attached", &self.attached.load(Ordering::Relaxed))
            .field("complete", &self.complete.load(Ordering::Relaxed))
            .field("live", &self.live.load(Ordering::Relaxed))
            .finish()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/generics/downstream_slot.rs"]
mod tests;
