//! The unit of work: [`Frame`], [`FrameBox`], [`TypedFrame`], [`FrameHeader`], and the stock frames.
//!
//! A frame carries routing hashes, a liveness flag and lifecycle hooks. Frames are reusable: once a
//! frame finishes it goes back to the pool it came from (see [`recycle`](Frame::recycle)), is given
//! new input, and is dispatched again, so steady-state execution allocates nothing.
//!
//! # Hashing and routing
//!
//! A frame is routed by its [routing hash](FrameHeader::routing_hash). Frames sharing a routing hash
//! keep their relative order; frames with different routing hashes may spread across parallel paths.
//! A new frame's routing hash is its id hash, which makes it *ordered*. For stable ordering, give
//! related frames one id hash:
//!
//! ```
//! use euhedral_core::frames::FrameHeader;
//! use euhedral_hashing::hasher_api;
//!
//! let id_hash = hasher_api::mix(1234);
//! let first = FrameHeader::new(id_hash);
//! let second = FrameHeader::new(id_hash);
//! assert_eq!(first.routing_hash(), second.routing_hash());
//! ```
//!
//! For parallel distribution, vary the seed so the frames spread out:
//!
//! ```
//! # use euhedral_core::frames::FrameHeader;
//! let mut first = FrameHeader::new(7);
//! let mut second = FrameHeader::new(7);
//! first.randomize_hash(123);
//! second.randomize_hash(124);
//! assert!(!first.is_ordered());
//! assert_ne!(first.routing_hash(), second.routing_hash());
//! ```
//!
//! # Lifecycle
//!
//! An executor that receives a [`FrameBox`]:
//!
//! 1. if the frame is not [alive](FrameBox::is_alive), skips it and calls [`do_finally`](FrameBox::do_finally);
//! 2. otherwise calls [`execute`](FrameBox::execute), then
//!    - [`do_finally`](FrameBox::do_finally) when it returns `Ok` or [`FrameError::Cancelled`], or
//!    - [`do_finally_with_error`](FrameBox::do_finally_with_error) with any other error.
//!
//! The finalizer takes the frame by value: it is the frame's last owner on that executor, and
//! decides where the frame goes next (a pool, a receiver, or another queue).
//!
//! # Stepped frames
//!
//! [`StepFrame`] is the one frame lifecycle for work done in steps, each step a separate dispatch.
//! The work is a [`Stepper`]: [`execute_step`](Stepper::execute_step) runs a step, and
//! [`next_step`](Stepper::next_step) returns a [`NextStep`] after it: `Advance` re-offers the same
//! frame to the stepper's sink with a new routing hash and no pool traffic, `Park` hands the frame to
//! [`Stepper::park`], and `Finish` returns the frame to its pool, then runs
//! [`after_recycle`](Stepper::after_recycle) on what [`take_terminal`](Stepper::take_terminal) took. A dead
//! frame gets `do_finally` too: core finishes it without asking for a next step. A sink that refuses
//! an `Advance` returns the frame untouched, and the frame finishes in core too, with the stepper's
//! [`abandoned`](Stepper::abandoned) terminal. [`PipelineFrame`] is a `StepFrame` over [`PipelineStepper`].

pub mod array;
#[path = "base/benchmark.rs"]
pub mod benchmark;
#[path = "base/callback.rs"]
pub mod callback;
pub mod collection;
#[path = "base/dummy.rs"]
pub mod dummy;
#[path = "base/once.rs"]
pub mod once;
pub mod pipeline;
#[path = "base/runnable.rs"]
pub mod runnable;
pub mod step;

pub use array::ArrayFrame;
pub use benchmark::BenchmarkFrame;
pub use callback::{Callback, CallbackFrame, CallbackReceiver};
pub use collection::CollectionFrame;
pub use dummy::DummyFrame;
pub use once::OnceFrame;
pub use pipeline::{Chain, Outcome, PipelineBuilder, PipelineFrame, PipelineStepper, Status};
pub use runnable::{RunnableFrame, Task};
pub use step::{NextStep, StepFrame, Stepper};

#[path = "base/box_owner.rs"]
mod box_owner;
#[path = "base/error.rs"]
mod error;
#[path = "base/header.rs"]
mod header;
#[path = "base/header_flags.rs"]
mod header_flags;
#[path = "base/header_values.rs"]
mod header_values;
#[path = "base/ownership.rs"]
mod ownership;

pub(crate) use error::RawExecResult;
pub use error::{Failure, FrameError};
pub use header::FrameHeader;
pub(crate) use header::PlacementMark;
use header::randomized_hash;

use euhedral_data_structures::queues::{CompactPointer, PointerSlot};
use std::any::{Any, TypeId};
use std::fmt;
use std::marker::PhantomData;
use std::mem::{ManuallyDrop, offset_of};
use std::ops::{Deref, DerefMut};
use std::ptr::NonNull;

/// A unit of work. See the [module documentation](self) for the lifecycle an executor drives.
///
/// Implementors provide [`execute`](Self::execute) and, for pooled frames, override
/// [`recycle`](Self::recycle). Every frame's [`FrameHeader`] is stored by [`FrameBox`] /
/// [`TypedFrame`] alongside the frame body at offset 0.
pub trait Frame: Any + Send + Sized {
    /// Does the work. The default does nothing.
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        ownership::success()
    }

    /// Runs after [`execute`](Self::execute) returned `Ok` or [`FrameError::Cancelled`], or after the
    /// executor skipped a dead frame. The default recycles the frame.
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: default Frame::do_finally delegates to Frame::recycle"
    )]
    fn do_finally(frame: TypedFrame<Self>) {
        ownership::dispatch_owner(frame, Self::recycle);
    }

    /// Runs after [`execute`](Self::execute) failed. The default recycles the frame.
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: default Frame::do_finally_with_error delegates to Frame::recycle"
    )]
    fn do_finally_with_error(frame: TypedFrame<Self>, error: FrameError) {
        ownership::dispatch_with_discarded_error(frame, error, Self::recycle);
    }

    /// Returns the frame to its pool. The default, for frames without one, drops it.
    fn recycle(frame: TypedFrame<Self>) {
        ownership::discard(frame);
    }
}

struct FrameVTable {
    type_id: TypeId,
    execute: unsafe fn(NonNull<FrameHead>) -> RawExecResult,
    do_finally: unsafe fn(NonNull<FrameHead>),
    do_finally_with_error: unsafe fn(NonNull<FrameHead>, FrameError),
    recycle: unsafe fn(NonNull<FrameHead>),
    drop_in_place: unsafe fn(NonNull<FrameHead>),
}

impl FrameVTable {
    const fn for_type<F: Frame>() -> &'static Self {
        const {
            &FrameVTable {
                type_id: TypeId::of::<F>(),
                execute: execute_erased::<F>,
                do_finally: do_finally_erased::<F>,
                do_finally_with_error: do_finally_with_error_erased::<F>,
                recycle: recycle_erased::<F>,
                drop_in_place: drop_erased::<F>,
            }
        }
    }
}

#[repr(C)]
pub(crate) struct FrameHead {
    header: FrameHeader,
    vtable: &'static FrameVTable,
}

#[repr(C)]
struct FrameInner<F> {
    head: FrameHead,
    body: F,
}

#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::execute"
)]
unsafe fn execute_erased<F: Frame>(ptr: NonNull<FrameHead>) -> RawExecResult {
    // SAFETY: `ptr` was allocated as `Box<FrameInner<F>>` with full provenance and the caller
    // holds `&mut FrameBox`, guaranteeing exclusive access.
    let inner = unsafe { &mut *ownership::cast_pointer::<_, FrameInner<F>>(ptr.as_ptr()) };
    RawExecResult::from_result(inner.body.execute(&mut inner.head.header))
}

#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::do_finally"
)]
unsafe fn do_finally_erased<F: Frame>(ptr: NonNull<FrameHead>) {
    let (pointer, _) =
        ownership::finish_frame::<FrameInner<F>, _>(ptr.as_ptr(), ownership::Terminal::Finally);
    let frame = TypedFrame::<F> {
        raw: FrameBox {
            // SAFETY: The handoff retains the non-null pointer received by this shim.
            ptr: unsafe { NonNull::new_unchecked(pointer) },
        },
        _marker: PhantomData,
    };
    F::do_finally(frame);
}

#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::do_finally_with_error"
)]
unsafe fn do_finally_with_error_erased<F: Frame>(ptr: NonNull<FrameHead>, error: FrameError) {
    let (pointer, error) =
        ownership::finish_frame_with_error::<FrameInner<F>, _, _>(ptr.as_ptr(), error);
    let frame = TypedFrame::<F> {
        raw: FrameBox {
            // SAFETY: The handoff retains the non-null pointer received by this shim.
            ptr: unsafe { NonNull::new_unchecked(pointer) },
        },
        _marker: PhantomData,
    };
    F::do_finally_with_error(frame, error);
}

#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::recycle"
)]
unsafe fn recycle_erased<F: Frame>(ptr: NonNull<FrameHead>) {
    let (pointer, _) =
        ownership::finish_frame::<FrameInner<F>, _>(ptr.as_ptr(), ownership::Terminal::Recycle);
    let frame = TypedFrame::<F> {
        raw: FrameBox {
            // SAFETY: The handoff retains the non-null pointer received by this shim.
            ptr: unsafe { NonNull::new_unchecked(pointer) },
        },
        _marker: PhantomData,
    };
    F::recycle(frame);
}

unsafe fn drop_erased<F: Frame>(ptr: NonNull<FrameHead>) {
    // SAFETY: `ptr` came from `Box::into_raw(Box::new(FrameInner<F>)).cast::<FrameHead>()`.
    let pointer = ownership::cast_pointer::<_, FrameInner<F>>(ptr.as_ptr());
    drop(unsafe { box_owner::from_raw(pointer) });
}

/// An owned, type-erased [`Frame`] stored behind an opaque 8-byte thin pointer.
///
/// The [`FrameHeader`] sits at offset 0 of the allocation so routing, liveness checks, and
/// placement read or mutate it with no virtual dispatch.
#[repr(transparent)]
pub struct FrameBox {
    ptr: NonNull<FrameHead>,
}

// SAFETY: `FrameBox` owns a `FrameInner<F>` where `F: Frame` requires `Send` and `FrameHeader: Send`.
unsafe impl Send for FrameBox {}

// SAFETY: `FrameBox` is `#[repr(transparent)]` over `NonNull<FrameHead>` and
// `align_of::<FrameHead>() >= 2`, so `into_raw` returns a non-null, at-least-2-byte-aligned
// pointer with full `FrameInner<F>` provenance matching `FrameBox`'s in-memory representation.
// A shared `FrameBox` borrows that same `NonNull`. Shared access can inspect the separate frame
// allocation and preserves the stored pointer and its ownership.
// Both conversions preserve the frame and its observable state. The shared representation exposes
// that frame before recovery. `ManuallyDrop`, pointer casts and reconstruction return normally.
unsafe impl CompactPointer for FrameBox {
    #[inline]
    fn into_raw(self) -> *mut u8 {
        let this = ManuallyDrop::new(self);
        ownership::cast_pointer::<_, u8>(this.ptr.as_ptr())
    }

    #[inline]
    unsafe fn from_raw(ptr: *mut u8) -> Self {
        // SAFETY: caller guarantees `ptr` came from `FrameBox::into_raw` and is non-null.
        Self {
            ptr: unsafe { NonNull::new_unchecked(ownership::cast_pointer::<_, FrameHead>(ptr)) },
        }
    }
}

impl FrameBox {
    /// Allocates a new frame with `header` and `body`.
    #[inline]
    pub fn new<F: Frame>(header: FrameHeader, body: F) -> Self {
        let inner = Box::new(FrameInner {
            head: FrameHead {
                header,
                vtable: FrameVTable::for_type::<F>(),
            },
            body,
        });
        let ptr =
            ownership::transfer_pointer::<FrameInner<F>, _, FrameHead>(box_owner::into_raw(inner));
        // SAFETY: `Box::into_raw` is non-null; `FrameInner<F>` is `#[repr(C)]` with `head` at
        // offset 0; `.cast::<FrameHead>()` preserves the full `FrameInner<F>` provenance.
        Self {
            ptr: unsafe { NonNull::new_unchecked(ptr) },
        }
    }

    #[inline]
    fn vtable(&self) -> &'static FrameVTable {
        // SAFETY: `vtable` is written once at construction and never mutated.
        unsafe { (*self.ptr.as_ptr()).vtable }
    }

    #[inline]
    pub fn header(&self) -> &FrameHeader {
        // SAFETY: `self.ptr` points to a live `FrameHead` at offset 0 of `FrameInner<F>`.
        unsafe { &(*self.ptr.as_ptr()).header }
    }

    #[inline]
    pub fn header_mut(&mut self) -> &mut FrameHeader {
        // SAFETY: `&mut self` grants exclusive access to the allocation; reborrowing only the
        // `header` field preserves `self.ptr`'s full provenance for later operations.
        unsafe { &mut (*self.ptr.as_ptr()).header }
    }

    /// Whether the frame is alive: false once its kill switch is set (see [`FrameHeader::is_alive`]).
    #[inline]
    pub fn is_alive(&self) -> bool {
        self.header().is_alive()
    }

    /// Hard stop for this frame and the work sharing its kill switch.
    #[inline]
    pub fn kill(&mut self) {
        self.header_mut().kill();
    }

    /// Runs [`Frame::execute`] on the inner frame.
    #[inline]
    pub fn execute(&mut self) -> Result<(), FrameError> {
        let f = self.vtable().execute;
        // SAFETY: `self.ptr` has full `FrameInner<F>` provenance and `&mut self` grants exclusive access.
        unsafe { f(self.ptr) }.into_result()
    }

    /// Runs [`Frame::do_finally`] on the inner frame, consuming `self`.
    #[inline]
    pub fn do_finally(self) {
        let this = ManuallyDrop::new(self);
        let f = this.vtable().do_finally;
        // SAFETY: `ManuallyDrop` suppresses `FrameBox::drop`; ownership of `this.ptr` moves to `f`.
        ownership::dispatch_owner(this.ptr, |pointer| unsafe { f(pointer) });
    }

    /// Runs [`Frame::do_finally_with_error`] on the inner frame, consuming `self`.
    #[inline]
    pub fn do_finally_with_error(self, error: FrameError) {
        let this = ManuallyDrop::new(self);
        let f = this.vtable().do_finally_with_error;
        // SAFETY: `ManuallyDrop` suppresses `FrameBox::drop`; ownership of `this.ptr` moves to `f`.
        ownership::dispatch_owner((this.ptr, error), |(pointer, error)| unsafe {
            f(pointer, error)
        });
    }

    /// Runs [`Frame::recycle`] on the inner frame, consuming `self`.
    #[inline]
    pub fn recycle(self) {
        let this = ManuallyDrop::new(self);
        let f = this.vtable().recycle;
        // SAFETY: `ManuallyDrop` suppresses `FrameBox::drop`; ownership of `this.ptr` moves to `f`.
        ownership::dispatch_owner(this.ptr, |pointer| unsafe { f(pointer) });
    }

    /// Whether the inner frame body has concrete type `F`.
    #[inline]
    pub fn is<F: Frame>(&self) -> bool {
        self.vtable().type_id == TypeId::of::<F>()
    }

    /// Recovers the concrete [`TypedFrame<F>`] if the inner body is of type `F`, or hands `self` back.
    #[inline]
    pub fn downcast<F: Frame>(self) -> Result<TypedFrame<F>, Self> {
        let matches = self.is::<F>();
        ownership::select_owner(self, matches).map(|raw| TypedFrame {
            raw,
            _marker: PhantomData,
        })
    }

    /// Borrows the inner body as `&F` if its concrete type is `F`.
    #[inline]
    pub fn downcast_ref<F: Frame>(&self) -> Option<&F> {
        if self.is::<F>() {
            // SAFETY: `is::<F>()` verified the concrete body type is `F`.
            Some(unsafe { &(*ownership::cast_pointer::<_, FrameInner<F>>(self.ptr.as_ptr())).body })
        } else {
            None
        }
    }

    /// Mutably borrows the inner body as `&mut F` if its concrete type is `F`.
    #[inline]
    pub fn downcast_mut<F: Frame>(&mut self) -> Option<&mut F> {
        if self.is::<F>() {
            // SAFETY: `is::<F>()` verified the concrete body type is `F`, and `&mut self` grants
            // exclusive access.
            Some(unsafe {
                &mut (*ownership::cast_pointer::<_, FrameInner<F>>(self.ptr.as_ptr())).body
            })
        } else {
            None
        }
    }
}

impl Drop for FrameBox {
    #[inline]
    fn drop(&mut self) {
        let drop_fn = self.vtable().drop_in_place;
        // SAFETY: `self.ptr` is owned by `self` and will not be touched again after `drop`.
        ownership::dispatch_owner(self.ptr, |pointer| unsafe { drop_fn(pointer) });
    }
}

impl fmt::Debug for FrameBox {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FrameBox")
            .field("header", self.header())
            .finish_non_exhaustive()
    }
}

/// An owned, concretely typed [`Frame`] stored in the same 8-byte layout as [`FrameBox`].
///
/// Converting between `TypedFrame<F>` and [`FrameBox`] moves the 8-byte pointer with zero
/// reallocation, so pooled frames recycle back to their pool as `TypedFrame<F>` and are
/// re-dispatched as `FrameBox` without allocating.
#[repr(transparent)]
pub struct TypedFrame<F> {
    raw: FrameBox,
    _marker: PhantomData<F>,
}

// SAFETY: `TypedFrame<F>` is `#[repr(transparent)]` over `FrameBox` (plus zero-sized
// `PhantomData<F>`), preserving the same non-null, at-least-2-byte-aligned pointer representation
// and provenance.
// A shared `TypedFrame<F>` borrows the same `FrameBox` word. Shared access to the separate header
// and body preserves the word and the original frame allocation's ownership.
// Both conversions delegate to the lossless, non-unwinding `FrameBox` implementations.
// The shared representation already exposes the same typed frame before recovery.
unsafe impl<F: Frame> CompactPointer for TypedFrame<F> {
    #[inline]
    fn into_raw(self) -> *mut u8 {
        self.raw.into_raw()
    }

    #[inline]
    unsafe fn from_raw(ptr: *mut u8) -> Self {
        // SAFETY: caller guarantees `ptr` came from `TypedFrame::<F>::into_raw`.
        Self {
            raw: unsafe { FrameBox::from_raw(ptr) },
            _marker: PhantomData,
        }
    }
}

impl<F: Frame> TypedFrame<F> {
    /// Allocates a new typed frame with `header` and `body`.
    #[inline]
    pub fn new(header: FrameHeader, body: F) -> Self {
        Self {
            raw: FrameBox::new(header, body),
            _marker: PhantomData,
        }
    }

    #[inline]
    pub fn header(&self) -> &FrameHeader {
        self.raw.header()
    }

    #[inline]
    pub fn header_mut(&mut self) -> &mut FrameHeader {
        self.raw.header_mut()
    }

    #[inline]
    pub fn is_alive(&self) -> bool {
        self.raw.is_alive()
    }

    #[inline]
    pub fn kill(&mut self) {
        self.raw.kill();
    }

    /// Borrows the header and body together.
    #[inline]
    pub fn parts(&self) -> (&FrameHeader, &F) {
        // SAFETY: `self.raw.ptr` points to a live `FrameInner<F>`.
        let inner = unsafe { &*ownership::cast_pointer::<_, FrameInner<F>>(self.raw.ptr.as_ptr()) };
        (&inner.head.header, &inner.body)
    }

    /// Mutably borrows the header and body disjointly.
    #[inline]
    pub fn parts_mut(&mut self) -> (&mut FrameHeader, &mut F) {
        // SAFETY: `&mut self` grants exclusive access to `FrameInner<F>`.
        let inner =
            unsafe { &mut *ownership::cast_pointer::<_, FrameInner<F>>(self.raw.ptr.as_ptr()) };
        (&mut inner.head.header, &mut inner.body)
    }

    /// Runs [`Frame::execute`] directly without virtual dispatch.
    #[inline]
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: TypedFrame delegates to Frame::execute"
    )]
    pub fn execute(&mut self) -> Result<(), FrameError> {
        let (header, body) = self.parts_mut();
        body.execute(header)
    }

    /// Runs [`Frame::do_finally`] directly without virtual dispatch.
    #[inline]
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: TypedFrame delegates to Frame::do_finally"
    )]
    pub fn do_finally(self) {
        ownership::dispatch_owner(self, F::do_finally);
    }

    /// Runs [`Frame::do_finally_with_error`] directly without virtual dispatch.
    #[inline]
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: TypedFrame delegates to Frame::do_finally_with_error"
    )]
    pub fn do_finally_with_error(self, error: FrameError) {
        ownership::dispatch_owner((self, error), |(frame, error)| {
            F::do_finally_with_error(frame, error);
        });
    }

    /// Runs [`Frame::recycle`] directly without virtual dispatch.
    #[inline]
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: TypedFrame delegates to Frame::recycle"
    )]
    pub fn recycle(self) {
        ownership::dispatch_owner(self, F::recycle);
    }

    /// Borrows the underlying type-erased [`FrameBox`] view.
    #[inline]
    pub fn as_box(&self) -> &FrameBox {
        &self.raw
    }

    /// Erases the concrete type into a [`FrameBox`] with zero allocation.
    #[inline]
    pub fn into_box(self) -> FrameBox {
        self.raw
    }

    /// Unboxes the allocation into its `(FrameHeader, F)` parts.
    #[inline]
    pub fn into_inner(self) -> (FrameHeader, F) {
        let this = ManuallyDrop::new(self);
        let ptr =
            ownership::transfer_pointer::<FrameInner<F>, _, FrameInner<F>>(this.raw.ptr.as_ptr());
        // SAFETY: `this.raw` holds a valid `FrameInner<F>` and `ManuallyDrop` suppresses drop.
        let inner = unsafe { box_owner::from_raw(ptr) };
        (inner.head.header, inner.body)
    }

    /// Consumes `self` and returns the raw `FrameHead` pointer with full `FrameInner<F>` provenance.
    #[inline]
    pub(crate) fn into_raw(self) -> *mut FrameHead {
        let this = ManuallyDrop::new(self);
        ownership::transfer_pointer::<FrameInner<F>, _, _>(this.raw.ptr.as_ptr())
    }

    /// Reconstructs a `TypedFrame<F>` from a pointer returned by [`into_raw`](Self::into_raw).
    ///
    /// # Safety
    ///
    /// `ptr` must have been returned by `TypedFrame::<F>::into_raw` and not yet reclaimed.
    #[inline]
    pub(crate) unsafe fn from_raw(ptr: *mut FrameHead) -> Self {
        // SAFETY: caller guarantees `ptr` came from `TypedFrame::<F>::into_raw` and is non-null.
        let ptr = ownership::transfer_pointer::<FrameInner<F>, _, FrameHead>(ptr);
        let ptr = unsafe { NonNull::new_unchecked(ptr) };
        Self {
            raw: FrameBox { ptr },
            _marker: PhantomData,
        }
    }
}

impl<F: Frame> Deref for TypedFrame<F> {
    type Target = F;

    #[inline]
    fn deref(&self) -> &F {
        // SAFETY: `self.raw.ptr` points to a live `FrameInner<F>`.
        unsafe { &(*ownership::cast_pointer::<_, FrameInner<F>>(self.raw.ptr.as_ptr())).body }
    }
}

impl<F: Frame> DerefMut for TypedFrame<F> {
    #[inline]
    fn deref_mut(&mut self) -> &mut F {
        // SAFETY: `&mut self` grants exclusive access to `FrameInner<F>`.
        unsafe { &mut (*ownership::cast_pointer::<_, FrameInner<F>>(self.raw.ptr.as_ptr())).body }
    }
}

impl<F: Frame> From<TypedFrame<F>> for FrameBox {
    #[inline]
    fn from(frame: TypedFrame<F>) -> Self {
        frame.into_box()
    }
}

impl<F: Frame + fmt::Debug> fmt::Debug for TypedFrame<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (header, body) = self.parts();
        f.debug_struct("TypedFrame")
            .field("header", header)
            .field("body", body)
            .finish()
    }
}

const _: () = {
    const fn assert_send<T: Send>() {}
    assert_send::<FrameHeader>();
    assert_send::<FrameBox>();
    assert!(size_of::<FrameHeader>() <= 32);
    assert!(offset_of!(FrameHead, vtable) == 32);
    assert!(size_of::<FrameHead>() == 40);
    assert!(align_of::<FrameHead>() >= 2);
    assert!(size_of::<FrameBox>() == size_of::<usize>());
    assert!(size_of::<Option<FrameBox>>() == size_of::<usize>());
    assert!(size_of::<PointerSlot<FrameBox>>() == 8);
    assert!(size_of::<TypedFrame<DummyFrame>>() == size_of::<usize>());
    assert!(size_of::<Option<TypedFrame<DummyFrame>>>() == size_of::<usize>());
    assert!(size_of::<PointerSlot<TypedFrame<DummyFrame>>>() == 8);
};

#[path = "base/batch.rs"]
mod batch;

/// Executes each live frame in turn, stopping at the first error.
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: batch Frame::execute helper for ArrayFrame and CollectionFrame"
)]
fn execute_all<'a>(frames: impl IntoIterator<Item = &'a mut FrameBox>) -> Result<(), FrameError> {
    batch::execute(frames.into_iter(), |frame| {
        batch::execute_live(frame, |frame| FrameBox::is_alive(frame), FrameBox::execute)
    })
    .0
}

#[cfg(test)]
#[path = "../../tests/unit/frames/testing.rs"]
pub(crate) mod testing;
#[cfg(test)]
#[path = "../../tests/unit/frames.rs"]
mod tests;
