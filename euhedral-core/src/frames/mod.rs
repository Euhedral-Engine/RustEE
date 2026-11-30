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

mod array;
mod benchmark;
mod callback;
mod collection;
mod dummy;
mod pipeline;
mod runnable;

pub use array::ArrayFrame;
pub use benchmark::BenchmarkFrame;
pub use callback::{Callback, CallbackFrame, CallbackReceiver};
pub use collection::CollectionFrame;
pub use dummy::DummyFrame;
pub use pipeline::{Completion, Outcome, PipelineBuilder, PipelineFrame, Status};
pub use runnable::{RunnableFrame, Task};

use crate::flow_control::RoutingPolicy;
use euhedral_hardware_utils::topology::CpuInfo;
use euhedral_hashing::hasher_api;
use std::any::{Any, TypeId};
use std::error::Error;
use std::fmt;
use std::marker::PhantomData;
use std::mem::ManuallyDrop;
use std::ops::{Deref, DerefMut};
use std::ptr::NonNull;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// An error raised while running a frame.
pub type Failure = Box<dyn Error + Send + Sync + 'static>;

/// Why [`Frame::execute`] stopped early.
#[derive(Debug)]
pub enum FrameError {
    /// The frame, or the work it belongs to, was cancelled. Executors finish a cancelled frame with
    /// [`Frame::do_finally`].
    Cancelled,
    /// The frame failed. Executors finish a failed frame with [`Frame::do_finally_with_error`].
    Failed(Failure),
}

impl FrameError {
    /// A failure wrapping `error`.
    pub fn failed(error: impl Into<Failure>) -> Self {
        Self::Failed(error.into())
    }

    pub fn is_cancelled(&self) -> bool {
        matches!(self, Self::Cancelled)
    }
}

impl fmt::Display for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cancelled => f.write_str("frame cancelled"),
            Self::Failed(error) => write!(f, "frame failed: {error}"),
        }
    }
}

impl Error for FrameError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Cancelled => None,
            Self::Failed(error) => Some(&**error),
        }
    }
}

/// The state every frame carries: identity and routing hashes, origin, routing policy and kill
/// switch.
#[derive(Debug)]
pub struct FrameHeader {
    id_hash: u64,
    routing_hash: u64,
    origin: Option<CpuInfo>,
    routing_policy: RoutingPolicy,
    placement: PlacementMark,
    kill_switch: Option<Arc<AtomicBool>>,
}

/// What a placement policy overwrote, and which fields it wrote last. The owner's public setters clear the flag of
/// the field they write, so a later placement restores only fields still carrying the policy's own mark. It sits in the
/// padding of the header.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PlacementMark {
    /// The routing policy the owner had, valid while `policy_marked`.
    pub(crate) owner_policy: RoutingPolicy,
    /// The CPU of the origin the owner had (`NO_CPU` for none), valid while `origin_marked`.
    pub(crate) owner_cpu: u16,
    pub(crate) policy_marked: bool,
    pub(crate) origin_marked: bool,
}

impl PlacementMark {
    /// The `owner_cpu` of a frame with no origin.
    pub(crate) const NO_CPU: u16 = u16::MAX;
    const NONE: Self = Self {
        owner_policy: RoutingPolicy::Anywhere,
        owner_cpu: Self::NO_CPU,
        policy_marked: false,
        origin_marked: false,
    };
}

impl FrameHeader {
    /// An ordered header without a kill switch: the frame is always alive.
    pub const fn new(id_hash: u64) -> Self {
        Self {
            id_hash,
            routing_hash: id_hash,
            origin: None,
            routing_policy: RoutingPolicy::Anywhere,
            placement: PlacementMark::NONE,
            kill_switch: None,
        }
    }

    /// An ordered header whose frame dies once `kill_switch` is set.
    pub fn with_kill_switch(id_hash: u64, kill_switch: Option<Arc<AtomicBool>>) -> Self {
        Self {
            kill_switch,
            ..Self::new(id_hash)
        }
    }

    #[inline]
    pub fn id_hash(&self) -> u64 {
        self.id_hash
    }

    #[inline]
    pub fn routing_hash(&self) -> u64 {
        self.routing_hash
    }

    /// Whether the frame routes by its id hash, keeping order with frames of the same id.
    #[inline]
    pub fn is_ordered(&self) -> bool {
        self.id_hash == self.routing_hash
    }

    /// Sets the routing hash to the id hash mixed with `seed`, making the frame unordered for every
    /// seed.
    #[inline]
    pub fn randomize_hash(&mut self, seed: u64) {
        self.routing_hash = randomized_hash(self.id_hash, seed);
    }

    #[inline]
    pub(crate) fn set_routing_hash(&mut self, routing_hash: u64) {
        self.routing_hash = routing_hash;
    }

    /// Restores the routing hash to the id hash, making the frame ordered.
    #[inline]
    pub fn reset_hash(&mut self) {
        self.routing_hash = self.id_hash;
    }

    /// The CPU the frame was made on, if known.
    #[inline]
    pub fn origin(&self) -> Option<CpuInfo> {
        self.origin
    }

    /// Sets the origin as the owner's: a placement policy no longer treats it as its own mark.
    #[inline]
    pub fn set_origin(&mut self, origin: Option<CpuInfo>) {
        self.origin = origin;
        self.placement.origin_marked = false;
    }

    #[inline]
    pub fn routing_policy(&self) -> RoutingPolicy {
        self.routing_policy
    }

    /// Sets the routing policy as the owner's: a placement policy no longer treats it as its own mark.
    #[inline]
    pub fn set_routing_policy(&mut self, routing_policy: RoutingPolicy) {
        self.routing_policy = routing_policy;
        self.placement.policy_marked = false;
    }

    /// Writes the fields a placement policy chose, keeping `mark` (what it overwrote) for the next placement.
    #[inline]
    pub(crate) fn place(&mut self, mark: PlacementMark, origin: CpuInfo, policy: RoutingPolicy) {
        self.placement = mark;
        self.origin = Some(origin);
        self.routing_policy = policy;
    }

    /// Puts back the fields a placement policy marked, given the origin to restore.
    #[inline]
    pub(crate) fn unplace(&mut self, origin: impl FnOnce(u16) -> Option<CpuInfo>) {
        let mark = std::mem::replace(&mut self.placement, PlacementMark::NONE);
        if mark.policy_marked {
            self.routing_policy = mark.owner_policy;
        }
        if mark.origin_marked {
            self.origin = origin(mark.owner_cpu);
        }
    }

    #[inline]
    pub fn kill_switch(&self) -> Option<&Arc<AtomicBool>> {
        self.kill_switch.as_ref()
    }

    /// False once the kill switch is set. A frame without one is always alive.
    #[inline]
    pub fn is_alive(&self) -> bool {
        self.kill_switch
            .as_ref()
            .is_none_or(|kill_switch| !kill_switch.load(Ordering::Acquire))
    }

    /// Sets the kill switch, stopping this frame and every frame sharing the switch. Does nothing
    /// without one.
    #[inline]
    pub fn kill(&self) {
        if let Some(kill_switch) = &self.kill_switch {
            kill_switch.store(true, Ordering::Release);
        }
    }
}

/// A unit of work. See the [module documentation](self) for the lifecycle an executor drives.
///
/// Implementors provide [`execute`](Self::execute) and, for pooled frames, override
/// [`recycle`](Self::recycle). Every frame's [`FrameHeader`] is stored by [`FrameBox`] /
/// [`TypedFrame`] alongside the frame body at offset 0.
pub trait Frame: Any + Send + Sized {
    /// Does the work. The default does nothing.
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        Ok(())
    }

    /// Runs after [`execute`](Self::execute) returned `Ok` or [`FrameError::Cancelled`], or after the
    /// executor skipped a dead frame. The default recycles the frame.
    fn do_finally(frame: TypedFrame<Self>) {
        Self::recycle(frame);
    }

    /// Runs after [`execute`](Self::execute) failed. The default recycles the frame.
    fn do_finally_with_error(frame: TypedFrame<Self>, error: FrameError) {
        let _ = error;
        Self::recycle(frame);
    }

    /// Returns the frame to its pool. The default, for frames without one, drops it.
    fn recycle(frame: TypedFrame<Self>) {
        let _ = frame;
    }
}

struct FrameVTable {
    type_id: TypeId,
    execute: unsafe fn(NonNull<FrameHead>) -> Result<(), FrameError>,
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

unsafe fn execute_erased<F: Frame>(ptr: NonNull<FrameHead>) -> Result<(), FrameError> {
    // SAFETY: `ptr` was allocated as `Box<FrameInner<F>>` with full provenance and the caller
    // holds `&mut FrameBox`, guaranteeing exclusive access.
    let inner = unsafe { &mut *ptr.as_ptr().cast::<FrameInner<F>>() };
    inner.body.execute(&mut inner.head.header)
}

unsafe fn do_finally_erased<F: Frame>(ptr: NonNull<FrameHead>) {
    let frame = TypedFrame::<F> {
        raw: FrameBox { ptr },
        _marker: PhantomData,
    };
    F::do_finally(frame);
}

unsafe fn do_finally_with_error_erased<F: Frame>(ptr: NonNull<FrameHead>, error: FrameError) {
    let frame = TypedFrame::<F> {
        raw: FrameBox { ptr },
        _marker: PhantomData,
    };
    F::do_finally_with_error(frame, error);
}

unsafe fn recycle_erased<F: Frame>(ptr: NonNull<FrameHead>) {
    let frame = TypedFrame::<F> {
        raw: FrameBox { ptr },
        _marker: PhantomData,
    };
    F::recycle(frame);
}

unsafe fn drop_erased<F: Frame>(ptr: NonNull<FrameHead>) {
    // SAFETY: `ptr` came from `Box::into_raw(Box::new(FrameInner<F>)).cast::<FrameHead>()`.
    drop(unsafe { Box::from_raw(ptr.as_ptr().cast::<FrameInner<F>>()) });
}

/// An owned, type-erased [`Frame`] stored behind an opaque 8-byte thin pointer.
///
/// The [`FrameHeader`] sits at offset 0 of the allocation so routing, liveness checks, and
/// placement read or mutate it with no virtual dispatch.
pub struct FrameBox {
    ptr: NonNull<FrameHead>,
}

// SAFETY: `FrameBox` owns a `FrameInner<F>` where `F: Frame` requires `Send` and `FrameHeader: Send`.
unsafe impl Send for FrameBox {}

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
        let ptr = Box::into_raw(inner).cast::<FrameHead>();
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
    pub fn kill(&self) {
        self.header().kill();
    }

    /// Runs [`Frame::execute`] on the inner frame.
    #[inline]
    pub fn execute(&mut self) -> Result<(), FrameError> {
        let f = self.vtable().execute;
        // SAFETY: `self.ptr` has full `FrameInner<F>` provenance and `&mut self` grants exclusive access.
        unsafe { f(self.ptr) }
    }

    /// Runs [`Frame::do_finally`] on the inner frame, consuming `self`.
    #[inline]
    pub fn do_finally(self) {
        let this = ManuallyDrop::new(self);
        let f = this.vtable().do_finally;
        // SAFETY: `ManuallyDrop` suppresses `FrameBox::drop`; ownership of `this.ptr` moves to `f`.
        unsafe { f(this.ptr) }
    }

    /// Runs [`Frame::do_finally_with_error`] on the inner frame, consuming `self`.
    #[inline]
    pub fn do_finally_with_error(self, error: FrameError) {
        let this = ManuallyDrop::new(self);
        let f = this.vtable().do_finally_with_error;
        // SAFETY: `ManuallyDrop` suppresses `FrameBox::drop`; ownership of `this.ptr` moves to `f`.
        unsafe { f(this.ptr, error) }
    }

    /// Runs [`Frame::recycle`] on the inner frame, consuming `self`.
    #[inline]
    pub fn recycle(self) {
        let this = ManuallyDrop::new(self);
        let f = this.vtable().recycle;
        // SAFETY: `ManuallyDrop` suppresses `FrameBox::drop`; ownership of `this.ptr` moves to `f`.
        unsafe { f(this.ptr) }
    }

    /// Whether the inner frame body has concrete type `F`.
    #[inline]
    pub fn is<F: Frame>(&self) -> bool {
        self.vtable().type_id == TypeId::of::<F>()
    }

    /// Recovers the concrete [`TypedFrame<F>`] if the inner body is of type `F`, or hands `self` back.
    #[inline]
    pub fn downcast<F: Frame>(self) -> Result<TypedFrame<F>, Self> {
        if self.is::<F>() {
            Ok(TypedFrame {
                raw: self,
                _marker: PhantomData,
            })
        } else {
            Err(self)
        }
    }

    /// Borrows the inner body as `&F` if its concrete type is `F`.
    #[inline]
    pub fn downcast_ref<F: Frame>(&self) -> Option<&F> {
        if self.is::<F>() {
            // SAFETY: `is::<F>()` verified the concrete body type is `F`.
            Some(unsafe { &(*self.ptr.as_ptr().cast::<FrameInner<F>>()).body })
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
            Some(unsafe { &mut (*self.ptr.as_ptr().cast::<FrameInner<F>>()).body })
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
        unsafe { drop_fn(self.ptr) }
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
pub struct TypedFrame<F> {
    raw: FrameBox,
    _marker: PhantomData<F>,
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
    pub fn kill(&self) {
        self.raw.kill();
    }

    /// Borrows the header and body together.
    #[inline]
    pub fn parts(&self) -> (&FrameHeader, &F) {
        // SAFETY: `self.raw.ptr` points to a live `FrameInner<F>`.
        let inner = unsafe { &*self.raw.ptr.as_ptr().cast::<FrameInner<F>>() };
        (&inner.head.header, &inner.body)
    }

    /// Mutably borrows the header and body disjointly.
    #[inline]
    pub fn parts_mut(&mut self) -> (&mut FrameHeader, &mut F) {
        // SAFETY: `&mut self` grants exclusive access to `FrameInner<F>`.
        let inner = unsafe { &mut *self.raw.ptr.as_ptr().cast::<FrameInner<F>>() };
        (&mut inner.head.header, &mut inner.body)
    }

    /// Runs [`Frame::execute`] directly without virtual dispatch.
    #[inline]
    pub fn execute(&mut self) -> Result<(), FrameError> {
        let (header, body) = self.parts_mut();
        body.execute(header)
    }

    /// Runs [`Frame::do_finally`] directly without virtual dispatch.
    #[inline]
    pub fn do_finally(self) {
        F::do_finally(self);
    }

    /// Runs [`Frame::do_finally_with_error`] directly without virtual dispatch.
    #[inline]
    pub fn do_finally_with_error(self, error: FrameError) {
        F::do_finally_with_error(self, error);
    }

    /// Runs [`Frame::recycle`] directly without virtual dispatch.
    #[inline]
    pub fn recycle(self) {
        F::recycle(self);
    }

    /// Borrows the underlying type-erased [`FrameBox`] view.
    #[inline]
    pub fn as_box(&self) -> &FrameBox {
        &self.raw
    }

    /// Mutably borrows the underlying type-erased [`FrameBox`] view.
    #[inline]
    pub fn as_box_mut(&mut self) -> &mut FrameBox {
        &mut self.raw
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
        let ptr = this.raw.ptr.as_ptr().cast::<FrameInner<F>>();
        // SAFETY: `this.raw` holds a valid `FrameInner<F>` and `ManuallyDrop` suppresses drop.
        let inner = unsafe { Box::from_raw(ptr) };
        (inner.head.header, inner.body)
    }

    /// Consumes `self` and returns the raw `FrameHead` pointer with full `FrameInner<F>` provenance.
    #[inline]
    pub(crate) fn into_raw(self) -> *mut FrameHead {
        let this = ManuallyDrop::new(self);
        this.raw.ptr.as_ptr()
    }

    /// Reconstructs a `TypedFrame<F>` from a pointer returned by [`into_raw`](Self::into_raw).
    ///
    /// # Safety
    ///
    /// `ptr` must have been returned by `TypedFrame::<F>::into_raw` and not yet reclaimed.
    #[inline]
    pub(crate) unsafe fn from_raw(ptr: *mut FrameHead) -> Self {
        // SAFETY: caller guarantees `ptr` came from `TypedFrame::<F>::into_raw` and is non-null.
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
        unsafe { &(*self.raw.ptr.as_ptr().cast::<FrameInner<F>>()).body }
    }
}

impl<F: Frame> DerefMut for TypedFrame<F> {
    #[inline]
    fn deref_mut(&mut self) -> &mut F {
        // SAFETY: `&mut self` grants exclusive access to `FrameInner<F>`.
        unsafe { &mut (*self.raw.ptr.as_ptr().cast::<FrameInner<F>>()).body }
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
    assert!(size_of::<FrameBox>() == size_of::<usize>());
    assert!(size_of::<Option<FrameBox>>() == size_of::<usize>());
    assert!(size_of::<TypedFrame<DummyFrame>>() == size_of::<usize>());
    assert!(size_of::<Option<TypedFrame<DummyFrame>>>() == size_of::<usize>());
};

/// The routing hash [`FrameHeader::randomize_hash`] gives a frame with `id_hash` and `seed`.
fn randomized_hash(id_hash: u64, seed: u64) -> u64 {
    id_hash ^ hasher_api::mix_with_zero_check(seed)
}

/// Executes each live frame in turn, stopping at the first error.
fn execute_all<'a>(frames: impl IntoIterator<Item = &'a mut FrameBox>) -> Result<(), FrameError> {
    for frame in frames {
        if frame.is_alive() {
            frame.execute()?;
        }
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod testing;
#[cfg(test)]
mod tests;
