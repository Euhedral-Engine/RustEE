use super::{
    Failure, Frame, FrameBox, FrameError, FrameHead, FrameHeader, FrameInner, FrameVTable,
    NextStep, RawExecResult, StepFrame, Stepper, TypedFrame, drop_erased,
};
use crate::config::CloneConfig;
use crate::flow_control::RoutingPolicy;
use crate::generics::{CloneableObject, LatticeReceiver, LatticeSource, LatticeTerminal};
use crate::impls::{DefaultExecutor, Recycler};
use crate::metrics::time_execute;
use euhedral_hardware_utils::topology::CpuInfo;
use std::any::{Any, TypeId};
use std::marker::PhantomData;
use std::mem::{ManuallyDrop, forget};
use std::panic::{self, AssertUnwindSafe, catch_unwind};
use std::ptr::NonNull;
use std::sync::Arc;

/// The terminal sink of the lattice: receives frames and owns their execution and finalization.
///
/// An executor supplies [`execute`](Self::execute) and [`hook_on_clone`](Self::hook_on_clone); every
/// executor is a [`CloneableObject`] whose [`input`](CloneableObject::input) attaches a terminal that
/// requests unbounded demand and [runs](Self::run) each frame pushed to it.
pub trait AbstractExecutor: Sized + Send + Sync + 'static {
    /// The CPU this executor runs on, if it is bound to one.
    fn cpu(&self) -> Option<usize>;

    /// Does the work of one live frame.
    fn execute(&self, frame: &mut FrameBox) -> Result<(), FrameError>;

    /// A new executor like this one, for `cpu`.
    fn hook_on_clone(&self, cpu: Option<usize>) -> Self;

    /// A new executor on the first of `config`'s effective CPUs.
    fn clone_for(&self, config: &CloneConfig) -> Self {
        self.hook_on_clone(config.effective_cpus().first())
    }

    /// Runs `frame` through its lifecycle and hands it to its finalizer:
    ///
    /// - a frame that is not alive is not executed, and finishes with
    ///   [`do_finally`](FrameBox::do_finally);
    /// - a frame whose execution succeeds or is cancelled finishes with `do_finally`;
    /// - a frame whose execution fails, or panics, finishes with
    ///   [`do_finally_with_error`](FrameBox::do_finally_with_error).
    ///
    /// An unwinding panic in either finalizer is caught and logged. The hook consumes the frame,
    /// and any remaining cleanup in the hook is skipped.
    ///
    /// On a lattice worker with metrics, `execute` is timed into the worker's
    /// `.execution.serviceTime` summary ([`time_execute`]); the finalizer is not. An executor that
    /// overrides `run` opts in by wrapping its call to [`execute`](Self::execute) in
    /// [`time_execute`].
    #[inline]
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: AbstractExecutor drives frame finalization"
    )]
    fn run(&self, mut frame: FrameBox) {
        if !frame.is_alive() {
            finalize_dead(frame);
            return;
        }
        match catch_unwind(AssertUnwindSafe(|| {
            time_execute(|| self.execute(&mut frame))
        })) {
            Ok(Ok(())) | Ok(Err(FrameError::Cancelled)) => finalize(|| frame.do_finally()),
            Ok(Err(error)) => finish_error(frame, error),
            Err(panic) => finish_panic(frame, panic),
        }
    }

    /// Runs every frame in `frames` in order under a single outer `catch_unwind` boundary,
    /// draining `frames` while preserving its capacity for reuse.
    ///
    /// On the non-panicking path, the entire batch executes and finalizes with one unwind boundary
    /// instead of two per frame. If a frame panics in [`execute`](Self::execute) or in its
    /// finalizer, recovery matches [`run`](Self::run) frame-for-frame and resumes with the
    /// remaining frames in `frames`.
    #[inline]
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: AbstractExecutor drives batch frame finalization"
    )]
    fn run_batch(&self, frames: &mut Vec<FrameBox>) {
        if frames.is_empty() {
            return;
        }
        let mut iter = frames.drain(..);
        let mut active: Option<FrameBox> = None;
        loop {
            let outcome = catch_unwind(AssertUnwindSafe(|| {
                for frame in iter.by_ref() {
                    if !frame.is_alive() {
                        frame.do_finally();
                        continue;
                    }
                    let slot = active.insert(frame);
                    let result = time_execute(|| self.execute(slot));
                    let frame = active.take().expect("active holds the frame just inserted");
                    match result {
                        Ok(()) | Err(FrameError::Cancelled) => frame.do_finally(),
                        Err(error) => finish_error_unchecked(frame, error),
                    }
                }
            }));
            match outcome {
                Ok(()) => return,
                Err(panic) => recover_batch_panic(active.take(), panic),
            }
        }
    }
}

impl<E: AbstractExecutor> CloneableObject for E {
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
        Arc::new(self.clone_for(config))
    }

    fn input(self: Arc<Self>, stream: Arc<dyn LatticeSource>) {
        stream.add_downstream(Arc::new(ExecutionTerminal { executor: self }));
    }
}

/// The receiver an executor attaches to each input stream.
struct ExecutionTerminal<E> {
    executor: Arc<E>,
}

impl<E: AbstractExecutor> LatticeTerminal for ExecutionTerminal<E> {
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
        upstream.request(u64::MAX);
    }
}

impl<E: AbstractExecutor> LatticeReceiver for ExecutionTerminal<E> {
    #[inline]
    fn push(&self, frame: FrameBox) {
        self.executor.run(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, error: Failure) {
        log::error!("Executor input failed: {error}");
    }

    #[doc(hidden)]
    fn fast_receiver_erased(&self) -> Option<Box<dyn Any>> {
        if TypeId::of::<E>() == TypeId::of::<DefaultExecutor>() {
            Some(Box::new(self.executor.clone()))
        } else {
            None
        }
    }
}

#[cold]
#[inline(never)]
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: AbstractExecutor finalizes dead frames"
)]
fn finalize_dead(frame: FrameBox) {
    finalize(|| frame.do_finally());
}

#[cold]
#[inline(never)]
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: AbstractExecutor finalizes errored frames"
)]
fn finish_error(frame: FrameBox, error: FrameError) {
    log::error!("Uncaught error while executing frame: {error}");
    finalize(|| frame.do_finally_with_error(error));
}

#[cold]
#[inline(never)]
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: AbstractExecutor finalizes errored batch frames"
)]
fn finish_error_unchecked(frame: FrameBox, error: FrameError) {
    log::error!("Uncaught error while executing frame: {error}");
    frame.do_finally_with_error(error);
}

#[cold]
#[inline(never)]
fn recover_batch_panic(active: Option<FrameBox>, panic: Box<dyn Any + Send>) {
    match active {
        Some(frame) => finish_panic(frame, panic),
        None => log_finalizer_panic(panic),
    }
}

#[cold]
#[inline(never)]
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: AbstractExecutor finalizes panicked frames"
)]
fn finish_panic(frame: FrameBox, panic: Box<dyn Any + Send>) {
    let failure = panic_failure(panic);
    log::error!("Frame panicked while executing: {failure}");
    finalize(|| frame.do_finally_with_error(FrameError::Failed(failure)));
}

#[inline]
fn finalize(finalizer: impl FnOnce()) {
    if let Err(panic) = catch_unwind(AssertUnwindSafe(finalizer)) {
        log_finalizer_panic(panic);
    }
}

#[cold]
#[inline(never)]
fn log_finalizer_panic(panic: Box<dyn Any + Send>) {
    let failure = panic_failure(panic);
    log::error!("Frame finalizer panicked: {failure}");
}

/// Runs `step`, a source's completion work that calls user code (a receiver's `on_complete` or a completion
/// callback). A panic is logged like a frame's and goes no further, so the worker running it keeps going.
pub fn contain_completion_panic(step: impl FnOnce()) {
    if let Err(panic) = catch_unwind(AssertUnwindSafe(step)) {
        log_completion_panic(panic);
    }
}

#[cold]
#[inline(never)]
fn log_completion_panic(panic: Box<dyn Any + Send>) {
    let failure = panic_failure(panic);
    log::error!("Source completion panicked: {failure}");
}

#[cold]
#[inline(never)]
fn panic_failure(panic: Box<dyn Any + Send>) -> Failure {
    let message = match panic.downcast::<String>() {
        Ok(message) => *message,
        Err(panic) => match panic.downcast::<&'static str>() {
            Ok(message) => (*message).to_owned(),
            Err(payload) => {
                if let Err(secondary) = catch_unwind(AssertUnwindSafe(|| drop(payload))) {
                    // A secondary panic payload may also panic during drop.
                    forget(secondary);
                }
                "frame panicked".to_owned()
            }
        },
    };
    message.into()
}

#[inline]
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: the default finalizers return the frame to its pool"
)]
pub(super) fn recycle_default<F: Frame>(frame: TypedFrame<F>) {
    F::recycle(frame);
}

/// Executes each live frame in turn, stopping at the first error.
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: batch Frame::execute helper for ArrayFrame and CollectionFrame"
)]
pub(super) fn execute_all<'a>(
    frames: impl IntoIterator<Item = &'a mut FrameBox>,
) -> Result<(), FrameError> {
    for frame in frames {
        if frame.is_alive() {
            frame.execute()?;
        }
    }
    Ok(())
}

impl FrameVTable {
    pub(super) const fn for_type<F: Frame>() -> &'static Self {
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

impl FrameBox {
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
}
impl<F: Frame> TypedFrame<F> {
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
        F::do_finally(self);
    }

    /// Runs [`Frame::do_finally_with_error`] directly without virtual dispatch.
    #[inline]
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: TypedFrame delegates to Frame::do_finally_with_error"
    )]
    pub fn do_finally_with_error(self, error: FrameError) {
        F::do_finally_with_error(self, error);
    }

    /// Runs [`Frame::recycle`] directly without virtual dispatch.
    #[inline]
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: TypedFrame delegates to Frame::recycle"
    )]
    pub fn recycle(self) {
        F::recycle(self);
    }
}
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::execute"
)]
unsafe fn execute_erased<F: Frame>(ptr: NonNull<FrameHead>) -> RawExecResult {
    // SAFETY: `ptr` was allocated as `Box<FrameInner<F>>` with full provenance and the caller
    // holds `&mut FrameBox`, guaranteeing exclusive access.
    let inner = unsafe { &mut *ptr.as_ptr().cast::<FrameInner<F>>() };
    RawExecResult::from_result(inner.body.execute(&mut inner.head.header))
}

#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::do_finally"
)]
unsafe fn do_finally_erased<F: Frame>(ptr: NonNull<FrameHead>) {
    let frame = TypedFrame::<F> {
        raw: FrameBox { ptr },
        _marker: PhantomData,
    };
    F::do_finally(frame);
}

#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::do_finally_with_error"
)]
unsafe fn do_finally_with_error_erased<F: Frame>(ptr: NonNull<FrameHead>, error: FrameError) {
    let frame = TypedFrame::<F> {
        raw: FrameBox { ptr },
        _marker: PhantomData,
    };
    F::do_finally_with_error(frame, error);
}

#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: FrameBox vtable shim delegates to Frame::recycle"
)]
unsafe fn recycle_erased<F: Frame>(ptr: NonNull<FrameHead>) {
    let frame = TypedFrame::<F> {
        raw: FrameBox { ptr },
        _marker: PhantomData,
    };
    F::recycle(frame);
}

impl<S: Stepper> StepFrame<S> {
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: StepFrame advances and abandons its Stepper"
    )]
    fn advance(
        mut frame: TypedFrame<Self>,
        routing_hash: u64,
        placement: Option<(RoutingPolicy, Option<CpuInfo>)>,
    ) {
        let header = frame.header_mut();
        header.set_routing_hash(routing_hash);
        if let Some((policy, origin)) = placement {
            header.set_routing_policy(policy);
            header.set_origin(origin);
        }
        let sink = frame.stepper.sink();
        let Err(rejected) = sink.offer(frame.into_box()) else {
            return;
        };
        let mut frame = rejected.downcast::<Self>().unwrap_or_else(|_| {
            panic!("a FrameSink handed back a different frame than it was offered")
        });
        let alive = frame.is_alive();
        let terminal = frame.stepper.abandoned(alive);
        Self::finish(frame, terminal);
    }

    /// Returns the frame to its pool, then reports `terminal`, also when returning it panics.
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: StepFrame finishes and recycles its Stepper"
    )]
    fn finish(mut frame: TypedFrame<Self>, terminal: S::Terminal) {
        let after = frame.stepper.take_terminal(terminal);
        let recycled = panic::catch_unwind(AssertUnwindSafe(|| Self::recycle(frame)));
        S::after_recycle(after);
        if let Err(payload) = recycled {
            panic::resume_unwind(payload);
        }
    }
}

impl<S: Stepper> Frame for StepFrame<S> {
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: StepFrame::execute delegates to Stepper::execute_step"
    )]
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.stepper.execute_step()
    }

    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: StepFrame::do_finally drives Stepper transitions"
    )]
    fn do_finally(mut frame: TypedFrame<Self>) {
        if !frame.is_alive() {
            let terminal = frame.stepper.abandoned(false);
            return Self::finish(frame, terminal);
        }
        let (header, body) = frame.parts_mut();
        match body.stepper.next_step(header) {
            NextStep::Advance {
                routing_hash,
                placement,
            } => Self::advance(frame, routing_hash, placement),
            NextStep::Park(parker) => S::park(frame, parker),
            NextStep::Finish(terminal) => Self::finish(frame, terminal),
        }
    }

    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: StepFrame::do_finally_with_error delegates to Stepper::failed"
    )]
    fn do_finally_with_error(mut frame: TypedFrame<Self>, error: FrameError) {
        let terminal = frame.stepper.failed(error);
        Self::finish(frame, terminal);
    }

    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: StepFrame::recycle delegates to Stepper::reset"
    )]
    fn recycle(mut frame: TypedFrame<Self>) {
        let (header, body) = frame.parts_mut();
        body.stepper.reset(header);
        Recycler::recycle_owned(frame, |step| step.recycler.as_ref());
    }
}
