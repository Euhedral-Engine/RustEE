use super::{CloneableObject, LatticeReceiver, LatticeSource, LatticeTerminal};
use crate::config::CloneConfig;
use crate::frames::{Failure, FrameBox, FrameError};
use crate::impls::DefaultExecutor;
use crate::metrics::time_execute;
use std::any::{Any, TypeId};
use std::mem::forget;
use std::panic::{AssertUnwindSafe, catch_unwind};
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
