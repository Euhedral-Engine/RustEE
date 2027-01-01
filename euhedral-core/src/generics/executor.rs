use super::{CloneableObject, LatticeReceiver, LatticeSource, LatticeTerminal};
use super::{generic_batch as batch, generic_defaults as defaults, generic_execution as execution};
use crate::config::CloneConfig;
use crate::frames::{Failure, FrameBox, FrameError};
use crate::impls::DefaultExecutor;
use crate::metrics::time_execute;
use std::any::{Any, TypeId};
use std::fmt::Arguments;
use std::mem::forget;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

/// Executes frames and owns their finalization.
/// The input receiver requests unbounded demand when given an upstream handle
/// and passes each pushed frame to [`run`](Self::run).
pub trait AbstractExecutor: Sized + Send + Sync + 'static {
    /// The CPU this executor runs on, if it is bound to one.
    fn cpu(&self) -> Option<usize>;

    /// Does the work of one live frame.
    fn execute(&self, frame: &mut FrameBox) -> Result<(), FrameError>;

    /// A new executor like this one, for `cpu`.
    fn hook_on_clone(&self, cpu: Option<usize>) -> Self;

    /// The default passes the first effective CPU to [`hook_on_clone`](Self::hook_on_clone).
    fn clone_for(&self, config: &CloneConfig) -> Self {
        defaults::forward(config.effective_cpus().first(), |cpu| {
            self.hook_on_clone(cpu)
        })
    }

    /// The default executes only live frames. Dead, successful and canceled frames
    /// finish normally. Other errors and caught execution panics go to the error
    /// finalizer even if logging panics. A panicking finalizer is never retried.
    ///
    /// Use [`time_execute`] around the body alone to record execution time.
    #[inline]
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: AbstractExecutor drives frame finalization"
    )]
    fn run(&self, frame: FrameBox) {
        execution::dispatch(
            &mut None,
            frame,
            FrameBox::is_alive,
            |live| catch_unwind(AssertUnwindSafe(|| time_execute(|| self.execute(live)))),
            finalize_dead,
            |frame, outcome| {
                execution::finish_caught(
                    frame,
                    outcome,
                    FrameError::is_cancelled,
                    |frame| finalize(|| frame.do_finally()),
                    finish_error,
                    finish_panic,
                );
            },
        );
    }

    /// The default drains frames in order and keeps the vector's capacity. A caught panic
    /// in execution or finalization leaves the remaining frames ready to run.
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
                batch::drain(
                    &mut iter,
                    &mut active,
                    FrameBox::is_alive,
                    |live| time_execute(|| self.execute(live)),
                    |dead| dead.do_finally(),
                    |frame, result| {
                        execution::finish(
                            frame,
                            result,
                            FrameError::is_cancelled,
                            |frame| frame.do_finally(),
                            finish_error_unchecked,
                        );
                    },
                );
            }));
            if !execution::recover(&mut active, outcome, finish_panic, log_finalizer_panic) {
                return;
            }
        }
    }
}

impl<E: AbstractExecutor> CloneableObject for E {
    fn clone_object(&self, config: &CloneConfig) -> Arc<dyn CloneableObject> {
        defaults::forward(config, |placement| Arc::new(self.clone_for(placement)))
    }

    fn input(self: Arc<Self>, stream: Arc<dyn LatticeSource>) {
        defaults::forward(self, |executor| {
            stream.add_downstream(Arc::new(ExecutionTerminal { executor }));
        });
    }
}

/// The receiver an executor attaches to each input stream.
struct ExecutionTerminal<E> {
    executor: Arc<E>,
}

impl<E: AbstractExecutor> LatticeTerminal for ExecutionTerminal<E> {
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
        defaults::request_all(|demand| upstream.request(demand));
    }
}

impl<E: AbstractExecutor> LatticeReceiver for ExecutionTerminal<E> {
    #[inline]
    fn push(&self, frame: FrameBox) {
        defaults::forward(frame, |frame| self.executor.run(frame));
    }

    fn on_complete(&self) {
        defaults::ignore(())
    }

    fn on_error(&self, error: Failure) {
        defaults::forward(error, |error| {
            diagnostic(format_args!("Executor input failed: {error}"))
        });
    }

    #[doc(hidden)]
    fn fast_receiver_erased(&self) -> Option<Box<dyn Any>> {
        defaults::direct(TypeId::of::<E>() == TypeId::of::<DefaultExecutor>(), || {
            Box::new(self.executor.clone()) as Box<dyn Any>
        })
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
fn finish_error(frame: FrameBox, error: FrameError) {
    finalize(|| finish_error_unchecked(frame, error));
}

#[cold]
#[inline(never)]
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: AbstractExecutor finalizes errored frames"
)]
fn finish_error_unchecked(frame: FrameBox, error: FrameError) {
    diagnostic(format_args!(
        "Uncaught error while executing frame: {error}"
    ));
    frame.do_finally_with_error(error);
}

#[cold]
#[inline(never)]
#[allow(
    clippy::disallowed_methods,
    reason = "EXECUTOR-LIFECYCLE: AbstractExecutor finalizes panicked frames"
)]
fn finish_panic(frame: FrameBox, panic: Box<dyn Any + Send>) {
    let failure = panic_failure(panic);
    diagnostic(format_args!("Frame panicked while executing: {failure}"));
    finalize(|| frame.do_finally_with_error(FrameError::Failed(failure)));
}

#[inline]
fn finalize(finalizer: impl FnOnce()) {
    execution::report_unwind(
        catch_unwind(AssertUnwindSafe(finalizer)),
        log_finalizer_panic,
    );
}

#[cold]
#[inline(never)]
fn log_finalizer_panic(panic: Box<dyn Any + Send>) {
    let failure = panic_failure(panic);
    diagnostic(format_args!("Frame finalizer panicked: {failure}"));
}

/// Runs a completion action and logs any unwinding panic.
pub fn contain_completion_panic(step: impl FnOnce()) {
    execution::report_unwind(catch_unwind(AssertUnwindSafe(step)), log_completion_panic);
}

#[cold]
#[inline(never)]
fn log_completion_panic(panic: Box<dyn Any + Send>) {
    let failure = panic_failure(panic);
    diagnostic(format_args!("Source completion panicked: {failure}"));
}

// A diagnostic borrows its inputs so a panicking formatter cannot consume the error.
#[cold]
fn diagnostic(message: Arguments<'_>) {
    execution::report_unwind(
        catch_unwind(AssertUnwindSafe(|| log::error!("{message}"))),
        discard_payload,
    );
}

#[cold]
fn discard_payload(payload: Box<dyn Any + Send>) {
    // Dropping a secondary panic payload could unwind again.
    execution::report_unwind(catch_unwind(AssertUnwindSafe(|| drop(payload))), forget);
}

#[cold]
#[inline(never)]
fn panic_failure(panic: Box<dyn Any + Send>) -> Failure {
    let message = match panic.downcast::<String>() {
        Ok(message) => *message,
        Err(panic) => match panic.downcast::<&'static str>() {
            Ok(message) => (*message).to_owned(),
            Err(payload) => {
                discard_payload(payload);
                "frame panicked".to_owned()
            }
        },
    };
    message.into()
}
