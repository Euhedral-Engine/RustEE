use super::{Frame, FrameError, FrameHeader, TypedFrame};
use crate::flow_control::RoutingPolicy;
use crate::generics::FrameSink;
use crate::impls::Recycler;
use euhedral_hardware_utils::topology::CpuInfo;
use std::fmt;
use std::sync::Arc;

/// The owner notification a [`StepFrame`] runs when it finishes.
pub type Completion = Arc<dyn Fn() + Send + Sync>;

/// The observer of a [`StepFrame`].
pub(crate) trait Terminate<T>: Send + Sync {
    /// The frame ended with `terminal`. Runs after the frame is back in its pool.
    fn finish(self: Arc<Self>, terminal: T);

    /// The frame was dropped, or recycled, before it ended.
    fn abandon(self: Arc<Self>);
}

/// A [`Terminate`] handle that is told it was abandoned if it is dropped untold.
struct Handle<T>(Option<Arc<dyn Terminate<T>>>);

impl<T> Drop for Handle<T> {
    fn drop(&mut self) {
        if let Some(handle) = self.0.take() {
            handle.abandon();
        }
    }
}

/// What a stepped frame does after its current step.
pub enum NextStep<S: Stepper> {
    /// Re-offer the frame to the stepper's sink with `routing_hash` in its header.
    ///
    /// `placement` is the routing policy and origin the next step wants; `None` keeps the header's.
    Advance {
        routing_hash: u64,
        placement: Option<(RoutingPolicy, Option<CpuInfo>)>,
    },
    /// End the frame with this terminal value.
    Finish(S::Terminal),
}

/// The step body and the state machine of a [`StepFrame`].
pub trait Stepper: Sized + Send + 'static {
    /// What the frame's observer receives when the frame ends.
    type Terminal: Send + 'static;

    /// Runs the current step.
    fn execute_step(&mut self) -> Result<(), FrameError>;

    /// Decides what follows the step that just ran. `header` is the frame's own. Only called for a
    /// frame that is alive.
    fn next_step(&mut self, header: &FrameHeader) -> NextStep<Self>;

    /// The sink [`NextStep::Advance`] offers the frame to.
    fn sink(&self) -> Arc<dyn FrameSink>;

    /// The terminal value of a frame that cannot go on: dead, or refused by its sink.
    fn abandoned(&mut self, alive: bool) -> Self::Terminal;

    /// The terminal value of a frame whose step failed with `error`.
    fn failed(&mut self, error: FrameError) -> Self::Terminal;

    /// Puts the stepper and `header` back to their first-step state, before the frame returns to its
    /// pool.
    fn reset(&mut self, header: &mut FrameHeader);
}

/// A frame that runs one step of a [`Stepper`] per dispatch, then offers itself to the stepper's sink
/// for the next, or finishes. On finish it returns to its pool, then tells the observer, then runs the
/// completion. A dead frame, or one its sink refuses, finishes with the stepper's
/// [`abandoned`](Stepper::abandoned) terminal. A dropped frame runs neither.
pub struct StepFrame<S: Stepper> {
    pub(super) stepper: S,
    observer: Option<Handle<S::Terminal>>,
    completion: Option<Completion>,
    pub(super) recycler: Option<Recycler<StepFrame<S>>>,
}

impl<S: Stepper> StepFrame<S> {
    /// A frame stepping `stepper` that returns to the pool of `recycler` when it finishes.
    pub fn new(header: FrameHeader, stepper: S, recycler: Recycler<Self>) -> TypedFrame<Self> {
        TypedFrame::new(
            header,
            Self {
                stepper,
                observer: None,
                completion: None,
                recycler: Some(recycler),
            },
        )
    }

    /// The stepper, for reading its state.
    pub fn stepper(&self) -> &S {
        &self.stepper
    }

    /// The stepper, for replacing its state, such as refilling a recycled frame. It does not run a
    /// lifecycle call: only a worker dispatching the frame does.
    pub fn stepper_mut(&mut self) -> &mut S {
        &mut self.stepper
    }

    /// Installs `handle` as the observer: it receives the terminal value, and is told it was
    /// abandoned if the frame is dropped or recycled before it ends.
    pub(crate) fn observe_with(&mut self, handle: Arc<impl Terminate<S::Terminal> + 'static>) {
        self.observer = Some(Handle(Some(handle)));
    }

    /// Installs the completion, run after the observer even if the observer panics. It must not block.
    pub fn on_completion(&mut self, completion: Completion) {
        self.completion = Some(completion);
    }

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

    /// Returns the frame to its pool, then gives `terminal` to the observer and runs the completion.
    fn finish(mut frame: TypedFrame<Self>, terminal: S::Terminal) {
        let observer = frame.observer.take();
        let notify = Notify(frame.completion.take());
        Self::recycle(frame);
        if let Some(mut observer) = observer
            && let Some(handle) = observer.0.take()
        {
            handle.finish(terminal);
        }
        drop(notify);
    }
}

/// Runs the completion when dropped, so it runs even while an observer panic unwinds.
struct Notify(Option<Completion>);

impl Drop for Notify {
    fn drop(&mut self) {
        if let Some(completion) = self.0.take() {
            completion();
        }
    }
}

impl<S: Stepper> Frame for StepFrame<S> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.stepper.execute_step()
    }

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
            NextStep::Finish(terminal) => Self::finish(frame, terminal),
        }
    }

    fn do_finally_with_error(mut frame: TypedFrame<Self>, error: FrameError) {
        let terminal = frame.stepper.failed(error);
        Self::finish(frame, terminal);
    }

    fn recycle(mut frame: TypedFrame<Self>) {
        let (header, body) = frame.parts_mut();
        body.stepper.reset(header);
        body.observer = None;
        body.completion = None;
        Recycler::recycle_owned(frame, |step| step.recycler.as_ref());
    }
}

impl<S: Stepper + fmt::Debug> fmt::Debug for StepFrame<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.stepper.fmt(f)
    }
}

#[cfg(test)]
mod tests;
