use super::{Frame, FrameError, FrameHeader, TypedFrame};
use crate::generics::FrameSink;
use crate::impls::Recycler;
use std::fmt;
use std::sync::Arc;

/// The owner notification a [`StepFrame`] runs when it finishes.
pub type Completion = Arc<dyn Fn() + Send + Sync>;

type Observer<T> = Box<dyn FnOnce(T) + Send>;

/// What a stepped frame does after its current step.
pub enum NextStep<S: Stepper> {
    /// Re-offer the frame to the stepper's sink with `routing_hash` in its header.
    Advance { routing_hash: u64 },
    /// Hand the frame to the parker.
    Park(S::Parker),
    /// End the frame with this terminal value.
    Finish(S::Terminal),
}

/// Takes a parked [`StepFrame`]: the owner of the event the frame waits for.
pub trait Parker<S: Stepper>: Send {
    /// Takes the frame as it is. The parker offers it again, or ends it, when the event arrives.
    fn park(self, frame: TypedFrame<StepFrame<S>>);
}

/// The step body and the state machine of a [`StepFrame`].
pub trait Stepper: Sized + Send + 'static {
    /// Who a parked frame is handed to.
    type Parker: Parker<Self>;
    /// What the frame's observer receives when the frame ends.
    type Terminal: Send + 'static;

    /// Runs the current step.
    fn execute_step(&mut self) -> Result<(), FrameError>;

    /// Decides what follows the step that just ran. `header` is the frame's own. A dead frame
    /// (`alive` false) must finish: it gets no forward work.
    fn next_step(&mut self, header: &FrameHeader, alive: bool) -> NextStep<Self>;

    /// The sink [`NextStep::Advance`] offers the frame to.
    fn sink(&self) -> Arc<dyn FrameSink>;

    /// The terminal value of a frame its sink refused; `alive` is the frame's state after the refusal.
    fn refused(&mut self, alive: bool) -> Self::Terminal;

    /// The terminal value of a frame whose step failed with `error`.
    fn failed(&mut self, error: FrameError) -> Self::Terminal;

    /// Puts the stepper and `header` back to their first-step state, before the frame returns to its
    /// pool.
    fn reset(&mut self, header: &mut FrameHeader);
}

/// A frame that runs one step of a [`Stepper`] each time a worker dispatches it, then offers itself
/// to the stepper's sink for the next, parks, or finishes.
///
/// A frame is touched only when a worker dispatches it, by [`execute`](Frame::execute) and then
/// [`do_finally`](Frame::do_finally). `do_finally` asks the stepper what follows:
/// - `Advance` rewrites the routing hash in place and re-offers the same frame. A sink that refuses
///   returns the frame untouched, and the frame then finishes here with the stepper's
///   [`refused`](Stepper::refused) terminal.
/// - `Park` hands the typed frame to the parker.
/// - `Finish` resets the stepper, returns the frame to its pool, then gives the terminal to the
///   observer and runs the completion, in that order. The completion runs even if the observer
///   panics. Nothing touches the frame after it is back in the pool.
///
/// A dropped frame is only dropped: no observer, no completion.
pub struct StepFrame<S: Stepper> {
    pub(super) stepper: S,
    observer: Option<Observer<S::Terminal>>,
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

    /// Installs the observer that receives the terminal value. Install it before the frame is
    /// dispatched.
    ///
    /// The observer runs on the thread that finishes the frame, after the frame is back in its pool,
    /// so it may check the next frame out at once. It must not block.
    pub fn observe(&mut self, observer: impl FnOnce(S::Terminal) + Send + 'static) {
        self.observer = Some(Box::new(observer));
    }

    /// Installs the owner notification, run after the observer when the frame finishes, even if the
    /// observer panics. It must not block.
    pub fn on_completion(&mut self, completion: Completion) {
        self.completion = Some(completion);
    }

    /// Offers the frame to the stepper's sink with the new routing hash. A refused frame comes back
    /// untouched and finishes here.
    fn advance(mut frame: TypedFrame<Self>, routing_hash: u64) {
        frame.header_mut().set_routing_hash(routing_hash);
        let sink = frame.stepper.sink();
        let Err(rejected) = sink.offer(frame.into_box()) else {
            return;
        };
        let mut frame = rejected.downcast::<Self>().unwrap_or_else(|_| {
            panic!("a FrameSink handed back a different frame than it was offered")
        });
        let alive = frame.is_alive();
        if alive && frame.observer.is_none() {
            log::error!("Could not offer the next step of a frame");
        }
        let terminal = frame.stepper.refused(alive);
        Self::finish(frame, terminal);
    }

    /// Returns the frame to its pool, then gives `terminal` to the observer and runs the completion.
    fn finish(mut frame: TypedFrame<Self>, terminal: S::Terminal) {
        let observer = frame.observer.take();
        let notify = Notify(frame.completion.take());
        Self::recycle(frame);
        if let Some(observer) = observer {
            observer(terminal);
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
        let alive = frame.is_alive();
        let (header, body) = frame.parts_mut();
        match body.stepper.next_step(header, alive) {
            NextStep::Advance { routing_hash } => Self::advance(frame, routing_hash),
            NextStep::Park(parker) => parker.park(frame),
            NextStep::Finish(terminal) => Self::finish(frame, terminal),
        }
    }

    fn do_finally_with_error(mut frame: TypedFrame<Self>, error: FrameError) {
        let terminal = frame.stepper.failed(error);
        Self::finish(frame, terminal);
    }

    /// Resets the stepper, drops any pending observer and completion, and returns the frame to its
    /// pool.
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
