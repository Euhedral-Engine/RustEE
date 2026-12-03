use super::{Frame, FrameError, FrameHeader, TypedFrame};
use crate::flow_control::RoutingPolicy;
use crate::generics::FrameSink;
use crate::impls::Recycler;
use euhedral_hardware_utils::topology::CpuInfo;
use std::fmt;
use std::sync::Arc;

/// The owner notification a [`StepFrame`] runs when it finishes.
pub type Completion = Arc<dyn Fn() + Send + Sync>;

/// A handle a [`StepFrame`] holds in place of a boxed observer, so installing it allocates nothing.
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

enum Observer<T> {
    Once(Box<dyn FnOnce(T) + Send>),
    Handle(Handle<T>),
}

impl<T> Observer<T> {
    fn tell(self, terminal: T) {
        match self {
            Self::Once(observer) => observer(terminal),
            Self::Handle(mut handle) => {
                if let Some(handle) = handle.0.take() {
                    handle.finish(terminal);
                }
            }
        }
    }
}

/// What a stepped frame does after its current step.
pub enum NextStep<S: Stepper> {
    /// Re-offer the frame to the stepper's sink with `routing_hash` in its header.
    ///
    /// `placement` is the routing policy and origin the next step wants. `None` keeps the header's
    /// policy and origin, and any mark a placement policy left on them, untouched. `Some` writes them
    /// as the owner's, through [`set_routing_policy`](FrameHeader::set_routing_policy) and
    /// [`set_origin`](FrameHeader::set_origin).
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

    /// The terminal value of a frame that cannot go on: dead (`alive` false) when it reached
    /// `do_finally`, or refused by its sink (`alive` is its state after the refusal).
    fn abandoned(&mut self, alive: bool) -> Self::Terminal;

    /// The terminal value of a frame whose step failed with `error`.
    fn failed(&mut self, error: FrameError) -> Self::Terminal;

    /// Puts the stepper and `header` back to their first-step state, before the frame returns to its
    /// pool. A stepper that advanced with `Some(placement)` restores the owner's policy and origin
    /// here: a factory made by `FrameFactory::without_origin` does not stamp them again.
    fn reset(&mut self, header: &mut FrameHeader);
}

/// A frame that runs one step of a [`Stepper`] each time a worker dispatches it, then offers itself
/// to the stepper's sink for the next, or finishes.
///
/// A frame is touched only when a worker dispatches it, by [`execute`](Frame::execute) and then
/// [`do_finally`](Frame::do_finally). `do_finally` asks the stepper what follows:
/// - `Advance` rewrites the routing hash, and the policy and origin if the stepper gives them, in place and re-offers the same frame. A sink that refuses
///   returns the frame untouched, and the frame then finishes here with the stepper's
///   [`abandoned`](Stepper::abandoned) terminal.
/// - `Finish` resets the stepper, returns the frame to its pool, then gives the terminal to the
///   observer and runs the completion, in that order. The completion runs even if the observer
///   panics. Nothing touches the frame after it is back in the pool.
///
/// A frame that is not alive when `do_finally` runs finishes the same way with the stepper's
/// [`abandoned`](Stepper::abandoned) terminal: `next_step` is never asked and nothing is re-offered.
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

    /// The stepper, for reading its state.
    pub fn stepper(&self) -> &S {
        &self.stepper
    }

    /// The stepper, for replacing its state, such as refilling a recycled frame. It does not run a
    /// lifecycle call: only a worker dispatching the frame does.
    pub fn stepper_mut(&mut self) -> &mut S {
        &mut self.stepper
    }

    /// Installs the observer that receives the terminal value. Install it before the frame is
    /// dispatched.
    ///
    /// The observer runs on the thread that finishes the frame, after the frame is back in its pool,
    /// so it may check the next frame out at once. It must not block.
    pub fn observe(&mut self, observer: impl FnOnce(S::Terminal) + Send + 'static) {
        self.observer = Some(Observer::Once(Box::new(observer)));
    }

    /// Installs `handle` as the observer, for a handle only the crate's own owner of the frame holds, so no other holder can end the
    /// frame's observation: it receives the terminal value like
    /// [`observe`](Self::observe)'s, without a box, and is told it was abandoned if the frame is
    /// dropped or recycled before it ends.
    pub(crate) fn observe_with(&mut self, handle: Arc<impl Terminate<S::Terminal> + 'static>) {
        self.observer = Some(Observer::Handle(Handle(Some(handle))));
    }

    /// Installs the owner notification, run after the observer when the frame finishes, even if the
    /// observer panics. It must not block.
    pub fn on_completion(&mut self, completion: Completion) {
        self.completion = Some(completion);
    }

    /// Offers the frame to the stepper's sink with the new routing hash and, if given, placement. A
    /// refused frame comes back untouched and finishes here.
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
        if alive && frame.observer.is_none() {
            log::error!("Could not offer the next step of a frame");
        }
        let terminal = frame.stepper.abandoned(alive);
        Self::finish(frame, terminal);
    }

    /// Returns the frame to its pool, then gives `terminal` to the observer and runs the completion.
    fn finish(mut frame: TypedFrame<Self>, terminal: S::Terminal) {
        let observer = frame.observer.take();
        let notify = Notify(frame.completion.take());
        Self::recycle(frame);
        if let Some(observer) = observer {
            observer.tell(terminal);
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
