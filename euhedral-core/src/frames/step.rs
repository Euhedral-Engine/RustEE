use super::{Frame, FrameError, FrameHeader, TypedFrame};
use crate::flow_control::RoutingPolicy;
use crate::generics::FrameSink;
use crate::impls::Recycler;
use euhedral_hardware_utils::topology::CpuInfo;
use std::fmt;
use std::panic::{self, AssertUnwindSafe};
use std::sync::Arc;

mod terminal;
mod transfer;

use super::ownership::on_error as settle_offer;
use terminal::{reset_and_recycle, retire};
use transfer::{Action, dispatch};

/// What a stepped frame does after its current step.
pub enum NextStep<S: Stepper> {
    /// Re-offer the frame to the stepper's sink with `routing_hash` in its header.
    ///
    /// `placement` is the routing policy and origin the next step wants; `None` keeps the header's.
    Advance {
        routing_hash: u64,
        placement: Option<(RoutingPolicy, Option<CpuInfo>)>,
    },
    /// Hand the frame to [`Stepper::park`] with this parker, to wait for what the next step needs.
    Park(S::Parker),
    /// End the frame with this terminal value.
    Finish(S::Terminal),
}

/// The step body and the state machine of a [`StepFrame`].
pub trait Stepper: Sized + Send + 'static {
    /// The value a frame ends with.
    type Terminal: Send + 'static;
    /// What [`NextStep::Park`] hands to [`park`](Self::park).
    type Parker;
    /// What [`after_recycle`](Self::after_recycle) runs on.
    type AfterRecycle;

    /// Runs the current step.
    fn execute_step(&mut self) -> Result<(), FrameError>;

    /// Decides what follows the step that just ran. `header` is the frame's own. Only called for a
    /// frame that is alive.
    fn next_step(&mut self, header: &FrameHeader) -> NextStep<Self>;

    /// The sink [`NextStep::Advance`] offers the frame to.
    fn sink(&self) -> Arc<dyn FrameSink>;

    /// Hands `frame` to whatever dispatches it again once `parker`'s wait is over. Runs on the worker
    /// that dispatched the frame and must not block.
    fn park(frame: TypedFrame<StepFrame<Self>>, parker: Self::Parker);

    /// The terminal value of a frame that cannot go on: dead, or refused by its sink.
    fn abandoned(&mut self, alive: bool) -> Self::Terminal;

    /// The terminal value of a frame whose step failed with `error`.
    fn failed(&mut self, error: FrameError) -> Self::Terminal;

    /// Takes what reports `terminal`, before the frame returns to its pool. Runs on the worker that
    /// finishes the frame and must not block.
    fn take_terminal(&mut self, terminal: Self::Terminal) -> Self::AfterRecycle;

    /// Reports the end, after the frame is back in its pool, even if returning it panicked. Runs on
    /// the worker that finishes the frame and must not block.
    fn after_recycle(after: Self::AfterRecycle);

    /// Puts the stepper and `header` back to their first-step state, before the frame returns to its
    /// pool.
    fn reset(&mut self, header: &mut FrameHeader);
}

/// A frame that runs one step of a [`Stepper`] per dispatch, then offers itself to the stepper's sink
/// for the next, parks, or finishes. On finish it returns to its pool, then runs
/// [`after_recycle`](Stepper::after_recycle). A dead frame, or one its sink refuses, finishes with the
/// stepper's [`abandoned`](Stepper::abandoned) terminal.
pub struct StepFrame<S: Stepper> {
    pub(super) stepper: S,
    pub(super) recycler: Option<Recycler<StepFrame<S>>>,
}

impl<S: Stepper> StepFrame<S> {
    /// A frame stepping `stepper` that returns to the pool of `recycler` when it finishes.
    pub fn new(header: FrameHeader, stepper: S, recycler: Recycler<Self>) -> TypedFrame<Self> {
        TypedFrame::new(
            header,
            Self {
                stepper,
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
        settle_offer(sink.offer(frame.into_box()), |rejected| {
            let mut frame = rejected.downcast::<Self>().unwrap_or_else(|_| {
                panic!("a FrameSink handed back a different frame than it was offered")
            });
            let alive = frame.is_alive();
            let terminal = frame.stepper.abandoned(alive);
            Self::finish(frame, terminal);
        });
    }

    /// Returns the frame to its pool, then reports `terminal`, also when returning it panics.
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: StepFrame finishes and recycles its Stepper"
    )]
    fn finish(frame: TypedFrame<Self>, terminal: S::Terminal) {
        let recycled = retire(
            frame,
            terminal,
            |mut frame, terminal| {
                let after = frame.stepper.take_terminal(terminal);
                (frame, after)
            },
            |frame, after| {
                let recycled = panic::catch_unwind(AssertUnwindSafe(|| Self::recycle(frame)));
                (recycled, after)
            },
            S::after_recycle,
        );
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
    fn do_finally(frame: TypedFrame<Self>) {
        let alive = frame.is_alive();
        dispatch(
            frame,
            alive,
            |mut frame| {
                let (header, body) = frame.parts_mut();
                let action = match body.stepper.next_step(header) {
                    NextStep::Advance {
                        routing_hash,
                        placement,
                    } => Action::Advance((routing_hash, placement)),
                    NextStep::Park(parker) => Action::Park(parker),
                    NextStep::Finish(terminal) => Action::Finish(terminal),
                };
                (frame, action)
            },
            |mut frame| {
                let terminal = frame.stepper.abandoned(false);
                Self::finish(frame, terminal);
            },
            |frame, (routing_hash, placement)| Self::advance(frame, routing_hash, placement),
            S::park,
            Self::finish,
        );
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
    fn recycle(frame: TypedFrame<Self>) {
        reset_and_recycle(
            frame,
            |mut frame| {
                let (header, body) = frame.parts_mut();
                body.stepper.reset(header);
                frame
            },
            |frame| {
                Recycler::recycle_owned(frame, |step| step.recycler.as_ref());
            },
        );
    }
}

impl<S: Stepper + fmt::Debug> fmt::Debug for StepFrame<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.stepper.fmt(f)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/frames/step.rs"]
mod tests;
