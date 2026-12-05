use crate::frames::{FrameBox, FrameError};
use crate::generics::AbstractExecutor;

/// The minimal [`AbstractExecutor`]: executes each frame and nothing more.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DefaultExecutor {
    cpu: Option<usize>,
}

impl DefaultExecutor {
    /// An executor not bound to any CPU.
    pub const fn new() -> Self {
        Self { cpu: None }
    }

    /// An executor for `cpu`.
    pub const fn on_cpu(cpu: usize) -> Self {
        Self { cpu: Some(cpu) }
    }
}

impl AbstractExecutor for DefaultExecutor {
    fn cpu(&self) -> Option<usize> {
        self.cpu
    }

    #[inline]
    fn execute(&self, frame: &mut FrameBox) -> Result<(), FrameError> {
        frame.execute()
    }

    fn hook_on_clone(&self, cpu: Option<usize>) -> Self {
        Self { cpu }
    }
}

/// Runs `frame` on the calling thread as a worker would, and fails the caller where
/// [`run`](AbstractExecutor::run) would log the failure: an alive frame is executed, and it finishes with
/// [`do_finally`](FrameBox::do_finally) after success or cancellation, as a dead frame does. A frame that fails or panics
/// unwinds out of this call, unfinished. For a driver that must see a bad frame, such as a test.
///
/// Thread safe: it touches only `frame`, which the call owns, so any thread may call it.
pub fn run_strictly(mut frame: FrameBox) {
    if !frame.is_alive() {
        frame.do_finally();
        return;
    }
    match frame.execute() {
        Ok(()) | Err(FrameError::Cancelled) => frame.do_finally(),
        Err(error) => panic!("frame failed while run_strictly ran it: {error}"),
    }
}

#[cfg(test)]
mod tests;
