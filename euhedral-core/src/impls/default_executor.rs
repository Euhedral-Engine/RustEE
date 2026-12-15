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
    #[allow(
        clippy::disallowed_methods,
        reason = "EXECUTOR-LIFECYCLE: DefaultExecutor implements AbstractExecutor::execute"
    )]
    fn execute(&self, frame: &mut FrameBox) -> Result<(), FrameError> {
        frame.execute()
    }

    fn hook_on_clone(&self, cpu: Option<usize>) -> Self {
        Self { cpu }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/impls/default_executor.rs"]
mod tests;
