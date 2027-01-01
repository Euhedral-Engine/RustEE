use crate::frames::FrameBox;

/// A thread-safe destination that can refuse a frame.
pub trait FrameSink: Send + Sync {
    /// Takes ownership on success. On refusal, returns the same frame untouched.
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox>;
}
