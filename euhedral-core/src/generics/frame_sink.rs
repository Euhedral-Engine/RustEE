use crate::frames::FrameBox;

/// Accepts or refuses a frame.
pub trait FrameSink: Send + Sync {
    /// Return `Ok(())` to accept. On refusal, return the same frame untouched in `Err`.
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox>;
}
