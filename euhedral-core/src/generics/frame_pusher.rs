use super::generic_defaults as defaults;

/// A thread-safe destination that accepts every frame.
pub trait FramePusher<T>: Send + Sync {
    /// Transfers ownership of the frame.
    fn push(&self, frame: T);
}

impl<T, P> FramePusher<T> for P
where
    P: Fn(T) + Send + Sync,
{
    fn push(&self, frame: T) {
        defaults::forward(frame, self)
    }
}
