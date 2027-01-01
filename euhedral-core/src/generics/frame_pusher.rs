use super::generic_defaults as defaults;

/// Accepts every frame of type `T` passed to it.
pub trait FramePusher<T>: Send + Sync {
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
