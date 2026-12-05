use crate::frames::FrameBox;
use crate::generics::FramePusher;
use crate::utils::spin_wait;

/// What a [`PushHook`] did with a frame.
pub enum Response<T> {
    /// The frame was taken.
    Ok,
    /// The frame could not be taken yet; it is handed back to be offered again.
    Retry(T),
    /// The frame is refused; it is recycled.
    Cancel(T),
    /// The frame is refused and its work stopped: it is killed, then recycled.
    Terminate(T),
}

/// The decision behind a [`LatticeHotReceiver`]: takes, defers or refuses each frame.
pub trait PushHook<T>: Send + Sync {
    fn hook_on_push(&self, frame: T) -> Response<T>;
}

/// A [`FramePusher`] that offers each frame to its [`PushHook`] until the hook stops asking for a
/// retry, backing off between attempts the way [`spin_wait::await_while`] does.
pub struct LatticeHotReceiver<H> {
    hook: H,
}

impl<H> LatticeHotReceiver<H> {
    pub fn new(hook: H) -> Self {
        Self { hook }
    }

    pub fn hook(&self) -> &H {
        &self.hook
    }
}

impl<T, H> FramePusher<T> for LatticeHotReceiver<H>
where
    T: Into<FrameBox>,
    H: PushHook<T>,
{
    fn push(&self, frame: T) {
        let mut pending = Some(frame);
        let mut refused = None;
        spin_wait::await_while(|| {
            let frame = pending
                .take()
                .expect("a retried frame is always handed back");
            match self.hook.hook_on_push(frame) {
                Response::Retry(frame) => {
                    pending = Some(frame);
                    true
                }
                response => {
                    refused = Some(response);
                    false
                }
            }
        });
        match refused {
            Some(Response::Cancel(frame)) => frame.into().recycle(),
            Some(Response::Terminate(frame)) => {
                let frame = frame.into();
                frame.kill();
                frame.recycle();
            }
            _ => {}
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/flow_control/hot_receiver/tests.rs"]
mod tests;
