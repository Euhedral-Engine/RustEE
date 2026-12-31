use super::{Frame, FrameError, FrameHeader, TypedFrame};
use crate::generics::FramePusher;
use crate::impls::Recycler;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

#[path = "callback/result.rs"]
mod result;

/// The function a [`CallbackFrame`] applies, shareable between the frames of one pool.
pub type Callback<T, R> = Arc<dyn Fn(&T) -> R + Send + Sync>;

/// Where a [`CallbackFrame`] goes once it has a result.
pub type CallbackReceiver<T, R> = Arc<dyn FramePusher<TypedFrame<CallbackFrame<T, R>>>>;

/// A frame that applies a function to its payload and hands itself, result and all, to a receiver.
///
/// A frame that ran is pushed to the receiver when it finishes, and the receiver owns it from then
/// on: it reads the result and calls [`recycle`](TypedFrame::recycle) when done. A frame that never ran,
/// because it was dead, and a frame that failed go straight back to their pool instead.
pub struct CallbackFrame<T: Send + 'static, R: Send + 'static> {
    payload: T,
    ret_val: Option<R>,
    function: Callback<T, R>,
    receiver: CallbackReceiver<T, R>,
    recycler: Option<Recycler<CallbackFrame<T, R>>>,
}

impl<T: Send + 'static, R: Send + 'static> CallbackFrame<T, R> {
    /// An ordered frame without a pool or kill switch.
    pub fn new(
        id_hash: u64,
        payload: T,
        function: Callback<T, R>,
        receiver: CallbackReceiver<T, R>,
    ) -> TypedFrame<Self> {
        Self::with_recycler(id_hash, payload, function, receiver, None, None)
    }

    /// A frame that the receiver can return to `recycler`, and that dies with `kill_switch`.
    pub fn with_recycler(
        id_hash: u64,
        payload: T,
        function: Callback<T, R>,
        receiver: CallbackReceiver<T, R>,
        recycler: Option<Recycler<CallbackFrame<T, R>>>,
        kill_switch: Option<Arc<AtomicBool>>,
    ) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::with_kill_switch(id_hash, kill_switch),
            Self {
                payload,
                ret_val: None,
                function,
                receiver,
                recycler,
            },
        )
    }

    pub fn payload(&self) -> &T {
        &self.payload
    }

    /// The function's result, once the frame has run.
    pub fn ret_val(&self) -> Option<&R> {
        self.ret_val.as_ref()
    }

    pub fn take_ret_val(&mut self) -> Option<R> {
        result::take(&mut self.ret_val)
    }

    /// Puts in a new payload and clears the last result, handing back the old payload.
    pub fn replace(&mut self, payload: T) -> T {
        result::clear(&mut self.ret_val);
        std::mem::replace(&mut self.payload, payload)
    }

    fn return_to_pool(mut frame: TypedFrame<Self>) {
        result::clear(&mut frame.ret_val);
        Recycler::recycle_owned(frame, |frame| frame.recycler.as_ref());
    }
}

impl<T, R> Frame for CallbackFrame<T, R>
where
    T: Send + 'static,
    R: Send + 'static,
{
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        result::apply(&self.payload, &mut self.ret_val, |payload| {
            (self.function)(payload)
        });
        Ok(())
    }

    /// Hands a frame that ran to the receiver; returns one that did not to its pool.
    fn do_finally(frame: TypedFrame<Self>) {
        result::finalize(
            frame,
            |frame| frame.ret_val.is_some(),
            |frame| {
                let receiver = Arc::clone(&frame.receiver);
                receiver.push(frame);
            },
            Self::return_to_pool,
        );
    }

    /// Clears the result and returns the frame to its pool, if it has one.
    fn recycle(frame: TypedFrame<Self>) {
        Self::return_to_pool(frame);
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/frames/callback.rs"]
mod tests;
