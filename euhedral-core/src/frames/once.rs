use super::{Frame, FrameError, FrameHeader, TypedFrame};

/// A frame that calls a continuation at most once and says whether the frame ran.
///
/// The continuation gets `true` when the frame executes, and `false`, once, when
/// [`cancel`](Self::cancel) is called or when an executor skips the frame because it was killed
/// (`do_finally`). Every other way the frame ends without running (a discard on an error path, a
/// boundary's refusal, a drop, a leak) calls nothing: a refused frame goes back to its caller
/// untouched, and dropping a frame only drops the continuation and what it captured. The
/// continuation owns what it captured, so it may carry a value from one frame to the next, and it
/// runs where the frame ends.
///
/// The continuation is stored in the frame: no allocation beyond the frame's own. Thread safe: the
/// frame is held by one thread at a time.
pub struct OnceFrame<F: FnOnce(bool) + Send + 'static> {
    run: Option<F>,
}

impl<F: FnOnce(bool) + Send + 'static> OnceFrame<F> {
    /// An ordered frame of `id_hash` that calls `run` once.
    pub fn new(id_hash: u64, run: F) -> TypedFrame<Self> {
        Self::with_header(FrameHeader::new(id_hash), run)
    }

    /// An unordered frame: its routing hash is `id_hash` mixed with `seed`, so frames of one `id_hash`
    /// with different seeds spread across parallel paths.
    pub fn unordered(id_hash: u64, seed: u64, run: F) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(id_hash);
        header.randomize_hash(seed);
        Self::with_header(header, run)
    }

    /// A frame with the caller's `header`, such as one with a kill switch.
    pub fn with_header(header: FrameHeader, run: F) -> TypedFrame<Self> {
        TypedFrame::new(header, Self { run: Some(run) })
    }

    /// Takes the pending continuation and invokes it with `false`.
    ///
    /// Returns `true` if the continuation ran, or `false` if it had already executed or been
    /// cancelled.
    pub fn cancel(&mut self) -> bool {
        if let Some(run) = self.run.take() {
            run(false);
            true
        } else {
            false
        }
    }
}

impl<F: FnOnce(bool) + Send + 'static> std::fmt::Debug for OnceFrame<F> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OnceFrame")
            .field("pending", &self.run.is_some())
            .finish()
    }
}

impl<F: FnOnce(bool) + Send + 'static> Frame for OnceFrame<F> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(run) = self.run.take() {
            run(true);
        }
        Ok(())
    }

    fn do_finally(mut frame: TypedFrame<Self>) {
        let _ = frame.cancel();
    }
}

#[cfg(test)]
#[path = "../../tests/unit/frames/once.rs"]
mod tests;
