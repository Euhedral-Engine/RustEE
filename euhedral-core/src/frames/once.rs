use super::{Frame, FrameError, FrameHeader, TypedFrame};

type Continuation = Box<dyn FnOnce(bool) + Send>;

/// A frame that calls a continuation exactly once and says whether the frame ran.
///
/// The continuation gets `true` when the frame executes, and `false` when the frame ends without
/// executing: killed (its `do_finally` drops it), dropped unrun, or handed back by a refusing boundary
/// and then dropped by the caller. A boundary that refuses the frame calls nothing: `false` comes only
/// from the frame's own drop. The continuation owns what it captured, so it may carry a value from one
/// frame to the next, and it runs where the frame ends.
///
/// Boxing the continuation is the allocation of a new frame: its size is the caller's, and one
/// `OnceFrame` type serves every closure. Thread safe: the frame is held by one thread at a time.
pub struct OnceFrame {
    run: Option<Continuation>,
}

impl OnceFrame {
    /// An ordered frame of the lane `id_hash` that calls `run` once.
    pub fn new(id_hash: u64, run: impl FnOnce(bool) + Send + 'static) -> TypedFrame<Self> {
        Self::with_header(FrameHeader::new(id_hash), run)
    }

    /// An unordered frame: its routing hash is `id_hash` mixed with `seed`, so frames of one `id_hash`
    /// with different seeds spread across parallel paths.
    pub fn unordered(
        id_hash: u64,
        seed: u64,
        run: impl FnOnce(bool) + Send + 'static,
    ) -> TypedFrame<Self> {
        let mut header = FrameHeader::new(id_hash);
        header.randomize_hash(seed);
        Self::with_header(header, run)
    }

    /// A frame with the caller's `header`, such as one with a kill switch.
    pub fn with_header(
        header: FrameHeader,
        run: impl FnOnce(bool) + Send + 'static,
    ) -> TypedFrame<Self> {
        TypedFrame::new(
            header,
            Self {
                run: Some(Box::new(run)),
            },
        )
    }
}

impl std::fmt::Debug for OnceFrame {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OnceFrame")
            .field("pending", &self.run.is_some())
            .finish()
    }
}

impl Frame for OnceFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(run) = self.run.take() {
            run(true);
        }
        Ok(())
    }
}

impl Drop for OnceFrame {
    fn drop(&mut self) {
        if let Some(run) = self.run.take() {
            run(false);
        }
    }
}

#[cfg(test)]
#[path = "../../tests/unit/frames/once.rs"]
mod tests;
