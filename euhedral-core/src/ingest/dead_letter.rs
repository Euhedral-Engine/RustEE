//! A dead-letter handle. When a component cannot deliver an alive frame, the handle runs a handler
//! on that frame on a lattice worker.
//!
//! A component that holds frames it can no longer hand on (its owner dropped, or completed, with
//! frames still held) must not finalize them on the thread that happens to drop it. It sends them to
//! a [`DeadLetterHandle`] instead. The handle wraps each frame in a small frame and offers that to a
//! [`QueueIngestSink`] the caller built, attached to its lattice and completes. The worker that runs
//! the wrapper runs the handler on the inner frame.
//!
//! The inner frame is only ever handed to the handler or dropped plainly: no lifecycle method
//! (`execute`, `do_finally`, `do_finally_with_error`, `recycle`) is called on it. A frame that is
//! dead at `send` or when the wrapper runs, a send after the sink completed, and letters still
//! queued at `clear` or drop are all dropped plainly. Letters still queued when the sink completes
//! stay queued until `clear` or drop.

use crate::frames::{Frame, FrameBox, FrameError, FrameHeader};
use crate::ingest::QueueIngestSink;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;

type Handler = Arc<dyn Fn(FrameBox, DeadLetterReason) + Send + Sync>;

/// Why a frame was dead-lettered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DeadLetterReason {
    /// The component that held the frame was dropped.
    SourceDropped,
    /// The component that held the frame completed with the frame still held.
    SourceCompleted,
    /// A query the frame was waiting on panicked.
    QueryPanicked,
}

/// Sends frames to a handler that runs on a worker. Clone it freely: it is `Send + Sync`.
///
/// The sink is the caller's: pick its partitions, attach its
/// [`delegate`](crate::ingest::IngestSink::delegate) to a lattice, and complete it when done.
/// Nothing wakes a worker, so letters are handled at the lattice's next visit of the sink.
///
/// ```no_run
/// use euhedral_core::frames::FrameBox;
/// use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, QueueIngestSink};
/// use std::sync::Arc;
///
/// let sink = Arc::new(QueueIngestSink::new());
/// let handle = DeadLetterHandle::new(sink.clone(), |frame: FrameBox, reason: DeadLetterReason| {
///     // Runs on a worker. Re-offer the frame, or drop it; never finish it here.
///     let _ = (frame, reason);
/// });
/// // Attach `sink.delegate()` to a lattice, then:
/// // handle.send(frame, DeadLetterReason::SourceDropped);
/// # let _ = handle;
/// ```
#[derive(Clone)]
pub struct DeadLetterHandle {
    sink: Arc<QueueIngestSink>,
    handler: Handler,
}

impl DeadLetterHandle {
    /// A handle whose letters go to `sink`, to be passed to `handler` on a worker.
    ///
    /// A handler that captures its own sink, or a handle to it, makes a reference cycle while letters
    /// are queued; only `clear()`, or `complete_gracefully()` once the lattice has drained the queue,
    /// breaks it.
    pub fn new(
        sink: Arc<QueueIngestSink>,
        handler: impl Fn(FrameBox, DeadLetterReason) + Send + Sync + 'static,
    ) -> Self {
        Self {
            sink,
            handler: Arc::new(handler),
        }
    }

    /// Gives up `frame`, to be handed to the handler on a worker.
    ///
    /// This is the last step for a frame nobody else can take any more, so it never refuses and never
    /// reports: a frame that is not alive, or that arrives after the sink completed, is dropped
    /// plainly. Never blocks, takes no lock and may be called from any thread, including from a
    /// `Drop`.
    pub fn send(&self, frame: FrameBox, reason: DeadLetterReason) {
        if !frame.is_alive() {
            return;
        }
        // The wrapper's own switch, never the frame's: killing a wrapper must not kill the frame's job.
        let mut header = FrameHeader::with_kill_switch(0, Some(Arc::new(AtomicBool::new(false))));
        header.set_routing_hash(frame.header().routing_hash());
        let wrapper = FrameBox::new(
            header,
            DeadLetterFrame {
                letter: Some((frame, reason)),
                handler: self.handler.clone(),
            },
        );
        // A completed sink hands the wrapper back; dropping it drops the frame plainly.
        drop(self.sink.offer(wrapper));
    }
}

impl fmt::Debug for DeadLetterHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeadLetterHandle").finish_non_exhaustive()
    }
}

/// What a worker runs. Every lifecycle path other than `execute` keeps the frame's default, which
/// drops the wrapper and with it the inner frame.
struct DeadLetterFrame {
    letter: Option<(FrameBox, DeadLetterReason)>,
    handler: Handler,
}

impl Frame for DeadLetterFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some((frame, reason)) = self.letter.take() {
            // A frame killed since it was sent is dropped plainly, as `send` drops a dead frame.
            if frame.is_alive() {
                (self.handler)(frame, reason);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
