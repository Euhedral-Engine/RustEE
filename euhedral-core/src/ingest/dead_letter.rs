//! A dead-letter handle: it runs a handler on a frame its holder can no longer hand on, on a lattice
//! worker. The handler gets the frame; no lifecycle method is called on it.

use crate::frames::{Frame, FrameBox, FrameError, FrameHeader};
use crate::ingest::QueueIngestSink;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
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
    /// Never refuses: a dead frame, or one sent after the sink completed, is dropped. Callable from
    /// any thread, including a `Drop`. A caller that must not drop the frame uses [`try_send`](Self::try_send).
    pub fn send(&self, frame: FrameBox, reason: DeadLetterReason) {
        drop(self.try_send(frame, reason));
    }

    /// Gives up `frame` like [`send`](Self::send), but hands it back untouched when it is dead or the sink has
    /// completed, so the caller decides where it ends. Callable from any thread. While the sink completes gracefully
    /// the frame is accepted until the sink has really ended, and handed back after; a forced completion racing the
    /// call may accept it and strand it: it stays queued and never runs.
    pub fn try_send(&self, frame: FrameBox, reason: DeadLetterReason) -> Result<(), FrameBox> {
        if !frame.is_alive() {
            return Err(frame);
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
        // A completed sink hands the wrapper back; the frame is taken out of it.
        self.sink.offer(wrapper).map_err(|mut wrapper| {
            wrapper
                .downcast_mut::<DeadLetterFrame>()
                .and_then(|body| body.letter.take())
                .map(|(frame, _)| frame)
                .expect("the wrapper made above holds its letter")
        })
    }
}

impl fmt::Debug for DeadLetterHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeadLetterHandle").finish_non_exhaustive()
    }
}

/// Releases `frame` without running or finalizing it (`execute`, `do_finally`, and
/// `do_finally_with_error` are never called).
///
/// If `dead_letters` is `Some` and `frame` is alive, sends `frame` to the handle with `reason`.
/// Otherwise (a dead frame, `None`, or a completed dead-letter sink), drops `frame` plainly.
/// Any panic from dropping `frame` is logged and contained so callers in `Drop` or cleanup paths
/// never unwind or double-panic. Thread safe; callable from any thread.
pub fn give_up(frame: FrameBox, dead_letters: Option<&DeadLetterHandle>, reason: DeadLetterReason) {
    let frame = match dead_letters {
        Some(handle) if frame.is_alive() => match handle.try_send(frame, reason) {
            Ok(()) => return,
            Err(frame) => frame,
        },
        _ => frame,
    };
    if let Err(payload) = catch_unwind(AssertUnwindSafe(move || drop(frame))) {
        log::error!("frame Drop panicked during give_up");
        let _ = catch_unwind(AssertUnwindSafe(move || drop(payload)));
    }
}

/// What a worker runs; the other lifecycle paths drop the wrapper and its frame.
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
#[path = "../../tests/unit/ingest/dead_letter.rs"]
mod tests;
