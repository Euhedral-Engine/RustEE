//! Timed spans: the bookkeeping behind [`Stream::span_begin`](crate::Stream::span_begin).
//!
//! A span times a stretch of one stream's work. The owner opens it before the work and closes it after, then polls for the
//! duration from the same stream's source, whenever it enters: the poll reads the end once (a query, never a wait), so a
//! span is read only after its end was reached. A stream keeps a fixed number of spans in flight
//! ([`StreamOptions::spans`](crate::StreamOptions::spans)); an open or unread span holds its slot until it is read or cancelled.
//! Nothing here allocates after the stream is opened: the slots are plain fields of the single owner.

use euhedral_graph::QueueId;

#[cfg(any(test, feature = "fake", feature = "cuda"))]
use euhedral_data_structures::collections::IndexPool;

#[cfg(any(test, feature = "fake", feature = "cuda"))]
use crate::GpuError;

/// A timed span of a stream's work: opened by `span_begin`, closed by `span_end`, read by `span_poll`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    stream: QueueId,
    slot: u32,
    generation: u32,
}

impl Span {
    /// The slot of the stream's ring this span holds.
    pub fn slot(&self) -> usize {
        self.slot as usize
    }
}

#[cfg(any(test, feature = "fake", feature = "cuda"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Free,
    Open,
    Closed,
}

/// The slots of one stream's spans.
///
/// Free slots are tracked in a preallocated [`IndexPool`], so opening, closing, querying, and releasing
/// a span all run in `O(1)` time without allocating after construction.
#[cfg(any(test, feature = "fake", feature = "cuda"))]
#[derive(Debug)]
pub(crate) struct SpanBook {
    stream: QueueId,
    slots: Vec<(State, u32)>,
    free: IndexPool,
}

#[cfg(any(test, feature = "fake", feature = "cuda"))]
impl SpanBook {
    pub(crate) fn new(stream: QueueId, slots: u32) -> Self {
        let count = slots as usize;
        SpanBook {
            stream,
            slots: vec![(State::Free, 0); count],
            free: IndexPool::new(count),
        }
    }

    /// Takes a free slot in `O(1)` time: `Err(Busy)` when every slot is open or unread, `Err(Invalid)` for a stream with none.
    pub(crate) fn begin(&mut self) -> Result<Span, GpuError> {
        if self.slots.is_empty() {
            return Err(GpuError::Invalid(
                "this stream keeps no timed spans (StreamOptions::spans is 0)".into(),
            ));
        }
        let at = self.free.acquire().ok_or(GpuError::Busy)?;
        debug_assert_eq!(self.slots[at].0, State::Free);
        self.slots[at].0 = State::Open;
        Ok(Span {
            stream: self.stream,
            slot: at as u32,
            generation: self.slots[at].1,
        })
    }

    fn check(&self, span: Span, state: State) -> Result<usize, GpuError> {
        let at = span.slot as usize;
        match self.slots.get(at) {
            Some(&(s, generation))
                if span.stream == self.stream && generation == span.generation && s == state =>
            {
                Ok(at)
            }
            _ => Err(GpuError::Invalid(format!(
                "a span that is not {state:?} on this stream"
            ))),
        }
    }

    /// Closes an open span.
    pub(crate) fn end(&mut self, span: Span) -> Result<usize, GpuError> {
        let at = self.check(span, State::Open)?;
        self.slots[at].0 = State::Closed;
        Ok(at)
    }

    /// The slot of a closed span, to be read.
    pub(crate) fn closed(&self, span: Span) -> Result<usize, GpuError> {
        self.check(span, State::Closed)
    }

    /// Frees a span's slot (read, or canceled) in `O(1)` time; the span's handle is stale from here.
    pub(crate) fn release(&mut self, span: Span) -> Result<(), GpuError> {
        let at = span.slot as usize;
        let Some(&(state, generation)) = self.slots.get(at) else {
            return Err(GpuError::Invalid(
                "a span that is not on this stream".into(),
            ));
        };
        if span.stream != self.stream || generation != span.generation || state == State::Free {
            return Err(GpuError::Invalid(
                "a span that is not held on this stream".into(),
            ));
        }
        self.slots[at] = (State::Free, span.generation.wrapping_add(1));
        let released = self.free.release(at);
        debug_assert!(released, "held span slot must be in use in the free pool");
        Ok(())
    }
}

#[cfg(test)]
#[path = "../tests/unit/spans.rs"]
mod tests;
