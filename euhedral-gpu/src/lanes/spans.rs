//! Timed span handles and single-owner slot bookkeeping for [`Stream::span_begin`](crate::Stream::span_begin).

use euhedral_data_structures::collections::IndexPool;
use euhedral_graph::QueueId;

use crate::GpuError;

/// A timed span of a stream's work: opened by `span_begin`, closed by `span_end`, read by `span_poll`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    stream: QueueId,
    slot: u32,
    generation: u32,
}

impl Span {
    /// Returns the slot index this span holds in its [`SpanBook`].
    pub fn slot(&self) -> usize {
        self.slot as usize
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Free,
    Open,
    Closed,
}

/// Single-owner slot bookkeeping for a stream's timed spans.
///
/// Not thread safe (`&mut self`). Tracks free slots in a preallocated [`IndexPool`] for `O(1)`
/// open, close, query, and release without steady-state allocations.
#[derive(Debug)]
pub struct SpanBook {
    stream: QueueId,
    slots: Vec<(State, u32)>,
    free: IndexPool,
}

impl SpanBook {
    /// Creates a span book for `stream` with `slots` reusable span slots.
    pub fn new(stream: QueueId, slots: u32) -> Self {
        let count = slots as usize;
        SpanBook {
            stream,
            slots: vec![(State::Free, 0); count],
            free: IndexPool::new(count),
        }
    }

    /// Acquires a free slot in `O(1)` time. Returns `Err(GpuError::Busy)` when full, or
    /// `Err(GpuError::Invalid)` when `slots == 0`.
    pub fn begin(&mut self) -> Result<Span, GpuError> {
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

    /// Validates an open span and returns its slot index without changing its state.
    pub fn open(&self, span: Span) -> Result<usize, GpuError> {
        self.check(span, State::Open)
    }

    /// Transitions an open span to closed and returns its slot index.
    pub fn end(&mut self, span: Span) -> Result<usize, GpuError> {
        let at = self.check(span, State::Open)?;
        self.slots[at].0 = State::Closed;
        Ok(at)
    }

    /// Validates a closed span and returns its slot index.
    pub fn closed(&self, span: Span) -> Result<usize, GpuError> {
        self.check(span, State::Closed)
    }

    /// Releases an open or closed span slot in `O(1)` time, invalidating stale handles.
    pub fn release(&mut self, span: Span) -> Result<(), GpuError> {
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
#[path = "../../tests/unit/spans.rs"]
mod tests;
