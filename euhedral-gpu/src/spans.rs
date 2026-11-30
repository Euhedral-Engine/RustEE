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

    /// Frees a span's slot (read, or cancelled) in `O(1)` time; the span's handle is stale from here.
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
mod tests {
    use std::collections::HashSet;

    use super::*;

    fn book(n: u32) -> SpanBook {
        SpanBook::new(QueueId::next(), n)
    }

    #[test]
    fn a_full_ring_is_busy_until_a_span_is_read() {
        let mut b = book(2);
        let (x, y) = (b.begin().unwrap(), b.begin().unwrap());
        assert_eq!(b.begin(), Err(GpuError::Busy));
        b.end(x).unwrap();
        assert_eq!(
            b.begin(),
            Err(GpuError::Busy),
            "closed and unread still holds its slot"
        );
        b.release(x).unwrap();
        assert!(b.begin().is_ok());
        assert_ne!(x.slot, y.slot);
    }

    #[test]
    fn a_stale_or_foreign_span_is_refused() {
        let mut b = book(1);
        let a = b.begin().unwrap();
        b.end(a).unwrap();
        b.release(a).unwrap();
        assert!(b.closed(a).is_err(), "released: stale");
        assert!(b.release(a).is_err());
        let again = b.begin().unwrap();
        assert!(
            b.end(a).is_err(),
            "the old handle names the slot's earlier use"
        );
        assert!(b.end(again).is_ok());
        let mut other = book(1);
        assert!(other.end(again).is_err(), "another stream's");
    }

    #[test]
    fn a_stream_without_spans_says_so() {
        let mut b = book(0);
        assert!(matches!(b.begin(), Err(GpuError::Invalid(_))));
    }

    #[test]
    fn many_spans_acquire_release_exhaust_and_wrap_generation() {
        const COUNT: usize = 256;
        let mut b = book(COUNT as u32);

        // Exhaust all slots and verify every slot identity is unique.
        let mut live = Vec::with_capacity(COUNT);
        let mut seen_slots = HashSet::with_capacity(COUNT);
        for _ in 0..COUNT {
            let span = b.begin().unwrap();
            assert!(seen_slots.insert(span.slot()));
            live.push(span);
        }
        assert_eq!(b.begin(), Err(GpuError::Busy));

        // Release every other span (even indices), keeping odd slots live (some closed, some open).
        let mut released_slots = HashSet::new();
        for (i, &span) in live.iter().enumerate() {
            if i % 2 == 0 {
                b.end(span).unwrap();
                assert_eq!(b.closed(span).unwrap(), span.slot());
                b.release(span).unwrap();
                assert!(b.release(span).is_err(), "double release refused");
                released_slots.insert(span.slot());
            } else if i % 4 == 1 {
                b.end(span).unwrap();
            }
        }

        // Re-acquiring yields exactly the released slots with bumped generations, then exhausts.
        let mut reacquired = Vec::with_capacity(released_slots.len());
        let mut reacquired_slots = HashSet::with_capacity(released_slots.len());
        for _ in 0..released_slots.len() {
            let span = b.begin().unwrap();
            assert!(released_slots.contains(&span.slot()));
            assert!(reacquired_slots.insert(span.slot()));
            assert_eq!(span.generation, 1);
            reacquired.push(span);
        }
        assert_eq!(b.begin(), Err(GpuError::Busy));

        // Release everything (both remaining odd spans and reacquired even spans).
        for (i, &span) in live.iter().enumerate() {
            if i % 2 == 1 {
                b.release(span).unwrap();
            }
        }
        for span in reacquired {
            b.release(span).unwrap();
        }

        // Verify generation wraparound at u32::MAX -> 0 invalidates the old handle and reuses cleanly.
        let mut single = book(1);
        single.slots[0].1 = u32::MAX;
        let max_gen = single.begin().unwrap();
        assert_eq!(max_gen.generation, u32::MAX);
        single.end(max_gen).unwrap();
        single.release(max_gen).unwrap();
        let wrapped = single.begin().unwrap();
        assert_eq!(wrapped.slot(), 0);
        assert_eq!(wrapped.generation, 0);
        assert!(single.end(max_gen).is_err());
        assert!(single.release(max_gen).is_err());
        single.end(wrapped).unwrap();
        assert_eq!(single.closed(wrapped).unwrap(), 0);
        single.release(wrapped).unwrap();
    }
}
