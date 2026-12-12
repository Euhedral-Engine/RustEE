//! The frame's side of waiting, and the heaps that hold frames whose wait is not over.

use std::cmp::Ordering;
use std::collections::BinaryHeap;
use std::time::Instant;

use euhedral_core::frames::{Frame, FrameBox, TypedFrame};

/// Where a frame waits, and the key that orders it there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wait {
    /// Behind `marker` on timeline `timeline` (an index below the pool's timeline count).
    Timeline { timeline: usize, marker: u64 },
    /// Until `Instant`.
    ///
    /// A killed frame that waits behind an earlier deadline goes out only when that deadline is reached, and holds
    /// what it owns until then: fine for short backstops, not for long timers.
    Until(Instant),
}

/// A frame that may have to wait before it runs. The frame answers both questions itself.
pub trait Deferrable: Frame {
    /// Where the frame waits while its wait is not over; `None` for a frame that never waits.
    ///
    /// Within one heap, a frame that is not ready must have no frame below it that is: the timeline's frames by marker
    /// value, the deadline heap's by time. It does not change while the frame is held.
    fn wait(&self) -> Option<Wait>;

    /// Whether the wait is over at `now`. Never blocks.
    fn is_ready(&self, now: Instant) -> bool;

    /// Called on a frame the pool lets go of without running it, just before it is dropped: the pool is complete and
    /// the frame was still held. A frame dropped any other way is not told. Does nothing by default.
    fn stranded(&mut self) {}
}

/// A frame in a heap: the smallest key is at the top.
struct ByKey<K, F> {
    key: K,
    frame: TypedFrame<F>,
}

impl<K: Ord, F> PartialEq for ByKey<K, F> {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl<K: Ord, F> Eq for ByKey<K, F> {}

impl<K: Ord, F> PartialOrd for ByKey<K, F> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<K: Ord, F> Ord for ByKey<K, F> {
    fn cmp(&self, other: &Self) -> Ordering {
        other.key.cmp(&self.key)
    }
}

/// The frames of one partition that wait: one heap per timeline and one by time. Plain state of one owner.
pub(super) struct Deferred<F> {
    timelines: Box<[BinaryHeap<ByKey<u64, F>>]>,
    deadlines: BinaryHeap<ByKey<Instant, F>>,
}

impl<F> Deferred<F> {
    /// Whether no frame is held.
    pub(super) fn is_empty(&self) -> bool {
        self.timelines.iter().all(BinaryHeap::is_empty) && self.deadlines.is_empty()
    }
}

impl<F: Deferrable> Deferred<F> {
    pub(super) fn new(timelines: usize) -> Self {
        Self {
            timelines: (0..timelines).map(|_| BinaryHeap::new()).collect(),
            deadlines: BinaryHeap::new(),
        }
    }

    /// Holds `frame` in the heap `wait` names. The timeline must be one this holds (checked when the frame is offered).
    pub(super) fn defer(&mut self, frame: TypedFrame<F>, wait: Wait) {
        match wait {
            Wait::Timeline { timeline, marker } => {
                self.timelines[timeline].push(ByKey { key: marker, frame });
            }
            Wait::Until(at) => self.deadlines.push(ByKey { key: at, frame }),
        }
    }

    /// Lets go of every frame held, passing each to `on_frame`; none runs.
    pub(super) fn drain_all(&mut self, mut on_frame: impl FnMut(TypedFrame<F>)) {
        for ByKey { frame, .. } in self.timelines.iter_mut().flat_map(BinaryHeap::drain) {
            on_frame(frame);
        }
        for ByKey { frame, .. } in self.deadlines.drain() {
            on_frame(frame);
        }
    }

    /// Hands `out` the frames at the heap tops that are ready or killed, timelines first, until `limit` frames, or a
    /// top for which `stop` is true. Reports how many, and whether `stop` ended the release.
    pub(super) fn release(
        &mut self,
        now: Instant,
        limit: u64,
        mut stop: impl FnMut(&FrameBox) -> bool,
        mut out: impl FnMut(FrameBox),
    ) -> (u64, bool) {
        let mut total = 0;
        for heap in &mut self.timelines {
            let (released, stopped) = release_from(heap, now, limit - total, &mut stop, &mut out);
            total += released;
            if stopped {
                return (total, true);
            }
        }
        let (released, stopped) =
            release_from(&mut self.deadlines, now, limit - total, &mut stop, &mut out);
        (total + released, stopped)
    }
}

fn release_from<K: Ord, F: Deferrable>(
    heap: &mut BinaryHeap<ByKey<K, F>>,
    now: Instant,
    limit: u64,
    stop: &mut impl FnMut(&FrameBox) -> bool,
    out: &mut impl FnMut(FrameBox),
) -> (u64, bool) {
    let mut total = 0;
    while total < limit {
        let Some(top) = heap.peek() else {
            break;
        };
        let frame = &top.frame;
        if frame.is_alive() && !frame.is_ready(now) {
            break;
        }
        if stop(frame.as_box()) {
            return (total, true);
        }
        let ByKey { frame, .. } = heap.pop().expect("the top was just seen");
        out(frame.into_box());
        total += 1;
    }
    (total, false)
}
