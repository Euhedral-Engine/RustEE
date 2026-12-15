//! The frame's side of waiting, and the heaps that hold frames whose wait is not over.

use std::cmp::Ordering;
use std::collections::BinaryHeap;
use std::fmt;
use std::mem;
use std::time::Instant;

use euhedral_core::frames::{Frame, FrameBox, OnceFrame, TypedFrame};

/// Where a frame waits, and the key that orders it there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wait {
    /// Behind `marker` on timeline `timeline` (an index below the pool's timeline count).
    Timeline { timeline: usize, marker: u64 },
    /// Until `Instant`.
    ///
    /// While the pool's or source's kill switch is set, killed waiting frames are released on the
    /// next visit even when an earlier live deadline is not ready yet. A frame killed only by its
    /// own independent switch still waits behind an earlier live deadline until that deadline is
    /// reached, so give it a short deadline.
    Until(Instant),
}

/// A frame that may have to wait before it runs. The frame answers both questions itself.
/// `wait`, `is_ready` and `is_alive` run inside the source's visit: a panic in one is the caller's to prevent, and a
/// graceful close of a source it unwinds through never ends.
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

impl<F: FnOnce(bool) + Send + 'static> Deferrable for OnceFrame<F> {
    fn wait(&self) -> Option<Wait> {
        None
    }

    fn is_ready(&self, _now: Instant) -> bool {
        true
    }

    fn stranded(&mut self) {
        let _ = self.cancel();
    }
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

/// Frames waiting on timelines or deadlines: one min-heap per timeline and one by deadline.
/// Not thread safe; owned by a single consumer or guarded by an outer lock or [`SourceCell`].
///
/// [`SourceCell`]: euhedral_core::generics::SourceCell
pub struct Deferred<F> {
    timelines: Box<[BinaryHeap<ByKey<u64, F>>]>,
    deadlines: BinaryHeap<ByKey<Instant, F>>,
}

impl<F> fmt::Debug for Deferred<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let deferred: usize =
            self.timelines.iter().map(BinaryHeap::len).sum::<usize>() + self.deadlines.len();
        f.debug_struct("Deferred")
            .field("timelines", &self.timelines.len())
            .field("deferred", &deferred)
            .finish()
    }
}

impl<F> Deferred<F> {
    /// Builds a deferred container with `timelines` timeline heaps and one deadline heap.
    pub fn new(timelines: usize) -> Self {
        Self {
            timelines: (0..timelines).map(|_| BinaryHeap::new()).collect(),
            deadlines: BinaryHeap::new(),
        }
    }

    /// Number of timeline heaps held by this container.
    pub fn timelines(&self) -> usize {
        self.timelines.len()
    }

    /// Whether no frames are currently held in any timeline or deadline heap.
    pub fn is_empty(&self) -> bool {
        self.deadlines.is_empty() && self.timelines.iter().all(BinaryHeap::is_empty)
    }

    /// Holds `frame` in the heap `wait` names.
    ///
    /// Refuses an out-of-range [`Wait::Timeline`] index by returning `Err(frame)` untouched.
    pub fn defer(&mut self, frame: TypedFrame<F>, wait: Wait) -> Result<(), TypedFrame<F>> {
        match wait {
            Wait::Timeline { timeline, marker } => {
                let Some(heap) = self.timelines.get_mut(timeline) else {
                    return Err(frame);
                };
                heap.push(ByKey { key: marker, frame });
            }
            Wait::Until(at) => self.deadlines.push(ByKey { key: at, frame }),
        }
        Ok(())
    }

    /// Releases every held frame to `on_frame` without running or finalizing it.
    pub fn drain_all(&mut self, mut on_frame: impl FnMut(TypedFrame<F>)) {
        for ByKey { frame, .. } in self.timelines.iter_mut().flat_map(BinaryHeap::drain) {
            on_frame(frame);
        }
        for ByKey { frame, .. } in self.deadlines.drain() {
            on_frame(frame);
        }
    }
}

impl<F: Deferrable> Deferred<F> {
    /// Hands `out` the frames at the heap tops that are ready or killed, timelines first, until `limit` frames, or a
    /// top for which `stop` is true. When `sweep_killed` is true and a heap's top is live and not ready, sweeps any
    /// dead frames below it in that heap while honoring `limit` and `stop`. Reports how many, and whether `stop`
    /// ended the release.
    pub fn release(
        &mut self,
        now: Instant,
        limit: u64,
        sweep_killed: bool,
        mut stop: impl FnMut(&FrameBox) -> bool,
        mut out: impl FnMut(FrameBox),
    ) -> (u64, bool) {
        let mut total = 0;
        for heap in &mut self.timelines {
            let (released, stopped) =
                release_from(heap, now, limit - total, sweep_killed, &mut stop, &mut out);
            total += released;
            if stopped {
                return (total, true);
            }
        }
        let (released, stopped) = release_from(
            &mut self.deadlines,
            now,
            limit - total,
            sweep_killed,
            &mut stop,
            &mut out,
        );
        (total + released, stopped)
    }
}

/// Restores `entries` back into `heap` on return or unwind, reusing the backing buffer.
struct RestoreHeap<'a, K: Ord, F> {
    heap: &'a mut BinaryHeap<ByKey<K, F>>,
    entries: Vec<ByKey<K, F>>,
}

impl<K: Ord, F> Drop for RestoreHeap<'_, K, F> {
    fn drop(&mut self) {
        *self.heap = BinaryHeap::from(mem::take(&mut self.entries));
    }
}

#[cold]
#[inline(never)]
fn sweep_dead<K: Ord, F: Deferrable>(
    heap: &mut BinaryHeap<ByKey<K, F>>,
    limit: u64,
    stop: &mut impl FnMut(&FrameBox) -> bool,
    out: &mut impl FnMut(FrameBox),
) -> (u64, bool) {
    let mut guard = RestoreHeap {
        entries: mem::take(heap).into_vec(),
        heap,
    };
    let mut total = 0;
    let mut i = 0;
    while i < guard.entries.len() && total < limit {
        if guard.entries[i].frame.is_alive() {
            i += 1;
            continue;
        }
        if stop(guard.entries[i].frame.as_box()) {
            return (total, true);
        }
        let ByKey { frame, .. } = guard.entries.swap_remove(i);
        out(frame.into_box());
        total += 1;
    }
    (total, false)
}

fn release_from<K: Ord, F: Deferrable>(
    heap: &mut BinaryHeap<ByKey<K, F>>,
    now: Instant,
    limit: u64,
    sweep_killed: bool,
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
            if sweep_killed {
                let (swept, stopped) = sweep_dead(heap, limit - total, stop, out);
                return (total + swept, stopped);
            }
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
