use crate::control_plane::locality_allows;
use crate::frames::{Failure, FrameBox};
use std::any::Any;
use std::sync::Arc;

/// Inline stop predicate for [`PullBuffer`], avoiding `&mut dyn FnMut` indirect calls per frame.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StopFilter {
    check_ordered: bool,
    locality: Option<(usize, usize)>,
}

impl StopFilter {
    /// Never stops a pull.
    #[inline]
    pub const fn none() -> Self {
        Self {
            check_ordered: false,
            locality: None,
        }
    }

    /// Stops before the first ordered frame or the first frame whose routing policy keeps it off
    /// `(core, socket)`.
    #[inline]
    pub const fn unordered_for(core: usize, socket: usize) -> Self {
        Self {
            check_ordered: true,
            locality: Some((core, socket)),
        }
    }

    /// Whether `frame` matches this stop filter.
    #[inline]
    pub fn matches(&self, frame: &FrameBox) -> bool {
        if self.check_ordered && frame.header().is_ordered() {
            return true;
        }
        if let Some(here) = self.locality {
            return !locality_allows(frame, here, None);
        }
        false
    }
}

/// Reusable batch buffer and inline stop filter passed to [`LatticeSource::pull_batch`].
pub struct PullBuffer<'a> {
    frames: &'a mut Vec<FrameBox>,
    cap: usize,
    stop: StopFilter,
    stopped: bool,
}

impl<'a> PullBuffer<'a> {
    /// Wraps `frames` with a maximum batch length of `cap` and inline `stop` predicate.
    #[inline]
    pub fn new(frames: &'a mut Vec<FrameBox>, cap: usize, stop: StopFilter) -> Self {
        Self {
            frames,
            cap,
            stop,
            stopped: false,
        }
    }

    /// Evaluates the stop predicate on `frame` and records when a match stopped the pull.
    #[inline]
    pub fn should_stop(&mut self, frame: &FrameBox) -> bool {
        if self.stop.matches(frame) {
            self.stopped = true;
            true
        } else {
            false
        }
    }

    /// Returns the inline stop filter.
    #[inline]
    pub const fn stop_filter(&self) -> StopFilter {
        self.stop
    }

    /// Marks that a pull stopped at a frame matching the stop filter.
    #[inline]
    pub fn mark_stopped(&mut self) {
        self.stopped = true;
    }

    /// Whether any frame checked by [`should_stop`](Self::should_stop) matched.
    #[inline]
    pub const fn was_stopped(&self) -> bool {
        self.stopped
    }

    /// Resets the stopped flag before pulling from another handle.
    #[inline]
    pub fn reset_stopped(&mut self) {
        self.stopped = false;
    }

    /// How many more frames fit in this buffer before reaching its cap.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.cap.saturating_sub(self.frames.len())
    }

    /// Whether the buffer has reached its cap.
    #[inline]
    pub fn is_full(&self) -> bool {
        self.frames.len() >= self.cap
    }

    /// Appends `frame` to the batch buffer.
    #[inline]
    pub fn push(&mut self, frame: FrameBox) {
        self.frames.push(frame);
    }

    /// Number of frames currently buffered.
    #[inline]
    pub fn len(&self) -> usize {
        self.frames.len()
    }

    /// Whether no frames are buffered.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.frames.is_empty()
    }

    /// Borrows the buffered frames.
    #[inline]
    pub fn frames(&self) -> &[FrameBox] {
        self.frames
    }

    /// Mutably borrows the underlying frame vector.
    #[inline]
    pub fn frames_mut(&mut self) -> &mut Vec<FrameBox> {
        self.frames
    }
}

/// The bottom of a chain of lattices: something that attaches to a source.
pub trait LatticeTerminal: Send + Sync {
    /// Called when `upstream` attaches this terminal.
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>);
}

/// Where frames flow to.
pub trait LatticeReceiver: LatticeTerminal {
    /// Takes ownership of a frame the source pushes.
    fn push(&self, frame: FrameBox);

    /// The source has finished and will push nothing more.
    fn on_complete(&self);

    /// The source failed.
    fn on_error(&self, error: Failure);

    /// Runs `action` when no `pull` or `request` of the source this receiver serves is in progress,
    /// without waiting: at once if none is, otherwise on the worker that holds the source, after
    /// that worker has let it go. Actions run one at a time, in the order they were handed over,
    /// each exactly once.
    ///
    /// This is the lattice's own hand-off, for state that belongs to the source's attachment (the
    /// interceptor releasing the source it holds). A source's lifecycle calls do not use it: they set
    /// atomic state, and the source applies that state in its next `request` or `pull`. The default
    /// runs `action` at once: a receiver that is no lattice has the caller as the source's only
    /// driver.
    fn serialize(&self, action: Box<dyn FnOnce() + Send>) {
        action();
    }

    /// Internal fast-dispatch hook returning an erased `Arc` of a built-in receiver type.
    /// External implementations inherit the default `None` and dispatch through
    /// `dyn LatticeReceiver`.
    #[doc(hidden)]
    fn fast_receiver_erased(&self) -> Option<Box<dyn Any>> {
        None
    }
}

/// Where frames come from.
///
/// **`request` and `pull` do no heavy or high-frequency work.** They run at every visit of a worker. They assemble
/// frames, hand them out and push them, and a small continuation may run there: pop a ready frame, read a counter that
/// says whether work is due. Anything heavy (looking at a device or the operating system, finishing copies, a lock and
/// a system call, detaching sinks), or that would recur at the rate of the visits (querying every operation that waits),
/// is a frame's work, because a worker can only measure how long work takes when the frame comes back through its
/// executor, and that is how it sizes its batches and decides to idle or take part. A source with such work owns a *key frame* ([`KeySlot`](super::KeySlot)):
/// `request` pushes it to the downstream when the work is due and it is home, a worker runs its `execute`, and
/// its `recycle` sends it home. **No `push` is reachable from `pull`**: a `pull` runs on a worker that has entered
/// from a pull, and the downstream's push is for a `request`. A `pull` does not hand the key to its `consumer` either:
/// the pulling worker would run it through its executor while the source's handle is held, and the work behind a key is
/// long, so nothing else could take ready work from the source meanwhile. So a key leaves only through `request`'s push.
/// The key is a control frame, not part of the demand. A key that polls blind is
/// paced ([`KeyPacing`](super::KeyPacing)): it is not pushed at every visit while nothing ends. A worker takes a
/// handle as productive only if its last service issued frames: a request that issued none (the key was not due) shows
/// the handle empty, as a pull that finds none does, and a request that pushed the key shows it productive for that one
/// service, so a worker that sees only keys at their pacing parks between them.
///
/// **Only the lattice's workers call `request` and `pull`.** Work that comes from outside (a submitter, a completion
/// poller, another runtime) is offered into a queue the source owns, an MPSC the source's `pull` and `request` take
/// from on the workers' own visits, and the outside thread returns at once: it never calls `request` or `pull` to get
/// its work admitted. A call from outside is not served by anything that is waiting for it: it can find the source
/// held by a worker's `pull`, which pushes nothing and serves nothing, and then waits for the lattice's next `request`
/// of that source. (A test or a caller with no lattice may stand in for the worker, and drive a source by hand.)
pub trait LatticeSource: Send + Sync {
    /// Attaches the receiver this source pushes to. A source that tells the receiver about itself
    /// does so through [`LatticeTerminal::add_upstream`], passing this `Arc`.
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>);

    /// Hands up to `demand` frames straight to `consumer`, without pushing, and reports how many.
    ///
    /// The demand is not accumulated like [`request`](Self::request)'s, and no frame is made to meet
    /// it. The pull stops before the first frame for which `stop` is true, leaving that frame in the
    /// source.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64;

    /// Pulls up to `max` frames directly into `out` (capped by `out.remaining()`), stopping before
    /// the first frame matching `out`'s stop filter, and returns how many frames were pushed.
    ///
    /// The default delegates to [`pull`](Self::pull).
    #[inline]
    fn pull_batch(&self, out: &mut PullBuffer<'_>, max: u64) -> u64 {
        let limit = max.min(out.remaining() as u64);
        if limit == 0 {
            return 0;
        }
        let stop = out.stop;
        let mut stopped = false;
        let pulled = self.pull(
            &mut |frame| out.frames.push(frame),
            &mut |frame| {
                let matched = stop.matches(frame);
                stopped |= matched;
                matched
            },
            limit,
        );
        if stopped {
            out.stopped = true;
        }
        pulled
    }

    /// Signals demand for `demand` more frames; `u64::MAX` means unbounded and `0` asks for nothing.
    /// The source may push during this call or later from another thread. Each push is a separate
    /// admission that uses whatever routing is live when that push begins: returning from `request`
    /// reserves nothing for frames pushed later. A source that pushes only later, from another thread, shows no issued
    /// frame at any request, so a worker reads its handle as empty each time (its frames still run from the caches;
    /// only the worker's participation changes).
    ///
    /// Only a worker calls it (see the trait's documentation). A `request` made while a `pull` of the same source holds
    /// it (from the pull's consumer, or from a caller that is not a worker) banks its demand and is not served by that pull: a pull pushes nothing, not even as it lets go. The source
    /// serves it at the lattice's next `request` of that source, which comes when a worker's whole cycle processed
    /// nothing (its cache included), and `request` returns nothing, so a caller cannot tell it was refused. Frames
    /// the source already holds are handed out by the pulls meanwhile.
    fn request(&self, demand: u64);

    /// Finishes the source.
    fn complete(&self);

    fn is_complete(&self) -> bool;

    /// Internal fast-dispatch hook returning an erased `Arc` of a built-in source type.
    /// External implementations inherit the default `None` and dispatch through
    /// `dyn LatticeSource`.
    #[doc(hidden)]
    fn fast_source_erased(&self) -> Option<Box<dyn Any>> {
        None
    }
}

/// A stage that frames flow through, between a source and a receiver.
pub trait LatticeInterceptor: LatticeSource + LatticeReceiver {
    /// Called when `upstream` is chained in front of this interceptor. The default ignores it.
    fn add_upstream_interceptor(&self, upstream: Arc<dyn LatticeInterceptor>) {
        let _ = upstream;
    }

    /// Chains `downstream` behind this interceptor. The default ignores it.
    fn add_downstream_interceptor(self: Arc<Self>, downstream: Arc<dyn LatticeInterceptor>) {
        let _ = downstream;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frames::{BenchmarkFrame, FrameError};
    use std::collections::VecDeque;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

    /// Pushes queued frames as demand arrives, and serves pulls from the same queue.
    #[derive(Default)]
    struct QueueSource {
        frames: Mutex<VecDeque<FrameBox>>,
        downstream: Mutex<Option<Arc<dyn LatticeReceiver>>>,
        demand: AtomicU64,
        complete: AtomicBool,
    }

    impl QueueSource {
        fn with(ids: &[u64]) -> Arc<Self> {
            let frames = ids
                .iter()
                .map(|&id| BenchmarkFrame::new(id, None).into_box())
                .collect();
            Arc::new(Self {
                frames: Mutex::new(frames),
                ..Self::default()
            })
        }

        fn deliver(&self) {
            let Some(downstream) = self.downstream.lock().unwrap().clone() else {
                return;
            };
            while self.demand.load(Ordering::Acquire) > 0 {
                let Some(frame) = self.frames.lock().unwrap().pop_front() else {
                    return;
                };
                self.demand.fetch_sub(1, Ordering::AcqRel);
                downstream.push(frame);
            }
        }
    }

    impl LatticeSource for QueueSource {
        fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
            *self.downstream.lock().unwrap() = Some(downstream.clone());
            downstream.add_upstream(self);
        }

        fn pull(
            &self,
            consumer: &mut dyn FnMut(FrameBox),
            stop: &mut dyn FnMut(&FrameBox) -> bool,
            demand: u64,
        ) -> u64 {
            let mut frames = self.frames.lock().unwrap();
            let mut pulled = 0;
            while pulled < demand {
                match frames.front() {
                    Some(frame) if !stop(frame) => {
                        consumer(frames.pop_front().unwrap());
                        pulled += 1;
                    }
                    _ => break,
                }
            }
            pulled
        }

        fn request(&self, demand: u64) {
            if self.is_complete() || demand == 0 {
                return;
            }
            self.demand
                .try_update(Ordering::AcqRel, Ordering::Acquire, |current| {
                    Some(current.saturating_add(demand))
                })
                .unwrap();
            self.deliver();
        }

        fn complete(&self) {
            if !self.complete.swap(true, Ordering::AcqRel)
                && let Some(downstream) = self.downstream.lock().unwrap().take()
            {
                downstream.on_complete();
            }
        }

        fn is_complete(&self) -> bool {
            self.complete.load(Ordering::Acquire)
        }
    }

    /// Records what it receives, and requests `initial` frames when attached.
    #[derive(Default)]
    struct Recorder {
        initial: u64,
        received: Mutex<Vec<u64>>,
        errors: Mutex<Vec<String>>,
        completed: AtomicBool,
        upstream: Mutex<Option<Arc<dyn LatticeSource>>>,
    }

    impl LatticeTerminal for Recorder {
        fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
            *self.upstream.lock().unwrap() = Some(upstream.clone());
            upstream.request(self.initial);
        }
    }

    impl LatticeReceiver for Recorder {
        fn push(&self, frame: FrameBox) {
            self.received.lock().unwrap().push(frame.header().id_hash());
        }

        fn on_complete(&self) {
            self.completed.store(true, Ordering::Release);
        }

        fn on_error(&self, error: Failure) {
            self.errors.lock().unwrap().push(error.to_string());
        }
    }

    /// Forwards frames from its upstream to its downstream, doubling their id hash.
    #[derive(Default)]
    struct Doubler {
        downstream: Mutex<Option<Arc<dyn LatticeReceiver>>>,
        upstream: Mutex<Option<Arc<dyn LatticeSource>>>,
        chained_upstreams: AtomicU64,
    }

    impl LatticeTerminal for Doubler {
        fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
            *self.upstream.lock().unwrap() = Some(upstream);
        }
    }

    impl LatticeReceiver for Doubler {
        fn push(&self, frame: FrameBox) {
            let doubled = BenchmarkFrame::new(frame.header().id_hash() * 2, None).into_box();
            if let Some(downstream) = self.downstream.lock().unwrap().as_ref() {
                downstream.push(doubled);
            }
        }

        fn on_complete(&self) {
            if let Some(downstream) = self.downstream.lock().unwrap().as_ref() {
                downstream.on_complete();
            }
        }

        fn on_error(&self, error: Failure) {
            if let Some(downstream) = self.downstream.lock().unwrap().as_ref() {
                downstream.on_error(error);
            }
        }
    }

    impl LatticeSource for Doubler {
        fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
            *self.downstream.lock().unwrap() = Some(downstream.clone());
            downstream.add_upstream(self);
        }

        fn pull(
            &self,
            consumer: &mut dyn FnMut(FrameBox),
            stop: &mut dyn FnMut(&FrameBox) -> bool,
            demand: u64,
        ) -> u64 {
            let upstream = self.upstream.lock().unwrap().clone();
            upstream.map_or(0, |upstream| upstream.pull(consumer, stop, demand))
        }

        fn request(&self, demand: u64) {
            let upstream = self.upstream.lock().unwrap().clone();
            if let Some(upstream) = upstream {
                upstream.request(demand);
            }
        }

        fn complete(&self) {}

        fn is_complete(&self) -> bool {
            false
        }
    }

    impl LatticeInterceptor for Doubler {
        fn add_upstream_interceptor(&self, _upstream: Arc<dyn LatticeInterceptor>) {
            self.chained_upstreams.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// An interceptor relying on the default chaining hooks.
    struct Passive;

    impl LatticeTerminal for Passive {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for Passive {
        fn push(&self, _frame: FrameBox) {}
        fn on_complete(&self) {}
        fn on_error(&self, _error: Failure) {}
    }

    impl LatticeSource for Passive {
        fn add_downstream(self: Arc<Self>, _downstream: Arc<dyn LatticeReceiver>) {}
        fn pull(
            &self,
            _consumer: &mut dyn FnMut(FrameBox),
            _stop: &mut dyn FnMut(&FrameBox) -> bool,
            _demand: u64,
        ) -> u64 {
            0
        }
        fn request(&self, _demand: u64) {}
        fn complete(&self) {}
        fn is_complete(&self) -> bool {
            true
        }
    }

    impl LatticeInterceptor for Passive {}

    #[test]
    fn a_source_attaches_itself_and_pushes_on_demand() {
        let source = QueueSource::with(&[1, 2, 3]);
        let recorder = Arc::new(Recorder {
            initial: 2,
            ..Recorder::default()
        });
        source.clone().add_downstream(recorder.clone());

        assert!(recorder.upstream.lock().unwrap().is_some());
        assert_eq!(*recorder.received.lock().unwrap(), [1, 2]);
        source.request(u64::MAX);
        assert_eq!(*recorder.received.lock().unwrap(), [1, 2, 3]);
    }

    #[test]
    fn pull_stops_before_the_first_frame_matching_the_stop_condition() {
        let source = QueueSource::with(&[1, 2, 3, 4]);
        let mut pulled = Vec::new();
        let count = source.pull(
            &mut |frame| pulled.push(frame.header().id_hash()),
            &mut |frame| frame.header().id_hash() == 3,
            10,
        );
        assert_eq!(count, 2);
        assert_eq!(pulled, [1, 2]);

        let count = source.pull(
            &mut |frame| pulled.push(frame.header().id_hash()),
            &mut |_| false,
            1,
        );
        assert_eq!(count, 1, "the stopping frame stayed in the source");
        assert_eq!(pulled, [1, 2, 3]);
    }

    #[test]
    fn completion_reaches_the_receiver_once() {
        let source = QueueSource::with(&[]);
        let recorder = Arc::new(Recorder::default());
        source.clone().add_downstream(recorder.clone());
        source.complete();
        source.complete();
        assert!(source.is_complete());
        assert!(recorder.completed.load(Ordering::Acquire));
    }

    #[test]
    fn an_interceptor_sits_between_a_source_and_a_receiver() {
        let source = QueueSource::with(&[1, 2, 3]);
        let doubler = Arc::new(Doubler::default());
        let recorder = Arc::new(Recorder {
            initial: u64::MAX,
            ..Recorder::default()
        });

        let as_source: Arc<dyn LatticeSource> = doubler.clone();
        source.clone().add_downstream(doubler.clone());
        as_source.add_downstream(recorder.clone());
        assert_eq!(*recorder.received.lock().unwrap(), [2, 4, 6]);

        doubler.on_error(FrameError::failed("upstream broke").into());
        assert_eq!(
            *recorder.errors.lock().unwrap(),
            ["frame failed: upstream broke"]
        );
    }

    #[test]
    fn interceptors_chain_through_the_interceptor_hooks() {
        let first = Arc::new(Doubler::default());
        let second = Arc::new(Doubler::default());
        second.add_upstream_interceptor(first.clone());
        assert_eq!(second.chained_upstreams.load(Ordering::Relaxed), 1);

        let passive = Arc::new(Passive);
        passive.add_upstream_interceptor(first.clone());
        passive.clone().add_downstream_interceptor(second);
        let as_receiver: Arc<dyn LatticeReceiver> = passive;
        as_receiver.push(BenchmarkFrame::new(1, None).into_box());
    }

    #[test]
    fn pull_batch_default_delegates_to_pull_and_respects_cap_and_stop_filter() {
        let mut f1 = BenchmarkFrame::new(1, None);
        f1.header_mut().randomize_hash(11);
        let mut f2 = BenchmarkFrame::new(2, None);
        f2.header_mut().randomize_hash(22);
        let f3_ordered = BenchmarkFrame::new(3, None); // ordered by default
        let mut f4 = BenchmarkFrame::new(4, None);
        f4.header_mut().randomize_hash(44);

        let source = Arc::new(QueueSource {
            frames: Mutex::new(VecDeque::from([
                f1.into_box(),
                f2.into_box(),
                f3_ordered.into_box(),
                f4.into_box(),
            ])),
            ..QueueSource::default()
        });

        // Zero demand is a no-op.
        let mut batch = Vec::with_capacity(4);
        let mut buf = PullBuffer::new(&mut batch, 4, StopFilter::none());
        assert_eq!(source.pull_batch(&mut buf, 0), 0);
        assert!(buf.is_empty());

        // Cap limits pulled frames even when max is larger.
        let mut buf = PullBuffer::new(&mut batch, 1, StopFilter::unordered_for(0, 0));
        assert_eq!(source.pull_batch(&mut buf, 10), 1);
        assert!(!buf.was_stopped());
        assert_eq!(batch.len(), 1);
        assert_eq!(batch[0].header().id_hash(), 1);

        // StopFilter::unordered_for stops before the ordered frame and leaves it in the source.
        batch.clear();
        let mut buf = PullBuffer::new(&mut batch, 4, StopFilter::unordered_for(0, 0));
        assert_eq!(source.pull_batch(&mut buf, 10), 1);
        assert!(buf.was_stopped());
        assert_eq!(batch.len(), 1);
        assert_eq!(batch[0].header().id_hash(), 2);

        // StopFilter::none drains the remaining ordered and unordered frames.
        batch.clear();
        let mut buf = PullBuffer::new(&mut batch, 4, StopFilter::none());
        assert_eq!(source.pull_batch(&mut buf, 10), 2);
        assert!(!buf.was_stopped());
        assert_eq!(batch[0].header().id_hash(), 3);
        assert_eq!(batch[1].header().id_hash(), 4);
    }
}
