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
