//! A sink with a receiver behind it, and the test thread as its worker.

#![allow(dead_code, reason = "each test binary uses part of the fixtures")]

use std::sync::{Arc, Mutex};

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use euhedral_graph::{Deferrable, WorkPool};

/// The receiver behind a sink: the frames a request delivers wait here for the worker.
#[derive(Default)]
pub struct Inbox(Mutex<Vec<FrameBox>>);

impl LatticeTerminal for Inbox {
    fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Inbox {
    fn push(&self, frame: FrameBox) {
        self.0.lock().unwrap().push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _: Failure) {}
}

/// A sink whose requests deliver to the returned inbox.
pub fn sink_with_inbox() -> (Arc<QueueIngestSink>, Arc<Inbox>) {
    let sink = Arc::new(QueueIngestSink::new());
    let inbox = Arc::new(Inbox::default());
    sink.delegate().add_downstream(inbox.clone());
    (sink, inbox)
}

/// A request of the sink: what it holds is delivered to the inbox.
pub fn deliver(sink: &QueueIngestSink) {
    sink.delegate().request(u64::MAX);
}

/// The worker runs the frames the inbox holds.
pub fn run_delivered(inbox: &Inbox) {
    let frames = std::mem::take(&mut *inbox.0.lock().unwrap());
    for frame in frames {
        DefaultExecutor::new().run(frame);
    }
}

/// One worker round: a request, then the frames it delivered, run.
pub fn work(sink: &QueueIngestSink, inbox: &Inbox) {
    deliver(sink);
    run_delivered(inbox);
}

/// Delivers every source of `pool` to a new inbox: the test thread is the pool's worker.
pub fn pool_inbox<D: 'static, F: Deferrable>(pool: &WorkPool<D, F>) -> Arc<Inbox> {
    let inbox = Arc::new(Inbox::default());
    for source in pool.sources() {
        source.clone().add_downstream(inbox.clone());
    }
    inbox
}

/// One worker round over a pool: a request of every source, then the frames they delivered, run.
pub fn pool_work<D: 'static, F: Deferrable>(pool: &WorkPool<D, F>, inbox: &Inbox) {
    for source in pool.sources() {
        source.request(u64::MAX);
    }
    run_delivered(inbox);
}
