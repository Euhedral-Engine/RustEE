//! `retire_into`: the device's retirement offers the continuation to the caller's sink. No GPU, no wall clock.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its records"
)]
#![cfg(feature = "fake")]

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use euhedral_core::frames::{Failure, FrameBox, RunnableFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink, QueueIngestSink};
use euhedral_gpu::fake::{FakeFault, FakeGpu, FakeStream};
use euhedral_gpu::{
    Args, CompileOptions, Gpu, GpuError, LaneEnqueue, Launch, Module, POISONED_STATUS,
    RetireTicket, Stream, StreamOptions, retire_into, retire_into_with,
};

type Seen = Arc<Mutex<Vec<(RetireTicket, Option<GpuError>)>>>;

fn gpu_with_fault() -> Arc<FakeGpu> {
    let gpu = FakeGpu::new();
    gpu.define("illegal", |_, _, _| Err(FakeFault::IllegalAddress));
    gpu
}

fn stream(gpu: &Arc<FakeGpu>) -> FakeStream {
    let (_pool, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    streams.remove(0)
}

fn fault(gpu: &Arc<FakeGpu>, stream: &mut FakeStream) {
    let module =
        euhedral_gpu::fake::FakeModule::from_source(gpu, "// fake", &CompileOptions::default())
            .unwrap();
    let bad = module.kernel("illegal").unwrap();
    stream
        .submit(|q| {
            // SAFETY: the fake kernel touches no memory.
            unsafe { q.launch(&bad, Launch::linear(1, 1), &Args::new()) }
        })
        .unwrap();
}

/// The receiver behind a sink: the frames a request delivers wait here for a worker.
#[derive(Default)]
struct Collect(Mutex<Vec<FrameBox>>);

impl LatticeTerminal for Collect {
    fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Collect {
    fn push(&self, frame: FrameBox) {
        self.0.lock().unwrap().push(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _: Failure) {}
}

/// A sink with a receiver attached.
fn sink_with_receiver() -> (Arc<QueueIngestSink>, Arc<Collect>) {
    let sink = Arc::new(QueueIngestSink::new());
    let collect = Arc::new(Collect::default());
    sink.delegate().add_downstream(collect.clone());
    (sink, collect)
}

/// Runs every frame the sink holds, as a worker would: one request, then what it delivered.
fn run_all(sink: &Arc<QueueIngestSink>, collect: &Collect) {
    sink.delegate().request(u64::MAX);
    let frames = std::mem::take(&mut *collect.0.lock().unwrap());
    for frame in frames {
        DefaultExecutor::new().run(frame);
    }
}

/// A continuation that settles its ticket and records the outcome.
fn record(
    seen: &Seen,
) -> impl FnOnce(FakeStream, RetireTicket) -> euhedral_core::frames::FrameBox + Send + 'static {
    let seen = seen.clone();
    move |mut stream, ticket| {
        let outcome = stream.confirm_retired(ticket);
        seen.lock().unwrap().push((ticket, outcome));
        RunnableFrame::new(1, Arc::new(|| {})).into_box()
    }
}

#[test]
fn the_continuation_reaches_the_sink_once_with_the_tickets_status() {
    let gpu = gpu_with_fault();
    let (sink, collect) = sink_with_receiver();
    let seen = Seen::default();
    retire_into(stream(&gpu), &sink, None, record(&seen)).unwrap();
    assert_eq!(sink.size(), 0, "the device has not reached it");
    gpu.run_until_idle();
    assert_eq!(sink.size(), 1);
    assert!(seen.lock().unwrap().is_empty(), "the callback runs nothing");
    run_all(&sink, &collect);
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 1);
    assert_eq!(
        (seen[0].0.seq(), seen[0].0.status(), &seen[0].1),
        (0, 0, &None)
    );
}

#[test]
fn a_fault_status_arrives_as_such() {
    let gpu = gpu_with_fault();
    let mut stream = stream(&gpu);
    fault(&gpu, &mut stream);
    let (sink, collect) = sink_with_receiver();
    let seen = Seen::default();
    retire_into(stream, &sink, None, record(&seen)).unwrap();
    gpu.run_until_idle();
    run_all(&sink, &collect);
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 1);
    assert!(!seen[0].0.ok() && seen[0].0.status() != POISONED_STATUS);
    assert!(matches!(seen[0].1, Some(GpuError::Poisoned(_))));
}

#[test]
fn a_poisoned_device_answers_at_once_with_the_poisoned_status() {
    let gpu = gpu_with_fault();
    let mut stream = stream(&gpu);
    fault(&gpu, &mut stream);
    gpu.run_until_idle();
    gpu.observe_fault();
    assert!(gpu.poisoned().is_some());
    let (sink, collect) = sink_with_receiver();
    let seen = Seen::default();
    retire_into(stream, &sink, None, record(&seen)).unwrap();
    assert_eq!(sink.size(), 1, "no device step was needed");
    run_all(&sink, &collect);
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 1);
    assert_eq!(seen[0].0.status(), POISONED_STATUS);
    assert!(matches!(seen[0].1, Some(GpuError::Poisoned(_))));
}

#[test]
fn a_stream_with_a_ticket_outstanding_comes_back_with_nothing_armed() {
    let gpu = gpu_with_fault();
    let mut stream = stream(&gpu);
    stream.arm_retirement().unwrap();
    let sink = Arc::new(QueueIngestSink::new());
    let seen = Seen::default();
    let Err(error) = retire_into_with(stream, 41u32, &sink, None, {
        let record = record(&seen);
        move |stream, _, ticket| record(stream, ticket)
    }) else {
        panic!("a stream with a ticket outstanding was accepted")
    };
    assert!(
        matches!(error.error, GpuError::Invalid(_)),
        "{:?}",
        error.error
    );
    assert_eq!(error.state, 41);
    let mut stream = error.stream;
    gpu.run_until_idle();
    assert_eq!(sink.size(), 0, "nothing was armed");
    assert!(
        stream.poll_retired().is_some(),
        "the earlier ticket is still its own"
    );
}

#[test]
fn a_failed_arming_returns_the_stream_and_state() {
    let gpu = gpu_with_fault();
    let mut stream = stream(&gpu);
    fault(&gpu, &mut stream);
    gpu.run_until_idle();
    assert!(gpu.poisoned().is_none(), "the host has not seen the fault");
    let sink = Arc::new(QueueIngestSink::new());
    let seen = Seen::default();
    let Err(error) = retire_into_with(stream, 41u32, &sink, None, {
        let record = record(&seen);
        move |stream, _, ticket| record(stream, ticket)
    }) else {
        panic!("arming on a faulted device succeeded")
    };
    assert!(
        matches!(error.error, GpuError::Poisoned(_)),
        "{:?}",
        error.error
    );
    assert_eq!(error.state, 41);
    assert_eq!(sink.size(), 0);
}

/// Counts how often it is dropped.
#[derive(Debug)]
struct Probe(Arc<AtomicUsize>);

impl Drop for Probe {
    fn drop(&mut self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn a_refused_continuation_goes_to_the_dead_letter_handler_on_a_worker() {
    let gpu = gpu_with_fault();
    let sink = Arc::new(QueueIngestSink::new());
    sink.complete();
    let (letters, collect) = sink_with_receiver();
    let reasons = Arc::new(Mutex::new(Vec::new()));
    let handle = DeadLetterHandle::new(letters.clone(), {
        let reasons = reasons.clone();
        move |frame, reason: DeadLetterReason| {
            reasons.lock().unwrap().push(reason);
            drop(frame);
        }
    });
    let seen = Seen::default();
    retire_into(stream(&gpu), &sink, Some(&handle), record(&seen)).unwrap();
    gpu.run_until_idle();
    assert!(
        reasons.lock().unwrap().is_empty(),
        "the callback runs no handler"
    );
    assert_eq!(letters.size(), 1);
    run_all(&letters, &collect);
    assert_eq!(
        *reasons.lock().unwrap(),
        [DeadLetterReason::SourceCompleted]
    );
    assert!(
        seen.lock().unwrap().is_empty(),
        "the continuation did not run"
    );
}

#[test]
fn a_refused_continuation_without_a_handler_is_stranded_and_nothing_runs() {
    let gpu = gpu_with_fault();
    let sink = Arc::new(QueueIngestSink::new());
    sink.complete();
    let drops = Arc::new(AtomicUsize::new(0));
    let ran = Arc::new(AtomicUsize::new(0));
    let probe = Probe(drops.clone());
    retire_into_with(stream(&gpu), probe, &sink, None, {
        let ran = ran.clone();
        move |_, _probe, _| {
            ran.fetch_add(1, Ordering::Relaxed);
            RunnableFrame::new(1, Arc::new(|| {})).into_box()
        }
    })
    .unwrap();
    gpu.run_until_idle();
    assert_eq!(
        (ran.load(Ordering::Relaxed), drops.load(Ordering::Relaxed)),
        (0, 0)
    );
}
