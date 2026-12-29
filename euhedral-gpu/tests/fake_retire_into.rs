//! `retire_into`: the continuation waits in a work pool until the device's callback marks its retirement arrived, or
//! the user's health check declares the device dead. No GPU, no wall clock.
#![allow(
    clippy::disallowed_types,
    reason = "test fixtures: the test thread locks its records"
)]
#![cfg(feature = "fake")]

use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use euhedral_core::frames::{Failure, FrameBox, FrameHeader};
use euhedral_core::generics::{
    AbstractExecutor as _, FrameSink, LatticeReceiver, LatticeSource, LatticeTerminal,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink as _, QueueIngestSink};
use euhedral_gpu::fake::{FakeFault, FakeGpu, FakeStream};
use euhedral_gpu::{
    Args, CompileOptions, Continuation, Gpu, GpuError, LaneEnqueue, Launch, Module, OnceFrame,
    POISONED_STATUS, RetireError, RetireNotify, RetirePool, RetirePoolSpec, RetireTicket, Stream,
    StreamOptions, open_shared_lanes, retire_into, retire_into_with,
};
use euhedral_graph::{ControlError, LaneControl, LaneId, LanePool, QueueId, Timeline};

mod common;
#[path = "common/inbox.rs"]
mod inbox;

use common::{Runner, health_check};
use inbox::sink_with_inbox;

type Seen = Arc<Mutex<Vec<(RetireTicket, Option<GpuError>)>>>;
type Pool<T = ()> = Arc<RetirePool<FakeStream, T>>;

fn gpu_with_fault() -> Arc<FakeGpu> {
    let gpu = FakeGpu::new();
    gpu.define("illegal", |_, _, _| Err(FakeFault::IllegalAddress));
    gpu
}

/// A continuation pool over the lanes `names` of `gpu`, with the user's health check as its readiness check, and a
/// runner behind every partition (the test thread is the worker).
fn rig<T: Send + 'static>(
    gpu: &Arc<FakeGpu>,
    names: &[&str],
) -> (Pool<T>, Arc<LanePool>, Vec<FakeStream>) {
    let (lanes, streams) = gpu.open_lanes(names, StreamOptions::default()).unwrap();
    let pool = pool_over(gpu, &lanes);
    (pool, lanes, streams)
}

fn pool_over<T: Send + 'static>(gpu: &Arc<FakeGpu>, lanes: &Arc<LanePool>) -> Pool<T> {
    pool_checked(gpu, lanes, Arc::new(AtomicBool::new(true)))
}

/// The pool, whose health check runs only while `armed` is set.
fn pool_checked<T: Send + 'static>(
    gpu: &Arc<FakeGpu>,
    lanes: &Arc<LanePool>,
    armed: Arc<AtomicBool>,
) -> Pool<T> {
    let check = health_check(gpu, lanes);
    let spec = RetirePoolSpec::new(lanes.clone()).with_readiness(move || {
        if armed.load(Ordering::Acquire) {
            check();
        }
    });
    let pool = RetirePool::<FakeStream, T>::unattached(spec).unwrap();
    pool.clone().add_downstream(Arc::new(Runner));
    pool
}

/// One round of requests: what a worker pool does when it visits the source.
fn pump<T: Send + 'static>(pool: &Pool<T>) {
    pool.request(u64::MAX);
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

/// A continuation that settles its ticket and records the outcome.
fn record<T: Send + 'static>(
    seen: &Seen,
) -> impl FnOnce(FakeStream, RetireTicket, &Pool<T>) + Send + 'static {
    let seen = seen.clone();
    move |mut stream, ticket, _pool| {
        let outcome = stream.confirm_retired(ticket);
        seen.lock().unwrap().push((ticket, outcome));
    }
}

/// The dead-letter queue, its inbox, the handle to it, and the reasons its handler saw.
type Letters = (
    Arc<QueueIngestSink>,
    Arc<inbox::Inbox>,
    DeadLetterHandle,
    Arc<Mutex<Vec<DeadLetterReason>>>,
);

/// A dead-letter handle whose handler records each reason and drops its letter, and the inbox the test thread works.
fn letters() -> Letters {
    let (queue, inbox) = sink_with_inbox();
    let reasons = Arc::new(Mutex::new(Vec::new()));
    let handle = DeadLetterHandle::new(queue.clone(), {
        let reasons = reasons.clone();
        move |frame, reason: DeadLetterReason| {
            reasons.lock().unwrap().push(reason);
            drop(frame);
        }
    });
    (queue, inbox, handle, reasons)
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
fn the_continuation_runs_once_on_a_worker_with_the_tickets_status() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let seen = Seen::default();
    retire_into(streams.remove(0), &pool, None, record(&seen)).unwrap();
    pump(&pool);
    assert!(
        seen.lock().unwrap().is_empty(),
        "the device has not reached it"
    );
    gpu.run_until_idle();
    assert!(seen.lock().unwrap().is_empty(), "the callback runs nothing");
    pump(&pool);
    pump(&pool);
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
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let mut stream = streams.remove(0);
    fault(&gpu, &mut stream);
    let seen = Seen::default();
    retire_into(stream, &pool, None, record(&seen)).unwrap();
    gpu.run_until_idle();
    pump(&pool);
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 1);
    assert!(!seen[0].0.ok() && seen[0].0.status() != POISONED_STATUS);
    assert!(matches!(seen[0].1, Some(GpuError::Poisoned(_))));
}

#[test]
fn a_poisoned_device_answers_at_once_with_the_poisoned_status() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let mut stream = streams.remove(0);
    fault(&gpu, &mut stream);
    gpu.run_until_idle();
    gpu.observe_fault();
    assert!(gpu.poisoned().is_some());
    let seen = Seen::default();
    retire_into(stream, &pool, None, record(&seen)).unwrap();
    pump(&pool);
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 1, "no device step was needed");
    assert_eq!(seen[0].0.status(), POISONED_STATUS);
    assert!(matches!(seen[0].1, Some(GpuError::Poisoned(_))));
}

#[test]
fn a_failed_arming_returns_the_stream_and_state() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let mut stream = streams.remove(0);
    fault(&gpu, &mut stream);
    gpu.run_until_idle();
    assert!(gpu.poisoned().is_none(), "the host has not seen the fault");
    let seen = Seen::default();
    let Err(error) = retire_into_with(stream, 41u32, &pool, None, {
        let record = record(&seen);
        move |stream, _, ticket, pool| record(stream, ticket, pool)
    }) else {
        panic!("arming on a faulted device succeeded")
    };
    assert!(
        matches!(error.error, GpuError::Poisoned(_)),
        "{:?}",
        error.error
    );
    assert_eq!(error.state, 41);
    pump(&pool);
    assert!(seen.lock().unwrap().is_empty());
}

#[test]
fn a_completed_pool_refuses_the_call_and_hands_back_the_stream_and_state() {
    let gpu = gpu_with_fault();
    let (pool, lanes, mut streams) = rig(&gpu, &["a"]);
    pool.complete();
    let seen = Seen::default();
    let Err(error) = retire_into_with(streams.remove(0), 41u32, &pool, None, {
        let record = record(&seen);
        move |stream, _, ticket, pool| record(stream, ticket, pool)
    }) else {
        panic!("a completed pool was accepted")
    };
    assert!(
        matches!(error.error, GpuError::Invalid(_)),
        "{:?}",
        error.error
    );
    assert_eq!(error.state, 41);
    gpu.run_until_idle();
    assert!(seen.lock().unwrap().is_empty(), "nothing was armed");
    // The refusal armed nothing: the next retirement of this stream is still number 0.
    let again = pool_over(&gpu, &lanes);
    retire_into(error.stream, &again, None, record(&seen)).unwrap();
    gpu.run_until_idle();
    pump(&again);
    assert_eq!(seen.lock().unwrap()[0].0.seq(), 0);
}

#[test]
fn a_gracefully_closing_pool_refuses_new_retirements_before_arming() {
    let gpu = gpu_with_fault();
    let (pool, lanes, mut streams) = rig::<u32>(&gpu, &["a", "b"]);
    let seen_a = Seen::default();
    retire_into_with(streams.remove(0), 7u32, &pool, None, {
        let record = record(&seen_a);
        move |stream, _, ticket, pool| record(stream, ticket, pool)
    })
    .unwrap();
    pool.complete_gracefully();
    assert!(pool.is_closing());
    assert!(!pool.is_complete());
    let seen_b = Seen::default();
    let Err(error) = retire_into_with(streams.remove(0), 41u32, &pool, None, {
        let record = record(&seen_b);
        move |stream, _, ticket, pool| record(stream, ticket, pool)
    }) else {
        panic!("a gracefully closing pool accepted a new retirement")
    };
    assert!(
        matches!(error.error, GpuError::Invalid(_)),
        "{:?}",
        error.error
    );
    assert_eq!(error.state, 41);
    gpu.run_until_idle();
    pump(&pool);
    assert_eq!(seen_a.lock().unwrap().len(), 1);
    assert!(
        pool.is_complete(),
        "draining the in-flight retirement completes the pool"
    );
    // Nothing was armed on stream b: its next retirement is still number 0.
    let again = pool_over::<()>(&gpu, &lanes);
    retire_into(error.stream, &again, None, record(&seen_b)).unwrap();
    gpu.run_until_idle();
    pump(&again);
    let seen_b = seen_b.lock().unwrap();
    assert_eq!(seen_b.len(), 1);
    assert_eq!(seen_b[0].0.seq(), 0);
}

#[test]
fn a_stream_of_another_lane_pool_is_refused_with_nothing_armed() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, _streams) = rig(&gpu, &["a"]);
    let (other_pool, _other_lanes, mut others) = rig(&gpu, &["b"]);
    let seen = Seen::default();
    let Err(error) = retire_into_with(others.remove(0), 41u32, &pool, None, {
        let record = record(&seen);
        move |stream, _, ticket, pool| record(stream, ticket, pool)
    }) else {
        panic!("a stream of another lane pool was accepted")
    };
    assert!(
        matches!(error.error, GpuError::Invalid(_)),
        "{:?}",
        error.error
    );
    assert_eq!(error.state, 41);
    gpu.run_until_idle();
    pump(&pool);
    assert!(seen.lock().unwrap().is_empty());
    // Nothing was armed on the stream: its own pool takes it as its first retirement.
    retire_into(error.stream, &other_pool, None, record(&seen)).unwrap();
    gpu.run_until_idle();
    pump(&other_pool);
    assert_eq!(seen.lock().unwrap()[0].0.seq(), 0);
}

#[test]
fn a_continuation_behind_a_faulted_lane_ends_failed_once_the_health_check_declares_the_device_dead()
{
    let gpu = gpu_with_fault();
    let (lanes, mut streams) = gpu
        .open_lanes(&["a", "b"], StreamOptions::default())
        .unwrap();
    let armed = Arc::new(AtomicBool::new(false));
    let pool = pool_checked(&gpu, &lanes, armed.clone());
    let mut b = streams.remove(1);
    let mut a = streams.remove(0);
    fault(&gpu, &mut a);
    let behind = a.mark().unwrap();
    // Lane b waits for lane a's marker, which the fault keeps from completing: its callback never fires.
    b.await_marker(behind).unwrap();
    let seen = Seen::default();
    retire_into(b, &pool, None, record(&seen)).unwrap();
    gpu.run_until_idle();
    pump(&pool);
    assert!(
        seen.lock().unwrap().is_empty(),
        "nothing answered the retirement"
    );
    // The user's health check looks at the device, finds the failure and declares it dead.
    assert!(!lanes.is_dead());
    armed.store(true, Ordering::Release);
    pump(&pool);
    pump(&pool);
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 1, "released once");
    assert_eq!(seen[0].0.status(), POISONED_STATUS);
    assert!(
        matches!(seen[0].1, Some(GpuError::Poisoned(_))),
        "{:?}",
        seen[0].1
    );
    assert!(lanes.is_dead());
}

#[test]
fn a_retirement_released_by_the_declaration_confirms_as_declared_dead() {
    let gpu = FakeGpu::new();
    let (pool, lanes, mut streams) = rig(&gpu, &["a"]);
    let seen = Seen::default();
    retire_into(streams.remove(0), &pool, None, record(&seen)).unwrap();
    // The device is never stepped: nothing answers, and nothing failed.
    pump(&pool);
    assert!(seen.lock().unwrap().is_empty());
    lanes.declare_dead();
    pump(&pool);
    let seen = seen.lock().unwrap();
    assert_eq!(seen.len(), 1);
    assert_eq!(seen[0].0.status(), POISONED_STATUS);
    assert_eq!(seen[0].1, Some(GpuError::DeclaredDead));
    assert!(gpu.poisoned().is_none(), "the device did not fail");
}

#[test]
fn a_shared_lane_confirms_a_declared_dead_release_as_failed() {
    let gpu = FakeGpu::new();
    let lanes = open_shared_lanes(&gpu, &[("a", StreamOptions::default())]).unwrap();
    let lane = lanes.pool.lane(LaneId(0)).unwrap();
    assert_eq!(
        lane.confirm_retired(POISONED_STATUS),
        Some(ControlError::Failed(GpuError::DeclaredDead.to_string()))
    );
    assert_eq!(lane.confirm_retired(0), None);
}

#[test]
fn a_continuation_that_never_ran_goes_to_the_dead_letter_handler_on_a_worker() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let (queue, inbox, handle, reasons) = letters();
    let seen = Seen::default();
    retire_into(streams.remove(0), &pool, Some(&handle), record(&seen)).unwrap();
    pool.complete();
    gpu.run_until_idle();
    drop(pool);
    assert!(
        reasons.lock().unwrap().is_empty(),
        "the drop runs no handler"
    );
    assert_eq!(queue.size(), 1);
    inbox::work(&queue, &inbox);
    assert_eq!(
        *reasons.lock().unwrap(),
        [DeadLetterReason::SourceCompleted]
    );
    assert!(
        seen.lock().unwrap().is_empty(),
        "the continuation did not run"
    );
}

/// What a dead-letter handler that opens its letter saw: a take, and a second take.
type State = (u32, Probe);
type Opened = (Option<(FakeStream, State)>, bool);

#[test]
fn a_handler_takes_the_stream_and_state_out_of_a_stranded_continuation() {
    takes_out_of_a_stranded_continuation(true);
}

#[test]
fn a_take_before_the_retirement_arrived_returns_the_stream_and_state_too() {
    takes_out_of_a_stranded_continuation(false);
}

/// `arrived`: the device ran the work before the pool dropped, so the retirement arrived; otherwise it did not.
fn takes_out_of_a_stranded_continuation(arrived: bool) {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let (queue, inbox) = sink_with_inbox();
    let opened: Arc<Mutex<Option<Opened>>> = Arc::default();
    let handle = DeadLetterHandle::new(queue.clone(), {
        let opened = opened.clone();
        move |mut letter, _reason| {
            let letter = letter
                .downcast_mut::<Continuation<FakeStream, State>>()
                .expect("a retire_into letter");
            let taken = letter.take();
            let again = letter.take().is_none();
            *opened.lock().unwrap() = Some((taken, again));
        }
    });
    let drops = Arc::new(AtomicUsize::new(0));
    let ran = Arc::new(AtomicUsize::new(0));
    retire_into_with(
        streams.remove(0),
        (41u32, Probe(drops.clone())),
        &pool,
        Some(&handle),
        {
            let ran = ran.clone();
            move |_, _, _, _| {
                ran.fetch_add(1, Ordering::Relaxed);
            }
        },
    )
    .unwrap();
    pool.complete();
    if arrived {
        gpu.run_until_idle();
    }
    drop(pool);
    assert_eq!(queue.size(), 1);
    inbox::work(&queue, &inbox);
    let (taken, again) = opened.lock().unwrap().take().expect("the handler ran");
    assert!(again, "a second take returns nothing");
    let (stream, (state, probe)) = taken.expect("the first take returns what the letter carried");
    assert_eq!(state, 41);
    assert_eq!(stream.lane(), LaneId(0), "the stream of the retirement");
    assert_eq!(
        drops.load(Ordering::Relaxed),
        0,
        "the emptied letter, dropped when the handler returned, destroyed nothing"
    );
    assert_eq!(queue.size(), 0, "and sent nothing to the queue");
    assert_eq!(ran.load(Ordering::Relaxed), 0);
    drop(probe);
    assert_eq!(drops.load(Ordering::Relaxed), 1);
}

/// Minimal test `Gpu`/`Stream` wrapper over `FakeStream` that fires a one-shot hook right after
/// `arm_retirement_notify` succeeds, deterministically simulating `RetirePool::complete` racing
/// between arming and enrollment.
#[derive(Debug)]
struct RacingGpu;

#[derive(Clone, Debug)]
struct StubKernel;
impl euhedral_gpu::Kernel for StubKernel {
    fn name(&self) -> &str {
        "stub"
    }
    fn id(&self) -> u64 {
        0
    }
}

#[derive(Debug)]
struct StubModule;
impl Module for StubModule {
    type Gpu = RacingGpu;
    fn from_source(_: &Arc<RacingGpu>, _: &str, _: &CompileOptions) -> Result<Self, GpuError> {
        unimplemented!()
    }
    fn from_image(_: &Arc<RacingGpu>, _: &[u8]) -> Result<Self, GpuError> {
        unimplemented!()
    }
    fn kernel(&self, _: &str) -> Result<StubKernel, GpuError> {
        unimplemented!()
    }
}

#[derive(Debug)]
struct StubEnqueue;
impl LaneEnqueue for StubEnqueue {
    type Kernel = StubKernel;
    unsafe fn launch(&mut self, _: &StubKernel, _: Launch, _: &Args) -> Result<(), GpuError> {
        unimplemented!()
    }
    unsafe fn copy_to_device(&mut self, _: u64, _: *const u8, _: usize) -> Result<(), GpuError> {
        unimplemented!()
    }
    unsafe fn copy_to_host(&mut self, _: *mut u8, _: u64, _: usize) -> Result<(), GpuError> {
        unimplemented!()
    }
    unsafe fn copy_on_device(&mut self, _: u64, _: u64, _: usize) -> Result<(), GpuError> {
        unimplemented!()
    }
    unsafe fn copy_pitched_on_device(
        &mut self,
        _: u64,
        _: usize,
        _: u64,
        _: usize,
        _: usize,
        _: usize,
    ) -> Result<(), GpuError> {
        unimplemented!()
    }
    unsafe fn memset(&mut self, _: u64, _: u8, _: usize) -> Result<(), GpuError> {
        unimplemented!()
    }
}
impl euhedral_gpu::LaneStream for StubEnqueue {
    type Raw = ();
    fn raw_stream(&self) -> Option<euhedral_gpu::RawStream<'_, ()>> {
        None
    }
}
impl euhedral_gpu::Enqueue for StubEnqueue {
    fn keep(&mut self, _: Box<dyn std::any::Any + Send>) {}
}

#[derive(Debug)]
struct StubSequence;
impl euhedral_gpu::Sequence for StubSequence {
    type Kernel = StubKernel;
    type Enqueue<'a> = StubEnqueue;
    fn submit(
        &mut self,
        _: usize,
        _: impl FnOnce(&mut StubEnqueue) -> Result<(), GpuError>,
    ) -> Result<(), GpuError> {
        unimplemented!()
    }
    fn order(&mut self, _: usize, _: usize) -> Result<(), GpuError> {
        unimplemented!()
    }
    fn library_stream_requested(&self) -> bool {
        false
    }
}

#[derive(Debug)]
struct StubGraph;
impl euhedral_gpu::Graph for StubGraph {
    type Gpu = RacingGpu;
    fn fingerprint(&self) -> euhedral_gpu::Fingerprint {
        unimplemented!()
    }
    fn launches(&self) -> usize {
        0
    }
    fn replay(&mut self, _: &mut RacingStream) -> Result<(), GpuError> {
        unimplemented!()
    }
    fn replay_on(
        &mut self,
        _: &StubLane,
        _: &[euhedral_graph::Marker],
        _: &mut euhedral_gpu::GraphHold,
    ) -> Result<(), GpuError> {
        unimplemented!()
    }
}

#[derive(Debug)]
struct StubLane;
impl Timeline for StubLane {
    fn id(&self) -> QueueId {
        unimplemented!()
    }
    fn completed(&self) -> u64 {
        0
    }
    fn name(&self) -> &str {
        "stub"
    }
}
impl LaneControl for StubLane {
    fn await_marker(&self, _: euhedral_graph::Marker) -> Result<(), ControlError> {
        unimplemented!()
    }
    fn notify_retired(&self, _: &Arc<euhedral_graph::RetireSlot>) -> Result<(), ControlError> {
        unimplemented!()
    }
    fn confirm_retired(&self, _: i32) -> Option<ControlError> {
        None
    }
}
impl euhedral_gpu::Lane for StubLane {
    type Gpu = RacingGpu;
    type Enqueue<'a> = StubEnqueue;
    type Held<'a> = StubEnqueue;
    fn lane(&self) -> LaneId {
        LaneId(0)
    }
    fn submit<R>(
        &self,
        _: impl FnOnce(&mut StubEnqueue) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        unimplemented!()
    }
    fn submit_marked_after<R>(
        &self,
        _: &[euhedral_graph::Marker],
        _: impl FnOnce(&mut StubEnqueue) -> Result<R, GpuError>,
    ) -> Result<(R, euhedral_graph::Marker), GpuError> {
        unimplemented!()
    }
    fn submit_held<R>(
        &self,
        _: &mut euhedral_gpu::GraphHold,
        _: impl FnOnce(&mut StubEnqueue) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        unimplemented!()
    }
    fn mark(&self) -> Result<euhedral_graph::Marker, GpuError> {
        unimplemented!()
    }
}

impl Gpu for RacingGpu {
    type Stream = RacingStream;
    type Module = StubModule;
    type Kernel = StubKernel;
    type Graph = StubGraph;
    type Sequence<'a> = StubSequence;
    fn open_lanes_at(
        self: &Arc<Self>,
        _: LaneId,
        _: &[&str],
        _: &[StreamOptions],
    ) -> Result<Vec<RacingStream>, GpuError> {
        unimplemented!()
    }
    fn attributes(&self) -> euhedral_gpu::DeviceAttributes {
        unimplemented!()
    }
    fn poisoned(&self) -> Option<GpuError> {
        None
    }
    fn record<F>(&self, _: &mut [&mut RacingStream], _: F) -> Result<StubGraph, GpuError>
    where
        F: FnOnce(&mut StubSequence) -> Result<(), GpuError>,
    {
        unimplemented!()
    }
    fn rerecord<F>(
        &self,
        _: &mut StubGraph,
        _: &mut [&mut RacingStream],
        _: F,
    ) -> Result<euhedral_gpu::Rerecorded, GpuError>
    where
        F: FnOnce(&mut StubSequence) -> Result<(), GpuError>,
    {
        unimplemented!()
    }
    fn record_on<F>(
        &self,
        _: &[&StubLane],
        _: &mut euhedral_gpu::GraphHold,
        _: F,
    ) -> Result<StubGraph, GpuError>
    where
        F: FnOnce(&mut StubSequence) -> Result<(), GpuError>,
    {
        unimplemented!()
    }
    fn rerecord_on<F>(
        &self,
        _: &mut StubGraph,
        _: &[&StubLane],
        _: &mut euhedral_gpu::GraphHold,
        _: F,
    ) -> Result<euhedral_gpu::Rerecorded, GpuError>
    where
        F: FnOnce(&mut StubSequence) -> Result<(), GpuError>,
    {
        unimplemented!()
    }
    fn fingerprint<F>(&self, _: usize, _: F) -> Result<euhedral_gpu::Fingerprint, GpuError>
    where
        F: FnOnce(&mut StubSequence) -> Result<(), GpuError>,
    {
        unimplemented!()
    }
    fn update<F>(&self, _: &mut StubGraph, _: F) -> Result<(), GpuError>
    where
        F: FnOnce(&mut StubSequence) -> Result<(), GpuError>,
    {
        unimplemented!()
    }
}

struct RacingStream {
    gpu: Arc<RacingGpu>,
    inner: FakeStream,
    on_arm: Mutex<Option<Box<dyn FnOnce() + Send>>>,
}

impl Stream for RacingStream {
    type Gpu = RacingGpu;
    type Enqueue<'a> = StubEnqueue;
    type Lane = StubLane;

    fn gpu(&self) -> &Arc<RacingGpu> {
        &self.gpu
    }
    fn lane(&self) -> LaneId {
        self.inner.lane()
    }
    fn id(&self) -> QueueId {
        self.inner.id()
    }
    fn queue(&self) -> Arc<dyn Timeline> {
        self.inner.queue()
    }
    fn shared(&self) -> Arc<StubLane> {
        Arc::new(StubLane)
    }
    fn submit<R>(
        &mut self,
        _: impl FnOnce(&mut StubEnqueue) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        unimplemented!()
    }
    fn mark(&mut self) -> Result<euhedral_graph::Marker, GpuError> {
        self.inner.mark()
    }
    fn await_marker(&mut self, marker: euhedral_graph::Marker) -> Result<(), GpuError> {
        self.inner.await_marker(marker)
    }
    fn arm_retirement_into(
        &mut self,
        slot: &Arc<euhedral_graph::RetireSlot>,
    ) -> Result<u64, GpuError> {
        self.inner.arm_retirement_into(slot)
    }
    fn arm_retirement_notify(&mut self, notify: Arc<dyn RetireNotify>) -> Result<u64, GpuError> {
        let seq = self.inner.arm_retirement_notify(notify)?;
        if let Some(hook) = self.on_arm.lock().unwrap().take() {
            hook();
        }
        Ok(seq)
    }
    fn confirm_retired(&mut self, ticket: RetireTicket) -> Option<GpuError> {
        self.inner.confirm_retired(ticket)
    }
}

/// A one-lane pool of states `T` whose `complete` lands after `retire_into` arms and before it enrolls.
fn racing_pool<T: Send + 'static>() -> (Arc<FakeGpu>, Arc<RetirePool<RacingStream, T>>, RacingStream)
{
    let gpu = gpu_with_fault();
    let (lanes, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    let pool = RetirePool::<RacingStream, T>::unattached(RetirePoolSpec::new(lanes)).unwrap();
    pool.clone().add_downstream(Arc::new(Runner));
    let completing = pool.clone();
    let stream = RacingStream {
        gpu: Arc::new(RacingGpu),
        inner: streams.remove(0),
        on_arm: Mutex::new(Some(Box::new(move || completing.complete()))),
    };
    (gpu, pool, stream)
}

#[test]
fn a_complete_that_lands_after_the_checks_sends_the_continuation_to_the_dead_letter_handler() {
    let (gpu, pool, stream) = racing_pool::<()>();
    let (queue, inbox, handle, reasons) = letters();
    let ran = Arc::new(AtomicUsize::new(0));
    let ran_clone = ran.clone();
    assert!(
        retire_into(stream, &pool, Some(&handle), move |_, _, _| {
            ran_clone.fetch_add(1, Ordering::Relaxed);
        })
        .is_ok()
    );
    assert!(pool.is_complete(), "the complete landed before enrollment");
    gpu.run_until_idle();
    assert_eq!(queue.size(), 1, "the refused continuation was given up");
    inbox::work(&queue, &inbox);
    assert_eq!(
        *reasons.lock().unwrap(),
        [DeadLetterReason::SourceCompleted]
    );
    assert_eq!(ran.load(Ordering::Relaxed), 0, "nothing ran");
}

#[test]
fn a_complete_that_lands_after_the_checks_drops_the_continuation_without_a_handler() {
    let (gpu, pool, stream) = racing_pool::<Probe>();
    let drops = Arc::new(AtomicUsize::new(0));
    let ran = Arc::new(AtomicUsize::new(0));
    let result = retire_into_with(stream, Probe(drops.clone()), &pool, None, {
        let ran = ran.clone();
        move |_, _, _, _| {
            ran.fetch_add(1, Ordering::Relaxed);
        }
    });
    assert!(result.is_ok());
    assert!(pool.is_complete());
    assert_eq!(
        drops.load(Ordering::Relaxed),
        1,
        "dropped with the refused offer"
    );
    gpu.run_until_idle();
    assert_eq!(ran.load(Ordering::Relaxed), 0);
}

#[test]
fn a_panic_during_arm_rolls_back_in_flight_so_graceful_close_still_completes() {
    let gpu = gpu_with_fault();
    let (lanes, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    let pool = RetirePool::<RacingStream, ()>::unattached(RetirePoolSpec::new(lanes)).unwrap();
    let stream = RacingStream {
        gpu: Arc::new(RacingGpu),
        inner: streams.remove(0),
        on_arm: Mutex::new(Some(Box::new(|| {
            panic!("simulated panic inside arm_retirement_notify")
        }))),
    };
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = retire_into(stream, &pool, None, |_, _, _| {});
    }));
    assert!(panicked.is_err());
    assert_eq!(
        pool.in_flight(),
        0,
        "in_flight must roll back when arm_retirement_notify panics"
    );
    let fired = Arc::new(AtomicUsize::new(0));
    let fired_clone = fired.clone();
    assert!(
        pool.on_complete(Box::new(move || {
            fired_clone.fetch_add(1, Ordering::SeqCst);
        }))
        .is_ok()
    );
    pool.complete_gracefully();
    assert!(pool.is_complete());
    assert_eq!(fired.load(Ordering::SeqCst), 1);
}

/// Arms one retirement with no handler; returns the counts of runs and state drops.
fn armed_without_handler(
    pool: &Pool<Probe>,
    stream: FakeStream,
) -> (Arc<AtomicUsize>, Arc<AtomicUsize>) {
    let drops = Arc::new(AtomicUsize::new(0));
    let ran = Arc::new(AtomicUsize::new(0));
    retire_into_with(stream, Probe(drops.clone()), pool, None, {
        let ran = ran.clone();
        move |_, _probe, _, _| {
            ran.fetch_add(1, Ordering::Relaxed);
        }
    })
    .unwrap();
    (ran, drops)
}

#[test]
fn a_stranded_continuation_whose_retirement_has_not_arrived_is_leaked_and_nothing_runs() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let (ran, drops) = armed_without_handler(&pool, streams.remove(0));
    pool.complete();
    drop(pool);
    assert_eq!(
        (ran.load(Ordering::Relaxed), drops.load(Ordering::Relaxed)),
        (0, 0),
        "the device may still use the stream and its state"
    );
}

#[test]
fn a_stranded_continuation_whose_retirement_arrived_is_dropped_once_and_nothing_runs() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let (ran, drops) = armed_without_handler(&pool, streams.remove(0));
    gpu.run_until_idle();
    pool.complete();
    assert_eq!(
        (ran.load(Ordering::Relaxed), drops.load(Ordering::Relaxed)),
        (0, 1),
        "the device was done: the complete dropped it unrun"
    );
    drop(pool);
    assert_eq!(drops.load(Ordering::Relaxed), 1);
}

#[test]
fn a_dead_letter_handler_that_drops_its_letter_is_called_once() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let (queue, inbox, handle, reasons) = letters();
    let drops = Arc::new(AtomicUsize::new(0));
    retire_into_with(
        streams.remove(0),
        Probe(drops.clone()),
        &pool,
        Some(&handle),
        |_, _probe, _, _| {},
    )
    .unwrap();
    pool.complete();
    drop(pool);
    inbox::work(&queue, &inbox);
    assert_eq!(reasons.lock().unwrap().len(), 1);
    assert_eq!(
        drops.load(Ordering::Relaxed),
        1,
        "the letter's drop dropped the state"
    );
    inbox::work(&queue, &inbox);
    assert_eq!(queue.size(), 0, "the dropped letter sent nothing again");
    assert_eq!(reasons.lock().unwrap().len(), 1);
}

/// Arms the next retirement of the chain from inside the continuation, with the pool it is given.
fn rearm(stream: FakeStream, pool: &Pool, handle: Option<DeadLetterHandle>, ran: Arc<AtomicUsize>) {
    let next = handle.clone();
    retire_into(
        stream,
        pool,
        handle.as_ref(),
        move |stream, _ticket, pool| {
            ran.fetch_add(1, Ordering::Relaxed);
            rearm(stream, pool, next, ran.clone());
        },
    )
    .unwrap_or_else(|RetireError { error, .. }| panic!("{error}"));
}

#[test]
fn a_rearming_chain_whose_pool_is_forced_complete_reaches_the_dead_letter_handler() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let (queue, inbox, handle, reasons) = letters();
    let ran = Arc::new(AtomicUsize::new(0));
    rearm(streams.remove(0), &pool, Some(handle), ran.clone());
    gpu.run_until_idle();
    pump(&pool);
    assert_eq!(
        ran.load(Ordering::Relaxed),
        1,
        "the first retirement continued"
    );
    pool.complete();
    gpu.run_until_idle();
    pump(&pool);
    assert_eq!(
        ran.load(Ordering::Relaxed),
        1,
        "a completed pool runs nothing more"
    );
    let weak = Arc::downgrade(&pool);
    drop(pool);
    assert!(
        weak.upgrade().is_none(),
        "the chain's closure holds no strong reference to the pool"
    );
    inbox::work(&queue, &inbox);
    assert_eq!(
        *reasons.lock().unwrap(),
        [DeadLetterReason::SourceCompleted]
    );
}

#[test]
fn a_stranded_continuation_is_leaked_when_the_dead_letter_queue_completed_first() {
    let gpu = gpu_with_fault();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a"]);
    let letters = Arc::new(QueueIngestSink::new());
    let handle = DeadLetterHandle::new(letters.clone(), |_, _| {});
    let drops = Arc::new(AtomicUsize::new(0));
    retire_into_with(
        streams.remove(0),
        Probe(drops.clone()),
        &pool,
        Some(&handle),
        |_, _probe, _, _| {},
    )
    .unwrap();
    letters.complete();
    pool.complete();
    gpu.run_until_idle();
    drop(pool);
    assert_eq!(letters.size(), 0);
    assert_eq!(
        drops.load(Ordering::Relaxed),
        0,
        "the state was leaked, not dropped"
    );
}

fn once_calls() -> (Arc<AtomicUsize>, Arc<AtomicUsize>) {
    (Arc::default(), Arc::default())
}

fn once_record(
    ran: &Arc<AtomicUsize>,
    not_ran: &Arc<AtomicUsize>,
) -> impl FnOnce(bool) + Send + 'static {
    let (ran, not_ran) = (ran.clone(), not_ran.clone());
    move |did_run| {
        let count = if did_run { &ran } else { &not_ran };
        count.fetch_add(1, Ordering::Relaxed);
    }
}

struct Refuser;

impl FrameSink for Refuser {
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        Err(frame)
    }
}

#[test]
fn a_once_frame_refused_by_a_boundary_calls_nothing_even_when_the_caller_drops_it() {
    let (ran, not_ran) = once_calls();
    let refused = Refuser
        .offer(OnceFrame::new(1, once_record(&ran, &not_ran)).into_box())
        .expect_err("the boundary refuses");
    assert_eq!(
        (ran.load(Ordering::Relaxed), not_ran.load(Ordering::Relaxed)),
        (0, 0)
    );
    drop(refused);
    assert_eq!(
        (ran.load(Ordering::Relaxed), not_ran.load(Ordering::Relaxed)),
        (0, 0)
    );
}

#[test]
fn a_killed_once_frame_is_called_with_false_once_when_an_executor_finishes_it() {
    let (ran, not_ran) = once_calls();
    let switch = Arc::new(AtomicBool::new(false));
    let header = FrameHeader::with_kill_switch(1, Some(switch));
    let mut frame = OnceFrame::with_header(header, once_record(&ran, &not_ran));
    frame.kill();
    DefaultExecutor::new().run(frame.into_box());
    assert_eq!(
        (ran.load(Ordering::Relaxed), not_ran.load(Ordering::Relaxed)),
        (0, 1)
    );
}

/// Runs each frame the pool pushes, as a worker would, and records its routing hash.
#[derive(Default)]
struct Routes(Mutex<Vec<u64>>);

impl Routes {
    fn hashes(&self) -> Vec<u64> {
        self.0.lock().unwrap().clone()
    }
}

impl LatticeTerminal for Routes {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Routes {
    fn push(&self, frame: FrameBox) {
        let header = frame.header();
        assert_ne!(
            header.routing_hash(),
            header.id_hash(),
            "a continuation is unordered"
        );
        self.0.lock().unwrap().push(header.routing_hash());
        DefaultExecutor::new().run(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// A pool over the lanes `names` whose pushed frames go to a [`Routes`] receiver.
fn routed(gpu: &Arc<FakeGpu>, names: &[&str]) -> (Pool, Arc<Routes>, Vec<FakeStream>) {
    let (lanes, streams) = gpu.open_lanes(names, StreamOptions::default()).unwrap();
    let pool = RetirePool::<FakeStream>::unattached(RetirePoolSpec::new(lanes)).unwrap();
    let routes = Arc::new(Routes::default());
    pool.clone().add_downstream(routes.clone());
    (pool, routes, streams)
}

/// A continuation that returns its stream to `kept` instead of dropping it.
fn hand_back(
    kept: &Arc<Mutex<Option<FakeStream>>>,
) -> impl FnOnce(FakeStream, RetireTicket, &Pool) + Send + 'static {
    let kept = kept.clone();
    move |stream, _ticket, _pool| *kept.lock().unwrap() = Some(stream)
}

#[test]
fn continuations_of_two_streams_carry_different_routing_hashes() {
    let gpu = FakeGpu::new();
    let (pool, routes, mut streams) = routed(&gpu, &["a", "b"]);
    let kept = Arc::new(Mutex::new(None));
    let second = streams.remove(1);
    retire_into(streams.remove(0), &pool, None, hand_back(&kept)).unwrap();
    retire_into(second, &pool, None, hand_back(&kept)).unwrap();
    gpu.run_until_idle();
    pump(&pool);
    let hashes = routes.hashes();
    assert_eq!(hashes.len(), 2, "both retirements reach the worker");
    assert_ne!(
        hashes[0], hashes[1],
        "independent streams must spread across workers"
    );
}

#[test]
fn consecutive_continuations_of_one_stream_carry_different_routing_hashes() {
    let gpu = FakeGpu::new();
    let (pool, routes, mut streams) = routed(&gpu, &["a"]);
    let kept = Arc::new(Mutex::new(None));
    retire_into(streams.remove(0), &pool, None, hand_back(&kept)).unwrap();
    gpu.run_until_idle();
    pump(&pool);
    let stream = kept
        .lock()
        .unwrap()
        .take()
        .expect("the first continuation returned its stream");
    retire_into(stream, &pool, None, hand_back(&kept)).unwrap();
    gpu.run_until_idle();
    pump(&pool);
    let hashes = routes.hashes();
    assert_eq!(hashes.len(), 2, "both retirements reach the worker");
    assert_ne!(
        hashes[0], hashes[1],
        "a stream's successive retirements must spread across workers"
    );
}

#[test]
fn dead_letters_of_stranded_continuations_stay_ordered() {
    let gpu = FakeGpu::new();
    let (pool, _lanes, mut streams) = rig(&gpu, &["a", "b"]);
    let (queue, inbox) = sink_with_inbox();
    let ordered = Arc::new(Mutex::new(Vec::new()));
    let handle = DeadLetterHandle::new(queue.clone(), {
        let ordered = ordered.clone();
        move |frame, _reason: DeadLetterReason| {
            ordered.lock().unwrap().push(frame.header().is_ordered());
            drop(frame);
        }
    });
    let seen = Seen::default();
    retire_into(streams.remove(0), &pool, Some(&handle), record(&seen)).unwrap();
    retire_into(streams.remove(0), &pool, Some(&handle), record(&seen)).unwrap();
    pool.complete();
    gpu.run_until_idle();
    drop(pool);
    assert_eq!(queue.size(), 2, "both stranded continuations are letters");
    inbox::work(&queue, &inbox);
    assert_eq!(
        *ordered.lock().unwrap(),
        [true, true],
        "a dead letter keeps the ordered routing of the continuations it was made from"
    );
}
