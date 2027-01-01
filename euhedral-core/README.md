# euhedral-core

The RustEE runtime: frames, the lattice that runs them, and the sources that feed it. See [`../wiki/using/frames-and-lattice.md`](../wiki/using/frames-and-lattice.md) for application usage and contracts, and [`../wiki/internals/crates/euhedral-core/INDEX.md`](../wiki/internals/crates/euhedral-core/INDEX.md) for this crate's implementation internals.

See the [proof overview](PROOFS.md) for verification scope and the
[proof index](proofs/README.md) for guarantees by topic.

## How work moves

A **frame** is a unit of work, like a kernel. A **`LatticeSource`** is a programmable stream of
frames: the lattice's workers pull frames from it or request them. Frames chain into a graph through
their **lifecycle events**: a frame's `do_finally` can hand the next frame to a source. The
**lattice** runs one worker on each effective core, keeps ordered frames in order, and lets idle workers take unordered work.

## Modules

| Module | Main types |
|---|---|
| [`frames`](src/frames/mod.rs) | `Frame`, `FrameHeader`, `FrameError`; stock frames: `RunnableFrame`, `OnceFrame` (calls an `FnOnce(bool)` at most once: `true` when it ran, `false` when canceled via `cancel` or skipped by an executor because it was killed; nothing on any other end without running), `CallbackFrame`, `ArrayFrame`, `CollectionFrame`, `DummyFrame`, `BenchmarkFrame`; stepped frames: `StepFrame`, `Stepper`, `NextStep`; typed pipelines: `PipelineFrame`, `PipelineBuilder`, `Outcome`, `Status`. |
| [`generics`](src/generics/mod.rs) | `LatticeSource`, `LatticeReceiver`, `LatticeTerminal` and `LatticeInterceptor` connect producers and consumers. `FramePusher<T>` accepts every frame of type `T` passed to it. `FrameSink` can refuse a frame. `SourceCell` and `SourceGuard` coordinate access. `DownstreamSlot` holds a receiver. `DrainCount` and `RetireOutcome` support graceful drain. `KeySlot` holds a reusable key. `KeyPacing` spaces out empty polls and reports invalid windows through `KeyPacingError`. `CloneableObject` and `AbstractExecutor` support cloning and execution. |
| [`ingest`](src/ingest/mod.rs) | Ready-made `LatticeSource`s behind the `IngestSink` trait: `QueueIngestSink` (`DEFAULT_CHUNK`), `ArrayIngestSink`, `PipelineRunner` (with `PipelineControl`, `AdmissionClosed`, and `PartitionAdmissionError`); `SingleUseSource`; and `DeadLetterHandle` (with `DeadLetterReason`, `give_up`). |
| [`control_plane`](src/control_plane/mod.rs) | `ControlPlaneLattice` (with `LatticeError`, `UtilizationSource`), `ControlPlaneShard`, `ControlPlaneFragment`, `ControlPlaneCache`, `CacheDirectory`, `PlacementPicker`, `Countdown`, `DecisionTree`, `BodyCost`, `BodyCostView`, `ExecutionPath`, `participation`, and `locality_allows`. |
| [`config`](src/config/mod.rs) | `LatticeConfig`, `FragmentConfig`, `CacheConfig`, `IdlePolicy` with `DeepIdlePolicy`, `FixedTiming`, and `IdleTimingFunction` (`TimingProvider`, `TimingModel`), `CloneConfig`, `CloneLivenessRegistry`. |
| [`flow_control`](src/flow_control/mod.rs) | `RoutingPolicy`; `LatticeEdge` (with `for_node`) and `LatticeNode`; `LatticeVertex` (with `Router`); `UpstreamRegistry`, `UpstreamHandle`, `UpstreamQueue`, `Claim`, `ClaimKey`, `ThreadQueueHandle`, `ViewHandle`; `LatticeHotSource`, `LatticeHotReceiver`. |
| [`impls`](src/impls/mod.rs) | `BaseCloneableObject`, `DefaultExecutor`, and frame pooling: `FrameManager`, `FrameFactory` (including `with_origin`), `Recycler`. |
| [`metrics`](src/metrics/mod.rs) | `time_execute` (times an executor's `execute` call); `MeterSource`, `MetricsConfig`, `ExecutionMetrics`, `CacheMetrics`, `PublishedFlow`, `ServiceTimeSink`; `MetricsRegistry` (`register`, `remove`, `snapshot`) and its `MetricsSnapshot` of `Meter`s (`MeterValue`: gauge, counter, summary, flow); `Histogram` and `HistogramSnapshot`; `FlowStats`; the metric names (`metric_name`, `DEFAULT_PREFIX`, the `*_SUFFIX` constants, `CORE_TAG`, `CPU_TAG`). |
| [`utils`](src/utils/mod.rs) | `math`, `random`, `spin_wait`, `StopWatch`, `TaskPool`, `AverageFlow`, `FlowRecorder`, `FlowContext`, `calibration`. |

## Key concepts

### Frames and their lifecycle

A frame implements [`Frame`](src/frames/mod.rs): a `FrameHeader` and usually `execute`. A frame is
owned by whoever holds its `Box`, so it needs no locking and is never touched by two threads at once.

The default `AbstractExecutor` methods skip execution and call `do_finally` when
a frame's kill switch is set. For a live frame, they call `execute`, then
`do_finally` on success or `FrameError::Cancelled`. Other errors and caught
execution panics go to `do_finally_with_error`. An override supplies its own behavior.

The finalizer takes the frame by value and decides where it goes next. By default it calls `recycle`, which returns a pooled frame to its
`FrameManager` and drops any other frame. A finalizer that hands a follow-up frame to a source is
how frames chain into a graph.

An executor can attach to an ingest source without a lattice.
This example runs a batch on the calling thread.

```rust
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::CloneableObject;
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{ArrayIngestSink, IngestSink};
use std::sync::{Arc, Mutex};

struct Square {
    value: u64,
    results: Arc<Mutex<Vec<u64>>>,
}

impl Frame for Square {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.value *= self.value;
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.results.lock().unwrap().push(frame.value);
    }
}

let results = Arc::new(Mutex::new(Vec::new()));
let sink = ArrayIngestSink::new((1..=3).map(|value| {
    FrameBox::new(FrameHeader::new(7), Square { value, results: results.clone() })
}));
Arc::new(DefaultExecutor::new()).input(sink.delegate());
assert_eq!(*results.lock().unwrap(), [1, 4, 9]);
assert!(sink.is_complete());
```

### Ordered and unordered frames, routing policy

Every header has an **id hash** and a **routing hash**. A new header's routing hash is its id hash,
which makes the frame **ordered**. Ordered frames with one routing hash run one at a time, in the order they were offered, on one CPU; no other worker takes them. `randomize_hash(seed)` mixes a seed into the routing hash, which makes the frame unordered, so
frames spread over the cores and idle workers may take them. `reset_hash` makes it ordered again.

The **routing policy** says how close to its **origin** (the `CpuInfo` it was made on) a frame must
run: `Anywhere` (the default), `SocketLocal` or `CacheLocal`. The policy and the ordered flag are
both binding: a frame runs only where both allow. A frame without an origin goes anywhere.

```rust
use euhedral_core::flow_control::RoutingPolicy;
use euhedral_core::frames::FrameHeader;
use euhedral_hardware_utils::topology::Topology;

// Ordered: frames sharing an id hash keep their order.
let ordered = FrameHeader::new(42);
assert!(ordered.is_ordered());

// Unordered: a seed spreads the frames out.
let mut unordered = FrameHeader::new(42);
unordered.randomize_hash(1);
assert!(!unordered.is_ordered());

// Bound to the core of CPU 0 (its SMT threads), wherever it was made.
let mut pinned = FrameHeader::new(42);
pinned.randomize_hash(2);
pinned.set_origin(Topology::system().cpu_info(0).copied());
pinned.set_routing_policy(RoutingPolicy::CacheLocal);
```

`CacheLocal` keeps a frame on its origin's physical core (an SMT sibling may take unordered frames). `SocketLocal` keeps it on the origin's socket. If that core or socket is inactive, the frame runs elsewhere. See the [changelog](../CHANGELOG.md) for the exact rules.

### Build and start a lattice, attach an ingest sink

A `ControlPlaneLattice` is built from a `LatticeConfig`: a name, the CPUs it may use
(`allowed_cpus`), startup and shutdown timeouts, and the `CloneableObject` it clones onto every
effective core. It
starts on its first `add_upstream` (or `start`), then follows the CPUs the machine allows.

```rust,no_run
use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, RunnableFrame};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

let mut config = LatticeConfig::with_executor(DefaultExecutor::new());
config.name = "example".into();
let lattice = ControlPlaneLattice::new(config).unwrap();

let sink = QueueIngestSink::new();
lattice.add_upstream(sink.delegate()).unwrap(); // starts the lattice

let done = Arc::new(AtomicU64::new(0));
for id in 0..1000 {
    let counter = done.clone();
    let mut frame = RunnableFrame::new(id, Arc::new(move || {
        counter.fetch_add(1, Ordering::Relaxed);
    }));
    frame.header_mut().randomize_hash(id + 1); // unordered: any worker may run it
    assert!(sink.offer(frame.into_box()).is_ok());
}
while done.load(Ordering::Relaxed) < 1000 {
    std::thread::sleep(Duration::from_millis(1));
}
sink.complete_gracefully(); // completes once the lattice has drained the queue
lattice.close_gracefully(Duration::from_secs(10)).wait();
```

`close()` and `close_gracefully(bound)` stop ingest and return a `CloseHandle` at once, from any
thread, a lattice worker included. `close()` is instant and best effort: it waits for nothing,
queued frames are dropped with no lifecycle call, and a worker still inside a frame finishes that
call on its own (it may run a frame it had already taken). `close_gracefully(bound)` first waits
up to `bound` for the lattice to drain, then closes the same way; `bound` is the only deadline.
Sources still attached are not completed. `handle.wait()` blocks until the shutdown has finished
(an `update` must not call it) and `handle.is_finished()` asks without blocking; the handle is
`Clone`, `Send` and `Sync`. Dropping the lattice starts a hard close unless one is running, and
does not wait.

The ingest sinks, all ready-made `LatticeSource`s:

- **`QueueIngestSink`**: a partitioned queue any thread offers frames to (`offer`, `offer_seeded`,
  `offer_to`); frames of one partition are delivered in order. An out-of-range `offer_to`
  returns the original frame. A pull stops only the partition whose front matches the stop
  predicate and can continue in other partitions. `complete_gracefully` completes the sink once
  the lattice has drained it. `complete` leaves queued frames in place and clears public demand.
  A handoff that passed its completion check can finish. `clear` drops queued frames plainly.
- **`ArrayIngestSink`**: a fixed batch, delivered in order, complete once its last frame is taken.
- **`SingleUseSource`**: one frame.
- **`PipelineRunner`**: runs typed `PipelineFrame` chains (below). `run_on` and `submit_on`
  return the original input through `PartitionAdmissionError::InvalidPartition` for an
  out-of-range partition or `PartitionAdmissionError::AdmissionClosed` if admission has closed.
- **`DeadLetterHandle` and `give_up`**: `DeadLetterHandle` offers alive frames a component could not deliver (its owner dropped or
  completed with frames still held) to a `QueueIngestSink` you built, so a handler runs on them on a
  worker. `DeadLetterHandle::new(sink, handler)` is cloneable; `send(frame, reason)` drops a frame that is not alive, or that arrives
  after the sink completed, plainly. The handler owns the frame it is given: it re-offers it to a
  sink or drops it. No lifecycle method is called on a dead-lettered frame. `give_up(frame, dead_letters, reason)` is the thread-safe helper for cleanup and `Drop` paths: it sends an alive frame to an optional `DeadLetterHandle`, or drops it plainly without finalizing it while catching any panic from `Drop`.

`LatticeHotSource` is a simpler source its owner pushes into by hand, without waiting for demand. Its hooks are `Fn + Send + Sync`. A complete hot source stays complete: `add_downstream` on it tells the new receiver `SourceComplete` through `on_error` and changes nothing.

### Graphs: frames chained through lifecycle events

A frame's finalizer may offer a follow-up frame to a sink, so each step is scheduled on its own:

```rust,no_run
use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use std::sync::Arc;
use std::sync::mpsc::{Sender, channel};

struct Step {
    value: u64,
    remaining: u32,
    sink: Arc<QueueIngestSink>,
    done: Sender<u64>,
}

impl Frame for Step {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.value += 1;
        Ok(())
    }

    fn do_finally(mut frame: TypedFrame<Self>) {
        if frame.remaining == 0 {
            let _ = frame.done.send(frame.value);
            return;
        }
        // Hand this frame on as the next step; it keeps its id hash, so the chain stays ordered.
        frame.remaining -= 1;
        let sink = frame.sink.clone();
        let _ = sink.offer(frame.into_box());
    }
}

let lattice = ControlPlaneLattice::new(LatticeConfig::default()).unwrap();
let sink = Arc::new(QueueIngestSink::new());
lattice.add_upstream(sink.delegate()).unwrap();
let (done, results) = channel();
for chain in 0..4 {
    let step = FrameBox::new(
        FrameHeader::new(chain),
        Step { value: 0, remaining: 9, sink: sink.clone(), done: done.clone() },
    );
    assert!(sink.offer(step).is_ok());
}
let finished: Vec<u64> = results.iter().take(4).collect();
assert_eq!(finished, [10; 4]);
sink.complete_gracefully();
lattice.close().wait();
```

`PipelineRunner` packages this pattern for typed stages. A `fan_out` stage may run in parallel
across chains; a `fan_in` stage keeps the chain's id hash and stays ordered with the other chains
of its pipeline:

```rust,no_run
use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{PipelineFrame, Status};
use euhedral_core::ingest::{IngestSink, PipelineRunner};

let lattice = ControlPlaneLattice::new(LatticeConfig::default()).unwrap();
let builder = PipelineFrame::<u32>::builder()
    .fan_out(|value| value * 2)
    .fan_in(|value| format!("result={value}"));
let mut runner = PipelineRunner::new(&builder, |text: String| println!("{text}"), false);
lattice.add_upstream(runner.delegate()).unwrap();

let Ok(outcome) = runner.submit(21) else { panic!("admission closed") };
let outcome = loop {
    if let Some(outcome) = outcome.take() {
        break outcome;
    }
    std::thread::sleep(std::time::Duration::from_millis(1));
};
assert_eq!(outcome.status(), Status::Success);
runner.complete_gracefully();
lattice.close().wait();
```

### Greedy mode and poll mode

- **Greedy mode** (the default) is for short frames. A frame that blocks holds up the frames queued behind it.
- **Poll mode** (`FragmentConfig::polls()`) is for slow or blocking work. Idle workers can take the unordered frames behind a blocked one. Ordered frames still run in order.

In RustEE, **drain** means: stop accepting work and finish what is in flight (`set_drain_mode`, `is_drained`).

A process can run one lattice of each kind, each on its own CPUs. The idle and park timings are
tunable. The default `IdlePolicy` is adaptive. `IdlePolicy::fixed` always
parks for the same time; use it for loops that need predictable timing. `IdlePolicy::with_deep_idle`
configures an optional `DeepIdlePolicy` to trade wake latency for lower idle CPU and power usage
after sustained empty cycles: `DeepIdlePolicy::Disabled` (the default), `DeepIdlePolicy::Timed { after, park }`
(every worker parks for `park` on each empty cycle after `after`), or `DeepIdlePolicy::ExternalWake { after }`
(non-primary workers park indefinitely after `after` while the primary worker stays on the normal
idle policy). Call `ControlPlaneLattice::wake`, `ControlPlaneShard::wake`, or
`UpstreamRegistry::wake_workers` (all thread safe and lock-free) to wake parked workers from any
thread, including from inside a running frame.

```rust
use euhedral_core::config::{FragmentConfig, IdlePolicy, LatticeConfig};
use euhedral_core::impls::{BaseCloneableObject, DefaultExecutor};
use std::num::NonZeroU64;
use std::sync::Arc;
use std::time::Duration;

// A lattice for blocking work: poll mode, a fixed 15 us idle park, on CPUs 2 and 3.
let fragment = FragmentConfig::default()
    .with_max_batch_size(NonZeroU64::new(FragmentConfig::POLL_MODE_MAX_BATCH).unwrap())
    .with_idle_policy(
        IdlePolicy::fixed(Duration::from_micros(15), IdlePolicy::DEFAULT_CONTENTION_HALF_LIFE)
            .unwrap(),
    );
assert!(fragment.polls());
let mut config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(fragment, DefaultExecutor::new())));
config.name = "blocking".into();
config.allowed_cpus = [2, 3].into_iter().collect();
```

`CacheConfig` sets each cache's memory budget (70% of the core's L1 and L2 by default), partition count (8), whether work stealing is on, a cap on pooled chunks (`with_max_pooled_chunks`, default none), and `with_ring_walk_reset_threshold` (default 4).

### Metrics

With a `MetricsRegistry` in the fragment config (or `LatticeConfig::with_metrics`), each worker
and each cache registers its meters, tagged with its `core` and `cpu`, named after a prefix
(`euhedral` by default). Each worker has its own meters (`HistogramSnapshot::merge` combines them).

| Name | Kind | What |
|---|---|---|
| `.execution.serviceTime` | summary, ns | how long each frame's `execute` took to return (not `do_finally`) |
| `.execution.serviceTime.flow` | flow, ns | the smoothed mean `execute` time |
| `.execution.throughput` | summary, frames/s | the rate of frames run, per batch |
| `.execution.throughput.flow` | flow, frames/s | the smoothed rate of frames run |
| `.execution.inProgress` | gauge | 1 while the worker runs frames, else 0 |
| `.execution.frames` | counter | frames the worker has run |
| `.cache.backlog` | gauge, frames | frames queued in the cache |

There is no `latency` meter: `.execution.serviceTime` is `execute` only, not the time from ingest to a CPU. An executor that overrides `AbstractExecutor::run` wraps its `execute` call in `metrics::time_execute` to be timed. Summaries give means and percentiles (`HistogramSnapshot::since` for a window). Without a registry nothing is recorded.

```rust,no_run
use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::metrics::MetricsRegistry;

let registry = MetricsRegistry::new();
let lattice = ControlPlaneLattice::new(LatticeConfig::with_metrics("app", registry.clone())).unwrap();
// ... add upstreams and run frames ...
let snapshot = lattice.metrics().unwrap(); // the same as registry.snapshot()
for meter in snapshot.service_time_summaries() {
    let service_time = meter.summary().unwrap();
    println!("core {} cpu {}: mean {:.0} ns, p99 {:?} ns", meter.core, meter.cpu,
        service_time.mean(), service_time.percentile(0.99));
}
let frames: u64 = snapshot.frames_counters().filter_map(|meter| meter.counter()).sum();
println!("{frames} frames run");
lattice.close().wait();
```

## Build and test

```sh
mise exec -- cargo test -p euhedral-core
```

Some tests need particular hardware and pass without checking anything when the host lacks it:

- the SMT and poll-mode tests need a core with two CPUs this process may run on (an SMT core);
- the `CacheLocal` lattice test needs two whole cores the process may run on.

Run them on an SMT machine with no CPU restrictions to exercise everything. In this README, the
three examples that start no lattice run as doctests; the four that start one are compiled only (`no_run`).

Two measurements are `#[ignore]`d tests; run them in release:

```sh
mise exec -- cargo test --release -p euhedral-core --lib -- --ignored --nocapture metrics_
```
