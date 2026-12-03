# euhedral-graph

No-wait dataflow on the RustEE lattice: completions, in-order release, joins,
device lanes and per-item stage graphs. Its dataflow has no waits by design (a stage graph's tagged locks, below,
are the exception) and nothing in it owns a thread. See [`../wiki/using/dataflow/INDEX.md`](../wiki/using/dataflow/INDEX.md) for application usage and contracts, and [`../wiki/internals/crates/euhedral-graph/INDEX.md`](../wiki/internals/crates/euhedral-graph/INDEX.md) for this crate's implementation internals.

Asynchronous I/O (`AsyncIo`) is in [`euhedral-io`](../euhedral-io/README.md).

**Where it sits.** It depends on [`euhedral-core`](../euhedral-core), on
[`euhedral-data-structures`](../euhedral-data-structures), on
[`euhedral-hardware-utils`](../euhedral-hardware-utils), on
[`euhedral-hashing`](../euhedral-hashing) and, on Linux and Android, on `libc`.
`euhedral-memory` and `euhedral-gpu` build on it, and so do applications. It adds
`LatticeSource`s that the lattice's own polls drive, and plain structures that frame callbacks run,
so it needs no thread of its own. It does not re-export `euhedral-core`: import `Frame`,
`LatticeSource` and the rest from there.

## Modules

| Module | Main types |
|---|---|
| [`completions`](src/completions.rs) | `Completions`, a `LatticeSource` of continuation frames behind completions: markers, timers (`TimerHandle`), `Ready` tokens and `Pending` operations. |
| [`sequencer`](src/sequencer.rs) | `Sequencer`, `Entry`, `Progress`, `Ticket` and `Slot`: execute in any order, conclude in offer order (Java's order queue and work-in-progress drain; any thread offers, no lock, no refusal). |
| [`lake`](src/lake.rs) | `Lake<S: LakeShard>` (`FrameLake`, the default, over ingest sinks), `UnitGuard` and `LakeClosed`: the pool of ready work of one kind, as several shards that attach to the lattice for a busy period; offering reads the attached set with no lock. A `FrameSink`. |
| [`work_lake`](src/work_lake.rs) | `WorkLake<W, F>` and `WorkShard`: a lake whose shards also take unmaterialized work items and make frames of them only for demand the ready frames leave over. |
| [`lanes`](src/lanes.rs) | `LanePool`, `LanePoolBuilder`, `LaneId`, `Marker` and the trait `DeviceQueue`: device timelines that are queried, never waited on. |
| [`lane_source`](src/lane_source/mod.rs) | `LaneSource`, a `LatticeSource` per device lane; the traits it drives (`LaneSubmit`, `LaneState`, `LaneWork` with `Outcome` and `LaneCx`); `LaneIntakes`, `LaneInputs`, `Deliver` and `GroupId` for delivery; `LaneMetrics`. |
| [`stage_graph`](src/stage_graph.rs) | `StageGraph` and its spec (`StageGraphSpec`, `StageSpec`, `StageId`, `EdgeKind`), the `Stage` trait with `StageCx`, `Submitted` and `StageError`, `QuantumOutcome`, `ExternalEdge`, `QuantumRef`, `GraphRuntime`, `RetryCounts`, `GraphError`, `StartError` and `DEFAULT_RETRY_BACKSTOP`. |
| [`testing`](src/testing.rs) | `FakeDevice`, an in-order fake `DeviceQueue` (on the wall clock, or on a `StepClock` the test sets; `Completions::with_step_clock` also reads a `StepClock`), `FakeLanes`, a stepped fake `LaneSubmit`, and `StageHarness`, which calls a custom `Stage`'s `run`, `pass_gate` and `abandoned` directly, with no graph. Feature `testing`. |
| crate root | Every type above, re-exported; `ThreadUsage` (the calling thread's CPU time and involuntary context switches, to tell a preempted callback from a slow one; measured on Linux and Android). |

## Key concepts

### Nothing waits

Work is **submitted** and the call returns at once. What follows it starts on one of two events:

- the **submission**: a device successor orders itself behind its predecessor's `Marker` on the
  device (a wait inside its own submission), so the host never waits;
- the **completion**, found when a lattice worker polls a source. The continuation is a frame the
  source emits, and the lattice runs it like any other.

`Completions` and `euhedral-io`'s `AsyncIo` are `LatticeSource`s, so they attach to a lattice with `add_upstream`.
Looking at the pending operations is a frame's work: `request` and `pull` run at every visit, so they do no heavy or
high-frequency work (querying every pending operation, with the application's code, would be both). They hand out what
is ready, and a `request` pushes the source's one *poll frame* while operations wait (a `pull` pushes nothing and hands no poll frame out), which a worker runs like any other frame
(so what a poll costs is measured as a frame's cost). There is no timer thread, no completion thread and no channel.
A poll never blocks: a lane's completed value is one atomic read (`DeviceQueue::completed`), and an io_uring
completion queue is read without entering the kernel.

The crate's clippy bans (see [`clippy.toml`](clippy.toml)) keep it that way: no threads, sleeps,
channels, `Condvar`, blocking `std::fs` or `std::net` calls.

No stage frame takes a lock of its own. The per-quantum state of a `StageGraph` (`src/stage_graph.rs`) is a pooled run,
handed from stage to stage by counts, plain fields and closable stacks, and a quantum allocates nothing after warm-up.
The pools of runs and frames are bounded multi-consumer queues; their consumer claim is a try-claim that a take retries
(a bounded number of polls) instead of waiting on. A `Lake`
keeps its generation lists in `LifecycleMutex`es, which start, stop and rebalance take, not frames.

### Completions

A `Completions` holds frames to emit once something completes:

- `after_marker(marker, frame)`: a device lane reached a value;
- `at(deadline, frame)`: a timer, which is just a deadline token; returns a `TimerHandle` whose lock-free `cancel()` removes the timer from the timer heap on the next poll without waiting for its deadline (dropping the handle without calling `cancel()` leaves the timer armed);
- `after(ready, frame)`: a `Ready` token (`is_ready`, one cheap query) said so;
- `register(pending)`: a `Pending` operation is polled until it yields its continuation frame, for
  a completion that carries a result.

`Completions::new(&lanes)` takes the device lanes its markers are read from, and holds the pool **weakly**, so that the
owner of the pool, not whichever worker releases the source last, tears the lanes down. The guarantee is exact: the
owner's drop of the last strong reference destroys the lanes, on its thread, **when no marker registration is pending
and no poll is reading a marker at that moment**. The teardown order is therefore required, not advisory: let the marker
registrations be emitted (`pending() == 0`) and only then complete the source (a completed source gets no poll frame, so
what is still pending after `complete` is polled only by a `reap` and `pull` by hand, and nothing cancels a registration
from outside), drop the lane pool, then release the device. Three limits:
a poll upgrades the pool at its first marker and holds it to the end of its scan, a short residual window that is inherent
to a weak reference (an owner that drops inside it has the poll's worker run the teardown); frames a source holds may own
the pool strongly themselves (a stage graph's continuation does), so a source with pending registrations can keep the pool
alive through its frames and the last drop happens where the last such frame ends; and the pool handed to `new` must live
as long as the lanes it views (a typed pool's query side from `as_queues`, or `SharedLanes::queues`, is a view of another
pool: hold it as long as the typed pool, or markers are leaked while the lanes still live). Mind the drop order of a
tuple or struct that holds both: `let (completions, pool) = ...` drops the pool first, and fields drop in declaration order.
Once the pool is gone no marker can be observed, so a marker registration still pending is never finished as reached: the
next poll, or the source's drop, leaks its frame and counts it in `leaked_unreached` (reached or not: the device may have
used what it holds), and a marker registered after that ends the same way at the next poll. A completed source gets no
poll frame, so after the pool is gone `pending()` can stay above zero until the source drops: assert `pending() == 0`
before dropping the pool. `at`, `after`, `register` and `after_retired` do not name a lane and are unaffected.
`Completions::without_lanes()` builds one with
none, for a program with no device open (or between closing one and opening the next) that still runs frames at
deadlines and registers its own pending work. On it `at`, `after`, `register` and `after_retired` work as on any other;
`after_marker` has no lane to read and refuses the registration with `CompletionRefusal::NoLanes`: the marker and the
frame come back to the caller in the `CompletionRefused`, untouched, with nothing counted. `Completions::now()` reads the source's clock (the wall clock by default, or the `StepClock` given to `Completions::with_step_clock` under feature `testing` for deterministic timer tests with no wall-clock waits). A timer is never emitted before its deadline and goes out in the first reap at or after it; timers
due in one reap go out in registration order, not sorted by deadline.

Continuations are emitted in registration order, so frames on one ordered lane keep that order, whatever each waits on
(a marker, a retirement, a `Ready` or a `Wake`): the entries of one chain (ordered frames with one routing hash) wait in
registration order and a reap queries only the head of a chain, then the next once the head was found done, up to the first
not done. A chain's head holds the rest until it completes, fails or is cancelled (its frame's kill switch is set: the head ends as a
dead continuation and the next takes its place); a head that can never complete holds its chain until the consumer cancels
it, and nothing times it out. A waiting entry of any kind whose frame is cancelled (unordered, a timer, a marker, a
retirement) ends the same way at the next visit of the source, so a cancelled timer an hour out does not occupy it for the
hour; the cancellation does not wake the source, and an entry behind a head ends when it becomes the head. A `Ready` of a
cancelled entry is dropped before the frame's `do_finally` runs. A lane that advances between two queries cannot let a later registration out first, and the
entries held behind a head cost nothing. Timers are not part of a chain (a scan reads the clock once, so timers cannot be found done out of order,
and each goes out at its own deadline), and a `Pending` has no frame until it yields one, so its frame goes out when it is
yielded. Operations of different chains, and unordered ones, are emitted as they are found. A frame whose kill switch is set is still emitted: the executor skips it and runs its `do_finally`,
which ends what it holds. An entry whose condition never arrives while the source is alive (and whose
frame is not killed) stays pending indefinitely and keeps its frame and held resources alive; nothing
times it out. `complete()` sets the complete flag, offers one `Closed` marker into the incoming queue,
notifies downstream once, and stops further poll-frame pushes: entries behind the marker (racing
`complete()`) are given up (no lifecycle method runs: sent to the dead-letter queue given to `Completions::with_dead_letters` while alive, else dropped plainly) by the next `reap`, a sweep,
or the last drop, and any entries still pending ahead of it stay until polled by hand or canceled when
the last reference to the source drops (leaking unreached markers and unarrived retirement cells, and
dropping `Pending`). Registering *after* `complete()` is refused: `after`, `after_marker`, `after_retired`, `at` and
`register` return `Err(CompletionRefused)` with `CompletionRefusal::Complete`, which holds exactly what the caller passed
(the frame and its `Ready`, marker, `RetireCell` or `Pending`; `into_inner` takes it back). The refusal runs no lifecycle
method, drops nothing and counts nothing: the caller decides what becomes of the frame. A registration that races
`complete()` and sees the flag late is given up as above. `lateness_us()` reports how late emissions were: the cost of finding completions
by polls.

**Who does what.** `request` and `pull` hand out the continuations that are ready, within the demand, and query no
operation. While operations wait and no poll frame is out, `request` pushes the source's poll frame (it costs one frame of
the demand, is unordered and is routed by a hash of its own for each push); its `execute` is `Completions::reap`,
which queries each pending operation once and queues the continuations of those that completed, in registration order,
for the hand-out. The frame goes home once it has run. A caller outside a lattice drives a `Completions` by hand: `reap`,
then `pull`.

One poll runs at a time and none waits. A `request` that finds a hand-out running banks its demand and leaves a wakeup,
and the running hand-out pushes within the demand as it lets go (a hand-out that is a `pull` pushes nothing: the
next `request` serves what waited); the same holds for the sweep that cancels a
registration made after `complete`, which waits for the holder of a poll.

This runs one by hand, with a `Sequencer` that concludes in offer order whatever order the
items finished in:

```rust
use std::sync::{Arc, Mutex};
use std::time::Instant;

use euhedral_core::frames::{Frame, RunnableFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeSource};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::testing::FakeDevice;
use euhedral_graph::{Completions, Sequencer};

// The pool's lanes are only polled for markers; a timer needs none.
let (lanes, _devices) = FakeDevice::pool(&["compute"]);
let completions = Completions::new(&lanes);

let released = Arc::new(Mutex::new(Vec::new()));
let sequencer = Sequencer::ordered({
    let released = released.clone();
    move |seq: u32| released.lock().unwrap().push(seq)
});

// Items 0, 1, 2 are admitted in that order, so the sequencer expects them concluded in that order.
let fired = Arc::new(Mutex::new(Vec::new()));
let mut tasks: Vec<Arc<dyn Fn() + Send + Sync>> = Vec::new();
for seq in 0u32..3 {
    let slot = Mutex::new(Some(sequencer.register()));
    let fired = fired.clone();
    tasks.push(Arc::new(move || {
        fired.lock().unwrap().push(seq);
        if let Some(slot) = slot.lock().unwrap().take() {
            slot.complete(seq); // the sequencer concludes it once every earlier entry did
        }
    }));
}

// The items finish in the order 1, 2, 0. Each timer is armed at the current instant, so it is due at the next reap,
// and the loop below runs until that item has fired before the next is armed, so the order comes from these steps
// and not from elapsed time.
//
// A lattice worker runs the source's poll frame and takes what it found with `request` and `pull`; here the loop is
// the worker, and `reap` is what the poll frame does.
for seq in [1u32, 2, 0] {
    // One chain for each item (the id): frames of one chain come out in registration order, so items that may
    // finish in any order are not one chain.
    let continuation = RunnableFrame::new(7 + u64::from(seq), tasks[seq as usize].clone()).into_box();
    completions.at(Instant::now(), continuation).expect("the source is not complete");
    while completions.pending() > 0 {
        completions.reap();
        completions.pull(
            &mut |frame| DefaultExecutor::new().run(frame),
            &mut |_| false, // never stop before a frame
            u64::MAX,
        );
    }
}

assert_eq!(*fired.lock().unwrap(), [1, 2, 0]); // finished out of order
assert_eq!(*released.lock().unwrap(), [0, 1, 2]); // concluded in offer order
```

### Device lanes and markers

A `DeviceQueue` is a device timeline that runs submissions in order: a Vulkan queue with a timeline
semaphore, a CUDA stream with events, a copy engine, or a fake. What is generic is the
query, `completed()`, one cheap read. A `Marker` names the queue that made it (`QueueId`, from `DeviceQueue::id`), a lane and a value on it;
a `LanePool` holds the lanes and answers `reached(marker)`, which is false for a marker of another queue. Submitting is technology-specific and lives with whoever
owns the queue: it takes the markers its work must wait for on the device and returns the marker
of the new work.

### A lane is a source

A device lane's submitter has one owner, so a lane runs as one `LatticeSource`, a `LaneSource`. Work is
**delivered** to a lane's own intake or to its group's shared intake (`LaneIntakes::deliver`), which only
enqueues. A lane or group the pool lacks is an error, not a panic: `deliver` returns `Err(DeliveryRefused)` with the work untouched and the reason (`Closed`, `UnknownLane`, `UnknownGroup`), `LaneIntakes::new` returns `Err(LaneIntakesRefused)` (a lane the pool lacks or listed twice, too many groups) with the pool, and the `LaneSource` constructors return `Err(LaneSourceRefused)` with every part they were given (inputs of another lane or another set of intakes, a pool queue that is not the submitter's).

The lane's heavy work runs in a **key frame**, as `Completions`' poll runs in its poll frame: a worker runs the key like any frame, so the executor times it and a `request` never runs an item. A `request`:

1. banks the demand;
2. hands out the ready frames within the banked demand;
3. pushes the lane's one key when something is due: work waiting in an intake, or items the lane holds that a poll may release (a retirement armed, a waiting item, a stalled mark). A key that is away, or a source that completed, pushes nothing. After a pass that found nothing, the key is pushed again only after a time window (16 us, doubled after each further empty pass up to 100 us), unless the backend counted a retirement event since (`LaneSubmit::retirement_events`) or work is waiting in an intake of a lane that is not stalled.

The key runs one pass:

1. runs the continuations of the retirements that arrived;
2. reads the lane's hardware state once (`LaneState::check`);
3. runs every item that is ready, the released waiting items first, then the lane's own intake, then the group's
   shared intake. There is no budget: the pass is long, and it is the key frame that is long, so the lattice's other frames keep going;
4. hands out the frames the items made within the banked demand.

While the key runs, a `request` banks its demand and a `pull` and a `request` hand out the frames that are ready already; the key's end serves what was banked.

An item that cannot go on answers `Outcome::Wait`; it stays in the source and items of its order key wait behind it. An item that could not do its work (a submission the device refused) answers `Outcome::Failed(error)`: the source calls `failed` and delivers no successor.
`pull` hands over ready frames and never submits work. The example drives one lane by hand with the stepped fake, running the frames it is pushed as a worker would:

```rust
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::testing::{FakeLane, FakeLaneError, FakeLanes};
use euhedral_graph::{
    Deliver, LaneCx, LaneId, LaneIntakes, LanePoolBuilder, LaneSource, LaneWork, Marker, Outcome,
};

/// An item that submits, then queues one frame.
struct Item(u64, Arc<AtomicUsize>);

impl LaneWork<FakeLane, ()> for Item {
    const KINDS: &'static [&'static str] = &["item"];
    fn kind(&self) -> usize { 0 }
    fn waits(&self) -> &[Marker] { &[] }
    fn run(&mut self, _cx: &mut LaneCx<'_, FakeLane, (), Self>) -> Outcome<std::convert::Infallible, FakeLaneError> {
        Outcome::Submitted { retire: false }
    }
    fn then(&mut self, _marker: Option<Marker>, cx: &mut LaneCx<'_, FakeLane, (), Self>) {
        cx.ready(FrameBox::new(FrameHeader::new(self.0), Out(self.1.clone())));
    }
    fn failed(self, _error: FakeLaneError, _cx: &mut LaneCx<'_, FakeLane, (), Self>) {}
}

/// The frame an item makes: it counts when it runs.
struct Out(Arc<AtomicUsize>);
impl Frame for Out {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.0.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
}

/// A worker: it runs every frame it is pushed, the lane's key and the frames the key hands out.
struct Worker;
impl LatticeTerminal for Worker {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}
impl LatticeReceiver for Worker {
    fn push(&self, frame: FrameBox) { DefaultExecutor::new().run(frame); }
    fn on_complete(&self) {}
    fn on_error(&self, _error: Failure) {}
}

let mut builder = LanePoolBuilder::new();
let first = builder.reserve(1);
let (_fake, mut lanes, queues) = FakeLanes::open(first, 1);
builder.set(first, queues.into_iter().next().unwrap());
let (intakes, mut inputs) = LaneIntakes::<Item>::new(builder.build(), &[]).unwrap();
let source = LaneSource::new(lanes.remove(0), (), inputs.remove(0), intakes.clone()).unwrap();
source.clone().add_downstream(Arc::new(Worker));

let ran = Arc::new(AtomicUsize::new(0));
intakes.deliver(Item(1, ran.clone()), Deliver::Lane(LaneId(0))).unwrap();
intakes.deliver(Item(2, ran.clone()), Deliver::Lane(LaneId(0))).unwrap();
source.request(1); // demand for one frame: the key runs both items, and one frame goes out
assert_eq!(ran.load(Ordering::SeqCst), 1);
source.request(1); // the second frame goes out with the demand banked since
assert_eq!(ran.load(Ordering::SeqCst), 2);
```

The last owner to let go ends the lane: `LaneSubmit::quiesce` (a blocking device wait for a CUDA stream), then `LaneState::close`, then the submitter. When that owner is the key (the source was completed and dropped by the lattice while a pass held the last reference), the wait happens on the worker that runs the key; a caller that must not block a worker completes the source and drops its own handle off the lattice.

### Stage graphs

A `StageGraph<Q>` is a static DAG of stages (unbounded in count; memory is the caller's
responsibility) run once per **quantum** `Q`: the unit of work the graph is started for.
`StageGraphSpec::edge`, validation and `StageGraph::start` refuse an unknown `StageId` with a
returned error instead of panicking. Edges say when a stage's successor may run:

- a **submission** edge: when the predecessor submitted (the successor waits on the device);
- a **completion** edge: when the predecessor's work completed (its marker was reached, or its
  host completion was ready), found by a `Completions` poll, for successors that need the result;
- an **external** edge (`ExternalEdge`): a stage of a new quantum depending on a stage of an
  earlier one, held through a `QuantumRef`.

A stage's `run` computes or submits and returns a `Submitted` (its marker, perhaps a host
completion); it never waits. A stage can submit to its lane itself, as in Java: `LanePool`, `GraphRuntime`, `StageCx`,
`Stage` and `StageGraph` are typed over the lane (`dyn DeviceQueue`, the query side only, by default), so with a pool
of a backend's shared lane type a stage reaches the lane it was given with `cx.lane_handle()`, submits to it from
whichever worker runs it, and returns the marker. The stage orders itself behind `cx.waits` on its lane. A stage that
continues no lane takes a random allowed lane (`Placement::Random`, a per-thread generator, as Java's
`ThreadLocalRandom`; `Placement::Fixed(f)` maps a stage to its lane by a function, overriding the continued lane too and deterministic under any number of
workers, as Java's `fixed` placement), and a root continues its run's home lane, taken in turn over the pool's compute
lanes when the run is made (Java `nextHome`; `LanePool::with_reserved_lanes` sets a lane apart for work of its own). A stage
must return the marker of the work it submitted on its lane (`Lane::submit_marked` makes the marker with the submission,
and any `Busy` comes before any work, so a retried stage has submitted nothing). A stage holds what its work reads and
releases it in `Stage::retired`, which runs once the quantum's device work ended. A stage that waits for host-side readiness holds itself at its gate (`Stage::pass_gate` returns `false` after taking a `Gate`) and
whatever makes it ready releases the gate, once, from any thread that may publish frames: no polling, and no stream waits for
the host (`GateRef::hold` consumes the reference: a stage takes one gate). A wait that only running can find (the stage starts
and the state it needs is not ready) holds the stage from `run`: it takes the gate with `cx.hold()` and answers
`StageError::Held`; the release runs it again exactly once, with no retry and no allocation (the contract is on `Stage::run`:
who may release, a release before `run` returns, a kill, `Gate::fail` and a dropped gate). A stage that never submitted is abandoned
(`Stage::abandoned(quantum, home: Option<&L>)`) at quiesce, after the quantum's lanes joined the retire lane (the home
lane when an unsubmitted stage names a lane and returns `true` from `Stage::abandoned_may_enqueue`, the default) and
before later quanta are released and the retirement is armed, so what such a hook submits to `Some(home)` is covered by
the home-lane retirement; a stage that names no lane, or that opts out by returning `false` from
`Stage::abandoned_may_enqueue`, receives `None` (structurally preventing uncovered device enqueues) and runs host-only
cleanup. None
of a quantum's `Stage::abandoned` hooks run while any `ExternalEdge` targeting that quantum is still outstanding -- even
if the quantum is already killed or an earlier stage failed (see `Stage::abandoned` and `ExternalEdge` for the contract
and its derivation from `euhedral-core` and `euhedral-data-structures` guarantees). A stage that finds its resources busy answers `StageError::Retry` and
runs again when a lane of the pool made progress, or after `GraphRuntime::retry_backstop` (default
`DEFAULT_RETRY_BACKSTOP`, 20 ms: set it longer than any one pass on your devices). A stage can be
**ordered** (`StageSpec::ordered`): its frames then run in the order they were published, on one
lane of the lattice. An unordered stage defaults to `RoutingPolicy::Anywhere` and may configure a
tighter locality policy via `StageGraphSpec::set_routing_policy` (for example
`RoutingPolicy::CacheLocal` or `RoutingPolicy::SocketLocal`): when a non-`Anywhere` policy is set,
the graph stamps the publishing thread's `CpuInfo` as the frame's origin alongside the policy so
dependent unordered chains stay on the predecessor's core or socket without pinning or ordering
them (on SMT cores, `CacheLocal` prefers the publishing worker's CPU while leaving its SMT buddy on
the same physical core free to work-steal the frame). Ordered stages must stay
`RoutingPolicy::Anywhere`; setting a tighter policy on an ordered stage is refused with
`GraphError::OrderedRoutingPolicy` without mutating the spec. The graph's
**kill switch** goes on every stage frame of a quantum; a killed
quantum's unrun stages are `abandoned`, once everything it started has ended. A stage's host completion holds the
quantum live until it is ready, also on a kill: the kill ends the completion's entry in `Completions` at the source's
next visit (an ordered stage's chain goes on), the host completion stays in a slot of the completion's pooled frame (the entry only polls it), and the quantum's count passes
to one pooled wait for it with no kill switch and no chain. A killed quantum also waits, before it quiesces, for the
latest marker of every lane it used, whichever stage submitted it and whether or not the stage returned a completion
(a completion edge's retirement is waited for too). So no `abandoned` hook runs, and nothing the quantum holds is let
go, under work that may still use it; a host completion that never gets ready, or a marker a lane never reaches,
holds the quantum for ever.

A quantum **retires** when none of its frames can run again and every lane it used has reached its
last marker (its retirement boundary). When the lanes can be controlled (`DeviceQueue::control`, which a backend's
shared lane gives, as Java's `GpuStream` does), the boundary is Java's `quiesce`: every other lane used joins the
**retire lane** on the device (it awaits their latest markers), one retirement is armed on it and fills the
quantum's own `RetireCell`, and a retirement frame settles it, runs each attempted stage's `retired` hook and the
quantum's terminal work, and recycles the quantum. The retire lane is a lane the quantum used, so its completion never waits behind unrelated work on a lane it never touched: its home lane when it used that, else the lowest lane it used that has control. The home lane is still the retire lane when an `abandoned` hook of a stage that names a lane and returns `true` from `Stage::abandoned_may_enqueue` runs (the hook may enqueue on home, and the retirement must cover it), and it stays the lane of the roots, of the hooks, and of a quantum that used no lane. A completion edge arms a retirement on the producing stage's lane the
same way (Java `RetiredEdge`); a device failure of that retirement ends the quantum as `QuantumOutcome::DeviceFailed`, not as a stage's failure, and releases no successor. For lanes that are only a query side (`dyn DeviceQueue` without control) the boundary
stays one `Completions` marker edge per lane. A quantum that **touched no lane** (none of its stages submitted a
marker, none was recorded for it, and no `abandoned` hook of a stage that names a lane and returns `true` from
`Stage::abandoned_may_enqueue` ran on a home lane that can arm
a retirement) has no device work to retire and arms no retirement: it concludes in its own last frame (the frame that
ends its last stage, its last host completion or the frame that abandons its stages), or, when its last hold goes
anywhere else (a dropped `QuantumRef`, a later quantum's stage releasing its pin, a gate failed from outside), in one
pooled frame; `retire` never runs inside the call that drops a hold (the frame is offered to the graph's lake, and a worker concludes it). `retire` then receives the
quantum and its `QuantumOutcome`: `Completed`, `Failed`, `DeviceFailed` or `Killed`. `live()` counts quanta not
retired yet.

**A graph that no longer takes quanta.** A graph admits one unit of its lake for every quantum it starts. Once
`complete_gracefully` has closed admission (or the lake's lattice is closed), `start` returns the quantum untouched in a
`StartError` with `GraphError::Closed`: nothing was counted and no stage ran. A quantum started before that runs to its
retirement, and the lake completes when the last has retired. A frame the lake refuses after its unit was admitted (the lattice closed under it) comes back untouched and is never run
or finished by the refusing call: the graph fails the quantum, and the count is given up by a release item that a worker
takes (if the lake refuses that too, there is no worker left and the item is forgotten). Where the home lane takes retirements, the hooks' work of stages that name a lane and return
`true` from `Stage::abandoned_may_enqueue` is covered by a retirement as for any quantum, so the quantum retires when the
device reaches it (not before). `retire` cannot tell covered work from uncovered: a retirement that could not be armed
notes `DeviceFailed`, but when a hook ran the cause is claimed already.

**Frames the graph makes.** The graph does not own a frame sink: `StageGraph::new(spec, stages, runtime, lattice, shards,
idle_release, retire)` builds a `WorkLake` of its own, and every stage run, retirement and wait is a work item in it that a
shard makes a frame of when a worker asks for work. A frame is a `StepFrame`: each step runs a stage, or concludes a
quantum, and returns `NextStep::Advance` (the next stage of the same chain, run on the same frame) or `Finish`. A frame
that the lattice abandons or fails gives its quantum up the same way: the stage it worked for is failed (or the device,
for a frame no stage owns), and a release item gives the count up, so `live()` returns to 0. A panic of a stage's `run`
is the stage's failure; a panic of `retire` is the owner's. `StageGraph::new_unattached(spec, stages, runtime, retire)`
makes a graph whose frames no lattice runs: `source()` is the `LatticeSource` that whoever drives it pulls (or requests)
frames from, which is how the graph's own tests run it.

Outside `euhedral-core` nothing calls `execute`, `do_finally`, `do_finally_with_error` or `recycle` on a frame (Clippy and
the lifecycle scanner refuse it; the scanner allows `recycle` on a `SharedPool` or a pool's recycler).
A source that has to give up frames no worker will take, a `Completions` that is dropped or completed with entries
still waiting and a `LaneSource` dropped with frames its items made and no worker took, drops them plainly, or sends the
alive ones to a `DeadLetterHandle` with `DeadLetterReason::SourceDropped` (`Completions` also sends a late registration's
frame with `SourceCompleted`, and a panicked query's with `QueryPanicked`) when one is set at construction
(`Completions::with_dead_letters`, `LaneSource::with_dead_letters`; the default is none).

**A closed `Completions` source.** A quantum that waits for a retirement or a marker registers a frame with the
`Completions` source. A source that is closed refuses the registration and hands the frame back; the graph leaks a
refused marker or retirement frame and counts it in `leaked_unreached` (device work may still read what the frame holds,
so it is never freed under it), and the quantum never retires and `live()` keeps counting it. A refused registration
that waits on host work (a host completion, with or without its marker or retirement) is treated the same while the
host work is not ready, since it may still run: the host work is leaked with the frame's claim, counted too, and holds
the quantum. A host frame that a source cancel gives up (a registration raced the close) while its host work is not
ready is leaked the same way. A refused registration whose waits are all done fails the quantum as `DeviceFailed`, and the quantum
retires; a refused wake-up (a retry) holds nothing and ends that way too. This holds for a quantum started after the close as for one in flight, and it is the
safety rule that stays. Whether quanta retire at shutdown is the consumer's policy, not
RustEE's: to have every quantum retire, stop starting quanta and complete `Completions` only after `live() == 0`.

**Lanes at drop.** A graph lets go of the runtime's lanes before it drops its stages. The graph's shared state drops its
`GraphRuntime` (and with it the `Arc<LanePool>`) before its stages, each run drops its retried stages' wake-ups (which
hold the pool) before its reference to that state, and the `Completions` source, once it has offered a graph's frames,
holds nothing for them: not an upgrade of the pool and not the operations it was given (a marker-and-host wait, a retry
wake-up). So when the last of the graph handle and its runs is gone, the stages' own state (dropped no earlier than that:
a caller's clone of a stage's `Arc` outlives the graph) is dropped while the graph and its runs hold none of the
runtime's lanes for it. An owner may take the drop of a token a stage carries to mean that. This is declaration order and
the scan's order of release, nothing else: there is no notification. Limits: the source may still upgrade the pool
briefly (the length of one marker query, which is backend code) while it scans any marker entry, of this graph or of any
other sharing the source, so the pool's last reference can drop on a polling worker: a lane teardown must be safe there,
or the owner must complete the `Completions` first, so that no marker entries are left. A `GraphRuntime` clone someone
else holds keeps the pool; the application's own operations (a stage's host completion) are its own; and
`Completions::pending()` is no signal (it drops when a frame is handed out, before the frame ends).

Quanta are **pooled**. `start` takes a retired quantum's state from a bounded pool and `retire` gives it back,
as the graph's frames go back to theirs, so after warm-up a quantum allocates nothing and takes no lock of its own (a `start` whose pool take meets a concurrent take or return allocates one run instead). (A stage
that returns a host completion allocates it, and a completion that waits for both a marker and a host completion
allocates its wake-up; a retried stage's wake-up is pooled with its run, so a retry allocates nothing.) `start` takes its external edges as any iterator of `ExternalEdge`s, so
an array or an `Option` needs no `Vec`.

### Lakes

A `Lake` is where ready work waits for the lattice: `sinks` queue ingest sinks of one partition
each, every one a source the workers poll. `offer` takes a frame and puts it in the sink its
routing hash picks, so the frames of one lane stay in order in one sink and the rest spread over
all of them. A lake is a `FrameSink`. A `StageGraph` builds a `WorkLake` of its own for its frames. Use one lake per kind of work.

A lake takes frames only while a **unit** is admitted. `admit()` counts a unit in and returns a
`UnitGuard`; the unit ends when the guard drops. A stage graph admits a unit for every quantum itself and gives it back
when the quantum retires. The first unit attaches the sinks to the lattice, and
once no unit has been admitted for the idle release time, an idle watch (a source the workers poll, which looks at
two atomics and pushes one frame to detach) detaches them, so an idle lake costs the lattice nothing to poll; the
next unit attaches a fresh set. `complete_gracefully` closes admission, and the sinks drain and complete
once the last unit ends.

```rust,no_run
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::time::Duration;

use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::RunnableFrame;
use std::ptr;
use std::sync::atomic::{AtomicPtr, Ordering};
use euhedral_graph::Lake;

let lattice = ControlPlaneLattice::new(LatticeConfig::default()).unwrap();
let lake = Lake::new(lattice.clone(), NonZeroUsize::new(2).unwrap(), Duration::from_secs(1));

// The main thread starts the work and checks on it; nothing blocks.
let finished: Arc<AtomicPtr<&str>> = Arc::new(AtomicPtr::new(ptr::null_mut()));
let unit = lake.admit().unwrap(); // attaches the sinks
let done = finished.clone();
let frame = RunnableFrame::new(7, Arc::new(move || {
    done.store(Box::into_raw(Box::new("ran")), Ordering::Release);
}));
assert!(lake.offer(frame.into_box()).is_ok());
while finished.load(Ordering::Acquire).is_null() {
    std::thread::sleep(Duration::from_millis(1));
}
// SAFETY: the frame boxed the value and published the pointer; this swap takes it out, once.
let ran = *unsafe { Box::from_raw(finished.swap(ptr::null_mut(), Ordering::Acquire)) };
assert_eq!(ran, "ran");

drop(unit);
lake.complete_gracefully();
lattice.close();
```

A lake is generic over its shard (`Lake<S: LakeShard>`): admission, the busy period, the idle watch and the routing by hash
are the lake's, and the shard is what holds and delivers. `FrameLake` (`Lake`'s default, so `Lake::new` is unchanged) shards
over queue ingest sinks. `WorkLake<W, F>` shards over `WorkShard`s, each a source with two lanes: frames that already exist
(`Lake::offer`) go into a ready lane and are always delivered first, and work items `W` (`WorkLake::offer_work(routing_hash, w)`)
wait in a queue until a worker's `request` asks for more than the ready lane holds, when the shard makes frames of the
items through a pooled `FrameManager`. A `pull` hands out ready frames only. `WorkLake::with_factory` takes the
`FrameFactory` of each shard's pool, given that pool's `Recycler`. A refused frame or item comes back untouched, as for any
lake, and `complete_gracefully` stops the shards taking items, then makes frames of the queued items as workers request them before the shards complete.
The queue of work items (`WorkLane`) belongs to the lake and outlives its shards: a shard retired on idle detach leaves
what it did not make frames of, including an item a producer pushed as it retired, to the next shard of that index. Work is
dropped only when the lattice is closed or the lake is dropped, so a caller that wants every item run keeps its unit
until it has sent them all. Dropping a shard finishes its undelivered ready frames as a queue ingest sink does.

```rust,no_run
use std::num::NonZeroUsize;
use std::time::Duration;

use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_core::impls::FrameFactory;
use euhedral_graph::WorkLake;

struct Square(u64);

impl Frame for Square {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.0 *= self.0;
        Ok(())
    }
}

let lattice = ControlPlaneLattice::new(LatticeConfig::default()).unwrap();
let lake: std::sync::Arc<WorkLake<u64, Square>> = WorkLake::with_factory(
    lattice.clone(),
    NonZeroUsize::new(2).unwrap(),
    Duration::from_secs(1),
    |_recycler| {
        FrameFactory::new(
            |id, n| TypedFrame::new(FrameHeader::new(id), Square(n)),
            |n, frame: &mut TypedFrame<Square>| frame.0 = n,
        )
    },
);
let unit = lake.admit().unwrap();
assert!(lake.offer_work(7, 3).is_ok()); // routing hash 7, work item 3
drop(unit);
lake.complete_gracefully();
lattice.close();
```

A frame hands a result back to the main thread through an `AtomicPtr` to a boxed value: the frame publishes it with a release
store, and the main thread checks with an acquire load periodically and takes it. Nothing in this hand-off blocks.

### Sequencer and fan-in

A `Sequencer<E: Entry>` (Java's `Sequencer`) concludes entries in the order they were offered, whatever order they
complete in. `offer(entry)` appends to the order from any thread (the order is a growing multi-producer queue, so an
offer is never refused); an entry is the caller's own object, and `Entry::ready` says whether it finished. The thread
that finishes an entry calls `drain()`: one drainer at a time (a work-in-progress counter) concludes the prefix of
ready entries, on its own thread, through the function given to `Sequencer::new`, which must not wait (it offers the
next frame). An entry embeds a `Progress` (pending, ready or abandoned; an abandoned entry concludes with nothing; the owner of
an entry abandons it when it dies, or the order waits for it, and only a `Slot` does that by itself), and a caller that
pools its entries allocates nothing on the whole path.
For callers without an entry type of their own, `Sequencer::ordered(emit)` makes a sequencer of `Ticket`s that carry a
value, and `register()` offers a ticket and returns its `Slot`: complete it with a value or abandon it (dropping it
abandons it), from any thread. A concluded ticket goes back to a pool of `DEFAULT_TICKETS` (`ordered_with_capacity(emit, n)` sets it and refuses `0`), so after warm-up `register` allocates nothing; it allocates one ticket when the pool is empty or its take meets a concurrent take or return. A refused capacity hands `emit` back in `TicketsRefused`.

Fan-in needs no type of its own. The object the branches share (a record, a pair) carries a `pending` count and
plain result fields: arming is one store of the branch count before the branches are published, each branch writes
its field and ends with one `fetch_sub(1, AcqRel)` where its frame ends (`do_finally`, which runs once whether the
frame finished or was killed), and the branch that reads 1 runs the next step. The read-modify-write chain makes every
branch's field visible to that last one, as an `Arc`'s last drop sees every earlier write.

## Build and test

```sh
mise exec -- cargo test -p euhedral-graph
```

`.github/workflows/ci.yml` runs formatting, Clippy and the tests of the whole workspace on Ubuntu and
Windows.

The tests are unit tests in each module (the stage graph's drives its sources by hand), the fake
device's, and `tests/credit_graph.rs`: one lattice of 4 workers, with a per-item
stage graph, a `Sequencer`, a two-end count as the pool lease, credit-bounded admission, a jump to a new generation and a
pause, and a timing executor that reports every frame callback over 200 us that the OS did not preempt,
and fails the test on one only when `EUHEDRAL_TEST_TIMING` is set (run with `-- --nocapture` to
see the report). It takes a few seconds and runs on the CPUs in `EUHEDRAL_TEST_CPUS` (default
`0,1,2,3`); as with `euhedral-core`'s tests that need particular hardware, it passes without
checking anything when the process may not run on all of them. It needs Linux.
