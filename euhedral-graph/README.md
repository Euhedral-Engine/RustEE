# euhedral-graph

Dataflow on the RustEE lattice: completions, in-order release, device lanes, lakes and per-item stage graphs. Nothing in
it waits or owns a thread. It builds on `euhedral-core`, which it does
not re-export (import `Frame`, `LatticeSource` and the rest from there). Usage and contracts:
[`../wiki/using/dataflow/INDEX.md`](../wiki/using/dataflow/INDEX.md). Asynchronous I/O is in
[`euhedral-io`](../euhedral-io/README.md).

## Types

| Module | Types | Thread safe |
|---|---|---|
| [`completions`](src/completions.rs) | `Completions`: a `LatticeSource` that emits a frame once something completes | Yes: register from any thread |
| [`sequencer`](src/sequencer.rs) | `Sequencer`, `Entry`, `Progress`, `Ticket`, `Slot`: run in any order, conclude in offer order | Yes: any thread offers or completes |
| [`lake`](src/lake.rs) | `Lake`, `UnitGuard`: frames that wait for the lattice while a unit is admitted; `WorkLake<W, F>`, `WorkShard`: a lake that also takes work items | Yes |
| [`lanes`](src/lanes.rs) | `LanePool`, `Marker`, `DeviceQueue`: device timelines that are queried, never waited on | Yes |
| [`lane_source`](src/lane_source/mod.rs) | `LaneSource` and its intakes: one source per device lane | Intakes accept from any thread |
| [`stage_graph`](src/stage_graph.rs) | `StageGraph`, `Stage`, `StageGraphSpec`: a DAG of stages run once per quantum | Yes: start quanta from any thread |
| [`testing`](src/testing.rs) | `FakeDevice`, `FakeLanes`, `StageHarness` (feature `testing`) | As the types they fake |

## Completions

`Completions::new(&lanes)` takes the device lanes its markers are read from. A registration returns the frame to the
caller, untouched, as `Err(CompletionRefused)` (`into_inner` takes it back) once the source is complete, and for a marker
on a source built with `Completions::without_lanes()`.

- `after_marker(marker, frame)`: a device lane reached a value.
- `at(deadline, frame)`: a timer; returns a `TimerHandle` whose `cancel()` removes it (dropping the handle leaves it armed).
- `after(ready, frame)`: a `Ready` token reports completion.
- `register(pending)`: a `Pending` operation is polled until it yields its frame.

Frames of one ordered chain are emitted in registration order. Complete the source only after `pending() == 0`, and drop
the lane pool after that. Outside a lattice, call `reap` then `pull`. This example runs timers by hand
with a `Sequencer` that concludes in offer order:

```rust
use std::sync::{Arc, Mutex};
use std::time::Instant;

use euhedral_core::frames::{Frame, RunnableFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeSource};
use euhedral_core::impls::DefaultExecutor;
use euhedral_graph::testing::FakeDevice;
use euhedral_graph::{Completions, Sequencer};

let (lanes, _devices) = FakeDevice::pool(&["compute"]);
let completions = Completions::new(&lanes);

let released = Arc::new(Mutex::new(Vec::new()));
let sequencer = Sequencer::ordered({
    let released = released.clone();
    move |seq: u32| released.lock().unwrap().push(seq)
});

// Items 0, 1, 2 are admitted in that order.
let fired = Arc::new(Mutex::new(Vec::new()));
let mut tasks: Vec<Arc<dyn Fn() + Send + Sync>> = Vec::new();
for seq in 0u32..3 {
    let slot = Mutex::new(Some(sequencer.register()));
    let fired = fired.clone();
    tasks.push(Arc::new(move || {
        fired.lock().unwrap().push(seq);
        if let Some(slot) = slot.lock().unwrap().take() {
            slot.complete(seq); // concluded once every earlier entry is
        }
    }));
}

// The items finish in the order 1, 2, 0. Here the loop plays the worker.
for seq in [1u32, 2, 0] {
    // One chain per item, so items may finish in any order.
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

## Device lanes

A `DeviceQueue` is a device timeline that runs submissions in order; `completed()` is a non-blocking query. A `Marker` names a
value on a lane, and `LanePool::reached(marker)` says whether it was reached. A `LaneSource` runs the work delivered to one
lane (`LaneIntakes::deliver`) and passes on the frames the work made.

## Stage graphs

A `StageGraph<Q>` is a DAG of stages run once per quantum `Q`. Build one with `StageGraph::new(spec, stages, runtime,
lattice, partitions, retire)` (the runtime carries the `Clock` the graph reads), or `new_unattached` for a graph that the caller drives through `source()`. A
`StageGraphSpec` adds stages and edges (`StageGraphSpec::edge`; unknown ids are refused with an error):

- a submission edge: the successor may run once the predecessor submitted;
- a completion edge: it may run once the predecessor's work completed;
- an external edge (`ExternalEdge`): a stage of a new quantum depends on a stage of an earlier one.

`start(quantum, kill, edges)` runs a quantum. A stage's `run` submits or computes and returns a `Submitted`; it never
waits (host work returns a `HostCompletion` and fires its `HostFire` when done). A stage can be ordered (`StageSpec::ordered`), take a routing policy (`StageGraphSpec::set_routing_policy`), hold
itself at a `Gate`, or answer `StageError::Retry` to run again when a lane progressed. A quantum retires through the
function given to `new` with a `QuantumOutcome` (`Completed`, `Failed`, `DeviceFailed` or `Killed`); `live()` counts the
quanta not retired. After `complete_gracefully()`, `start` returns the quantum in a `StartError` with
`GraphError::Closed`, quanta already started run to their retirement, and the graph completes with the last one.
`complete()` ends the graph at once: `start` refuses, and a quantum still running may never retire.
`kill()` stops the graph's work: no stage runs again, every quantum still running retires `Killed`, `start` refuses, and
the graph completes with the last retirement. All three are idempotent and thread safe.

A quantum whose retirement or host wait a completed `Completions` refuses stays counted in `live()`: complete
`Completions` only after `live() == 0`.

## Lakes

A `Lake` is where ready work waits for the lattice. `admit()` returns a `UnitGuard`. The lake detaches from the lattice once no unit has been admitted for the idle release time. `offer` queues a frame and hands it back untouched when no unit is admitted. `complete_gracefully` closes admission, and the lake drains once the last unit ends.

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

let finished: Arc<AtomicPtr<&str>> = Arc::new(AtomicPtr::new(ptr::null_mut()));
let unit = lake.admit().unwrap();
let done = finished.clone();
let frame = RunnableFrame::new(7, Arc::new(move || {
    done.store(Box::into_raw(Box::new("ran")), Ordering::Release);
}));
assert!(lake.offer(frame.into_box()).is_ok());
while finished.load(Ordering::Acquire).is_null() {
    std::thread::sleep(Duration::from_millis(1));
}
// SAFETY: the frame published the pointer; this swap takes it out, once.
let ran = *unsafe { Box::from_raw(finished.swap(ptr::null_mut(), Ordering::Acquire)) };
assert_eq!(ran, "ran");

drop(unit);
lake.complete_gracefully();
lattice.close();
```

A `WorkLake<W, F>` also takes work items: `offer_work(routing_hash, item)` queues one, and a frame is made of it (through the `FrameFactory` given to `WorkLake::with_factory`) when a worker has room. Ready frames go first.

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

## Sequencer

A `Sequencer<E: Entry>` concludes entries in the order they were offered, whatever order they finish in. `offer(entry)`
appends from any thread and is never refused. The thread that finishes an entry calls `drain()`, which concludes the ready prefix through the function given to `Sequencer::new`. That function must not wait. For callers without an
entry type, `Sequencer::ordered(emit)` hands out `Slot`s with `register()`: complete one with a value or drop it to
abandon it.

Fan-in needs no type of its own: branches share a `pending` count, each ends with `fetch_sub(1, AcqRel)`, and the branch
that reads 1 runs the next step.

## Build and test

```sh
mise exec -- cargo test -p euhedral-graph
```

`tests/credit_graph.rs` uses the CPUs in `EUHEDRAL_TEST_CPUS` (default `0,1,2,3`); it checks nothing when the process may not run on all of them, and needs Linux.
