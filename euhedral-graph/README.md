# euhedral-graph

Dataflow on the RustEE lattice: completions, in-order release, device lanes, lakes and per-item stage graphs. Nothing in
it waits or owns a thread: its sources are polled by the lattice's workers. It builds on `euhedral-core`, which it does
not re-export (import `Frame`, `LatticeSource` and the rest from there). Usage and contracts:
[`../wiki/using/dataflow/INDEX.md`](../wiki/using/dataflow/INDEX.md). Asynchronous I/O is in
[`euhedral-io`](../euhedral-io/README.md).

## Types

| Module | Types | Thread safe |
|---|---|---|
| [`completions`](src/completions.rs) | `Completions`: a `LatticeSource` that emits a frame once something completes | Yes: register from any thread; one worker polls at a time |
| [`sequencer`](src/sequencer.rs) | `Sequencer`, `Entry`, `Progress`, `Ticket`, `Slot`: run in any order, conclude in offer order | Yes: any thread offers or completes; one drains at a time |
| [`lake`](src/lake.rs) | `Lake`, `UnitGuard`: ready frames that wait for the lattice in several shards, attached while a unit is admitted | Yes |
| [`work_lake`](src/work_lake.rs) | `WorkLake<W, F>`, `WorkShard`: a lake that also takes work items and makes frames of them on demand | Yes |
| [`lanes`](src/lanes.rs) | `LanePool`, `Marker`, `DeviceQueue`: device timelines that are queried, never waited on | Yes |
| [`lane_source`](src/lane_source/mod.rs) | `LaneSource` and its intakes: one source per device lane | Intakes accept from any thread; the source is one worker at a time |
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
the lane pool after that. Outside a lattice, drive it by hand with `reap` then `pull`. This example runs timers by hand
with a `Sequencer` that concludes in offer order:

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

## Device lanes

A `DeviceQueue` is a device timeline that runs submissions in order; `completed()` is one cheap query. A `Marker` names a
value on a lane, and `LanePool::reached(marker)` says whether it was reached. A `LaneSource` runs the work delivered to one
lane (`LaneIntakes::deliver`) on each `request` and pushes the frames the work made; `pull` hands over ready frames and
submits nothing.

## Stage graphs

A `StageGraph<Q>` is a DAG of stages run once per quantum `Q`. Build one with `StageGraph::new(spec, stages, runtime,
lattice, shards, idle_release, retire)`, or `new_unattached` for a graph that the caller drives through `source()`. A
`StageGraphSpec` adds stages and edges (`StageGraphSpec::edge`; unknown ids are refused with an error):

- a submission edge: the successor may run once the predecessor submitted;
- a completion edge: it may run once the predecessor's work completed;
- an external edge (`ExternalEdge`): a stage of a new quantum depends on a stage of an earlier one.

`start(quantum, kill, edges)` runs a quantum. A stage's `run` submits or computes and returns a `Submitted`; it never
waits. A stage can be ordered (`StageSpec::ordered`), take a routing policy (`StageGraphSpec::set_routing_policy`), hold
itself at a `Gate`, or answer `StageError::Retry` to run again when a lane progressed. A quantum retires through the
function given to `new` with a `QuantumOutcome` (`Completed`, `Failed`, `DeviceFailed` or `Killed`); `live()` counts the
quanta not retired. Once the graph's lake is closed, `start` returns the quantum in a `StartError` with
`GraphError::Closed`.

A quantum whose wait a completed `Completions` refuses stays counted in `live()`: complete `Completions` only after
`live() == 0`.

## Lakes

A `Lake` is where ready work waits for the lattice. `admit()` returns a `UnitGuard`; the first unit attaches the shards,
and they detach once no unit has been admitted for the idle release time. `offer` queues a frame in the shard its routing
hash picks and hands it back untouched when no unit is admitted. `complete_gracefully` closes admission, and the shards
drain and complete once the last unit ends.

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

A `WorkLake<W, F>` also takes work items: `offer_work(routing_hash, item)` queues one, and a worker's `request` makes a
frame of it (through the `FrameFactory` given to `WorkLake::with_factory`) only for the demand the ready frames leave
over. Ready frames are always delivered first.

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
appends from any thread and is never refused. The thread that finishes an entry calls `drain()`; one drainer at a time
concludes the ready prefix through the function given to `Sequencer::new`, which must not wait. For callers without an
entry type, `Sequencer::ordered(emit)` hands out `Slot`s with `register()`: complete one with a value or drop it to
abandon it.

Fan-in needs no type of its own: branches share a `pending` count, each ends with `fetch_sub(1, AcqRel)`, and the branch
that reads 1 runs the next step.

## Build and test

```sh
mise exec -- cargo test -p euhedral-graph
```

`tests/credit_graph.rs` runs a lattice of 4 workers on the CPUs in `EUHEDRAL_TEST_CPUS` (default `0,1,2,3`); it passes
without checking anything when the process may not run on all of them, and needs Linux.
