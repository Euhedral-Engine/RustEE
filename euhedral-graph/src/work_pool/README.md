# work_pool

A pool of work for a lattice, split into N partitions. Any thread may take a frame and offer it to a partition; it
runs on a lattice worker once it is ready. Thread safe.

| Type | What it is |
|---|---|
| `WorkPool<D, F>` | The partitions and their frames. `attached` joins every partition to a lattice; `unattached` leaves the sources to the caller. `offer`, `offer_by_hash`, `partition_for_hash`, `take_frame`, `kill`, `reset_kill_switch`, `complete`, `complete_gracefully`, `on_complete`. A `FrameSink` too. |
| `WorkPoolSpec<D, F>` | Partition count, timeline count, `Clock`, frame factory, optional frame capacity, chunk size (`DEFAULT_CHUNK`), ordering, readiness check and dead-letter handle. |
| `WorkSource<F>` | One partition (`LatticeSource`), usable inside a `WorkPool` or standalone via `WorkSource::new(WorkSourceSpec)`. Supports `offer`, `is_admission_closed`, `close`, `complete_gracefully`, and `set_dead_letters`. |
| `WorkSourceSpec` | Settings for a standalone `WorkSource`: timeline count, `Clock`, partition index, chunk size (`DEFAULT_CHUNK`), ordering, readiness check, dead-letter handle and kill switch. |
| `Deferred<F>` | Single-owner container holding frames waiting on timelines or deadlines (`new`, `timelines`, `is_empty`, `defer`, `release`, `drain_all`). Not thread safe. |
| `Readiness` | Optional request-time callback `(partition, limit, emit)` that emits up to `limit` ready `FrameBox` values. Never runs on `pull`. |
| `Deferrable` | What a frame implements to wait: `wait()` says on what, `is_ready(now)` says when the wait is over, `stranded()` runs before drop on source close. Implemented for `euhedral_core::frames::OnceFrame` (always ready; `stranded()` calls `OnceFrame::cancel`). |
| `Wait` | `Timeline { timeline, marker }` (a timeline's marker) or `Until(Instant)` (a deadline). |

A frame that is ready runs on a worker, in the order offered. A frame that waits is held until `is_ready` is true;
no order is kept between waiting frames. A killed frame is sent to a worker so its `do_finally` runs. While the pool's
or source's kill switch is set, killed waiting frames are released on the next visit even when an earlier live frame is
not ready yet; a frame killed only by its own independent switch still waits behind an earlier live frame until it is
ready, so give it a short deadline. A readiness check, if
given, is called once per `request()` while demand remains (`limit > 0`) and hands `emit` at most `limit` ready
`FrameBox` frames; it never runs on `pull()` and must never block.

`WorkPoolSpec::with_ordered` (or `WorkSourceSpec::with_ordered`) makes delivery ordered per partition: each partition
hands out its frames in the order offered, and a front frame that is alive and not ready holds the frames behind it, in
its own partition only, until it is ready. A killed front goes out at once, so a frame that holds what its wait still
guards must carry no kill flag of its own, and the pool must not be killed while it waits (the pool lends its switch to
a frame that has none). Order is promised only after submission: a frame offered again goes to the back.

A pool takes a kill switch the caller owns (`WorkPoolSpec::with_kill_switch`). `kill()` sets it: every frame carrying it,
wherever it is, goes to a worker so its `do_finally` runs and its body does not, and a frame offered while killed is
killed too. `reset_kill_switch()` clears it (and never reopens a completed pool): frames still in the pool that carry it run normally again, so call it only once your own
work has ended. Both are thread safe. The pool stays open, `complete` is unchanged and independent of the switch, and a frame with a
kill switch of its own keeps it. Killing one frame stops only that frame, not the pool. A frame that moves to another
pool is governed by that pool. `kill_switch()` returns the switch the pool was built with. `TrackedWorkPool` forwards
`kill` and `reset_kill_switch`.

`offer_by_hash` offers a frame to the partition its routing hash picks, so the same hash always picks the same partition. As a `FrameSink`, the pool takes a frame of its own type by its hash and hands back any other frame.

`offer` hands the frame back untouched (nothing of it runs) when the pool or source is complete, the partition does not
exist, or the frame waits on a timeline the pool does not have. `complete` / `close` refuses all further work and
completes the sources. Held frames receive `Deferrable::stranded` and are released without running any frame lifecycle
method: alive frames go to the optional `DeadLetterHandle` with `DeadLetterReason::SourceDropped`, and dead frames (or
all frames when no handle is set) are dropped plainly. A frame offered while `complete` runs may stay queued until
`complete` is called again or the source drops.

`complete_gracefully` closes from the top down instead, as the queue ingest sink does: it only asks. Offers are accepted and
delivered until a source has really ended, and handed back untouched after. A source ends when a visit hands out nothing
and it holds nothing; the pool's `on_complete` then fires once every source has ended, so the caller closes the layer
below. A frame whose `Wait` never ends keeps the pool open; `complete` forces it, and every callback
still runs once. Frames a readiness check has not emitted yet are the caller's: drain that source before calling
`complete_gracefully`. Both are idempotent and thread safe.

```rust,no_run
use std::sync::Arc;
use std::time::Instant;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameHeader, TypedFrame};
use euhedral_core::impls::FrameFactory;
use euhedral_graph::{Clock, Deferrable, Wait, WorkPool, WorkPoolSpec};

#[derive(Debug)]
struct Job;
impl Frame for Job {}
impl Deferrable for Job {
    fn wait(&self) -> Option<Wait> {
        None
    }
    fn is_ready(&self, _now: Instant) -> bool {
        true
    }
}

fn run(lattice: &ControlPlaneLattice) {
    let spec = WorkPoolSpec::<(), Job>::new(4, 0, Clock::wall(), |_recycler| {
        FrameFactory::new(
            |id, ()| TypedFrame::new(FrameHeader::new(id), Job),
            |(), _frame| {},
        )
    });
    let pool = WorkPool::attached(lattice, spec).unwrap();
    let frame = pool.take_frame(());
    pool.offer(1, frame).unwrap();
    pool.complete();
}
```
