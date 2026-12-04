# work_pool

N partitions of work for a lattice. Each partition is a queue plus the frames that must wait, served by its own
`WorkSource`; a shared frame pool hands out the frames. Thread safe: any thread may take a frame and offer it.

| Type | What it is |
|---|---|
| `WorkPool<D, F>` | The partitions, their sources and the frame pool. `attached` adds every source to a lattice; `unattached` leaves the sources to the caller. `offer`, `take_frame`, `close`. |
| `WorkPoolSpec<D, F>` | Partition count, stream count, `Clock`, frame factory, optional frame capacity and readiness check. |
| `WorkSource<F>` | The `LatticeSource` of one partition. |
| `Deferrable` | What a frame implements to wait: `wait()` says where, `is_ready(now)` says when it is over. |
| `Wait` | `Stream { stream, marker }` (a device stream's heap) or `Until(Instant)` (the deadline heap). |

A frame that is ready runs on a worker, in the order offered. A frame that waits is held until `is_ready` is true.
A killed frame goes out like a ready one, so its `do_finally` runs; a killed frame buried under a top that is not
ready leaves when it reaches the top, so give it a short deadline. A readiness check, if given, is called once per
request visit and hands back the frames whose work is ready; it paces itself.

`offer` hands the frame back untouched (nothing of it runs) when the pool is closed, the partition does not exist,
or the frame waits on a stream the pool does not have. `close` refuses all further work and does not run what the
pool holds.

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
    pool.close();
}
```
