//! The lattice source that serves one partition.

use std::fmt;
use std::sync::Arc;

use euhedral_core::frames::{FrameBox, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, LatticeReceiver, LatticeSource, SourceCell, SourceGuard,
};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};

use super::waiting::{Deferrable, Deferred, Wait};
use crate::clock::Clock;

/// The user's readiness check: called with the partition index once per request, it hands `emit` each frame
/// whose work is ready. It runs on the worker's request path, so it paces itself and never blocks.
pub type Readiness<F> = dyn Fn(usize, &mut dyn FnMut(TypedFrame<F>)) + Send + Sync;

/// What only the worker inside the source touches.
struct Partition<F> {
    incoming: Consumer<TypedFrame<F>, Single>,
    deferred: Deferred<F>,
}

/// Serves one partition of a [`WorkPool`](super::WorkPool) to the lattice, and queues the work offered to it. It stays
/// attached for the pool's life. Once complete it lets go of the frames it still holds, as plain drops. Thread safe.
pub struct WorkSource<F> {
    partition: usize,
    timelines: usize,
    downstream: DownstreamSlot,
    clock: Clock,
    readiness: Option<Arc<Readiness<F>>>,
    ordered: bool,
    producer: Producer<TypedFrame<F>, Multi>,
    state: SourceCell<Partition<F>>,
}

impl<F: Deferrable> WorkSource<F> {
    pub(super) fn new(
        partition: usize,
        chunk_size: usize,
        timelines: usize,
        clock: Clock,
        readiness: Option<Arc<Readiness<F>>>,
        ordered: bool,
    ) -> Self {
        let queue = MpscQueue::new(chunk_size);
        Self {
            partition,
            timelines,
            downstream: DownstreamSlot::new(),
            clock,
            readiness,
            ordered,
            producer: queue.producer(),
            state: SourceCell::new(Partition {
                incoming: queue.consumer(),
                deferred: Deferred::new(timelines),
            }),
        }
    }

    /// Drops the frames still held, plainly: nothing runs and nothing is finalized. Call after [`close`](Self::close),
    /// which no visit starts after. A visit in flight holds the state, so this does nothing then and that visit
    /// does it as it leaves.
    pub(super) fn drop_held(&self) {
        if let Some(mut state) = self.state.try_enter() {
            state.incoming.drain_all(|mut frame| frame.stranded());
            state.deferred.strand();
        }
    }

    /// Ends a visit. A close that found the visit in flight left the held frames to it.
    fn leave(&self, state: SourceGuard<'_, Partition<F>>) {
        state.release_seq_cst();
        if self.downstream.is_complete() {
            self.drop_held();
        }
    }

    /// Queues `frame` on this partition. Hands it back untouched when the source is complete or the frame waits on a
    /// timeline the pool does not have.
    pub(super) fn offer(&self, frame: TypedFrame<F>) -> Result<(), TypedFrame<F>> {
        if self.downstream.is_complete() {
            return Err(frame);
        }
        if let Some(Wait::Timeline { timeline, .. }) = frame.wait()
            && timeline >= self.timelines
        {
            return Err(frame);
        }
        self.producer.offer(frame)
    }

    /// One visit: hands `out` up to `demand` frames, and reports how many.
    fn visit(
        &self,
        state: &mut Partition<F>,
        demand: u64,
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        out: &mut dyn FnMut(TypedFrame<F>),
        with_readiness: bool,
    ) -> u64 {
        let now = self.clock.now();
        let Partition { incoming, deferred } = state;
        let (mut total, stopped) = deferred.release(now, demand, stop, out);
        if stopped {
            return total;
        }
        if let Some(readiness) = self.readiness.as_ref().filter(|_| with_readiness) {
            readiness(self.partition, &mut |frame| {
                out(frame);
                total += 1;
            });
        }
        while total < demand {
            let room = demand - total;
            let taken = incoming.drain_while(
                |frame| {
                    if !self.ordered
                        && frame.is_alive()
                        && let Some(wait) = frame.wait()
                        && !frame.is_ready(now)
                    {
                        deferred.defer(frame, wait);
                        return;
                    }
                    out(frame);
                    total += 1;
                },
                |frame| {
                    // Ordered: a live front that is not ready holds its partition, and is checked before the caller's stop.
                    (self.ordered
                        && frame.is_alive()
                        && frame.wait().is_some()
                        && !frame.is_ready(now))
                        || stop(frame.as_box())
                },
                room,
            );
            if taken == 0 {
                break;
            }
        }
        total
    }
}

impl<F> WorkSource<F> {
    /// Refuses all further visits. Idempotent.
    pub(super) fn close(&self) {
        self.downstream.complete();
    }
}

impl<F> fmt::Debug for WorkSource<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkSource")
            .field("partition", &self.partition)
            .field("downstream", &self.downstream)
            .finish_non_exhaustive()
    }
}

impl<F: Deferrable> LatticeSource for WorkSource<F> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || self.downstream.is_complete() {
            return 0;
        }
        let Some(mut state) = self.state.try_enter() else {
            return 0;
        };
        let total = self.visit(
            &mut state,
            demand,
            stop,
            &mut |frame| consumer(frame.into_box()),
            false,
        );
        self.leave(state);
        total
    }

    fn request(&self, demand: u64) {
        if demand == 0 {
            return;
        }
        let Some(receiver) = self.downstream.receiver() else {
            return;
        };
        let Some(mut state) = self.state.try_enter() else {
            return;
        };
        self.visit(
            &mut state,
            demand,
            &mut |_| false,
            &mut |frame| receiver.push(frame.into_box()),
            true,
        );
        self.leave(state);
    }

    fn complete(&self) {
        self.close();
        self.drop_held();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }
}
