//! Visits registered sources and translates lattice demand into driver visits.

use euhedral_core::{generics::AbstractExecutor, impls::DefaultExecutor};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Arc, Weak};
use std::time::Duration;

use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{
    DownstreamSlot, LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell,
};
use euhedral_core::ingest::{DeadLetterReason, give_up};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::Callback;
use euhedral_io::AsyncIo;

use crate::station::ReadyQueue;

use super::super::StopBarrier;

type Source = Arc<dyn LatticeSource>;

struct Sources {
    arrived: Consumer<Source, Single>,
    live: VecDeque<Option<Source>>,
}

pub(in crate::server) struct ServerDriver {
    // Drop the dedicated engine before its listeners and connections.
    pub(super) io: Arc<AsyncIo>,
    register: Producer<Source, Multi>,
    sources: SourceCell<Sources>,
    ready: ReadyQueue,
    discarding: AtomicBool,
}

impl ServerDriver {
    pub(in crate::server) fn new(io: Arc<AsyncIo>) -> Arc<Self> {
        let (_, register, arrived) = MpscQueue::with_pool_and_handles(16, 2);
        let driver = Arc::new(Self {
            io,
            register,
            sources: SourceCell::new(Sources {
                arrived,
                live: VecDeque::from([None]),
            }),
            ready: ReadyQueue::new(),
            discarding: AtomicBool::new(false),
        });
        driver
            .io
            .clone()
            .add_downstream(Arc::new(DriverReceiver(Arc::downgrade(&driver))));
        driver
    }

    pub(in crate::server) fn io(&self) -> &Arc<AsyncIo> {
        &self.io
    }

    pub(in crate::server) fn add(self: &Arc<Self>, source: Source) {
        source
            .clone()
            .add_downstream(Arc::new(DriverReceiver(Arc::downgrade(self))));
        let _ = self.register.offer(source);
    }

    pub(super) fn cancel_and_reap(&self) {
        self.io.kill_all_and_complete();
        let executor = DefaultExecutor::new();
        while !self.io.is_complete() {
            let reaped = self.io.reap();
            let delivered =
                self.io
                    .pull(&mut |frame| executor.run(frame), &mut |_| false, u64::MAX);
            if reaped == 0 && delivered == 0 && !self.io.is_complete() {
                wait_for_shutdown_progress();
            }
        }
    }

    pub(super) fn can_retire(&self, barrier: &StopBarrier) -> bool {
        if self.ready.has_ready() || self.io.pending() != 0 {
            return false;
        }
        if barrier.closing.load(Ordering::SeqCst) {
            barrier.try_complete();
        }
        barrier.is_complete()
    }

    pub(super) fn retire(self: &Arc<Self>, barrier: &StopBarrier) {
        if let Some(sockets) = barrier.handoff() {
            *sockets.driver.enter() = Some(Arc::clone(self));
        } else {
            self.io.complete();
        }
        barrier.driver_retired.store(true, Ordering::Release);
    }

    fn close_relay(&self) {
        self.discarding.store(true, Ordering::SeqCst);
        self.ready.close_now();
    }

    fn discard_relay(&self) {
        if self.discarding.load(Ordering::SeqCst) {
            self.ready
                .discard_items(&mut |frame| give_up(frame, None, DeadLetterReason::SourceDropped));
        }
    }

    fn pull_ready(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let mut delivered = 0;
        self.ready.pull_items(
            &mut |frame| {
                if self.discarding.load(Ordering::SeqCst) {
                    give_up(frame, None, DeadLetterReason::SourceDropped);
                } else {
                    consumer(frame);
                    delivered += 1;
                }
            },
            &mut |frame| !self.discarding.load(Ordering::SeqCst) && stop(frame),
            demand,
        );
        self.discard_relay();
        delivered
    }

    pub(super) fn visit(&self, budget: u64, emit: &mut dyn FnMut(FrameBox)) -> u64 {
        let mut count = self.pull_ready(emit, &mut |_| false, budget);
        let Some(mut sources) = self.sources.try_enter() else {
            return count;
        };
        for _ in 0..budget {
            let Some(source) = sources.arrived.poll() else {
                break;
            };
            sources.live.push_back(Some(source));
        }
        let rounds = sources.live.len();
        for _ in (0..rounds).take(usize::try_from(budget).unwrap_or(usize::MAX)) {
            if count == budget {
                break;
            }
            let source = sources.live.pop_front().expect("one visit per source");
            match source {
                Some(source) if !source.is_complete() => {
                    source.request(1);
                    sources.live.push_back(Some(source));
                }
                Some(_) => {}
                None => {
                    self.io.request(1);
                    sources.live.push_back(None);
                }
            }
            count += self.pull_ready(emit, &mut |_| false, budget - count);
        }
        count
    }
}

struct DriverReceiver(Weak<ServerDriver>);

impl LatticeTerminal for DriverReceiver {
    fn add_upstream(&self, _source: Source) {}
}

impl LatticeReceiver for DriverReceiver {
    fn push(&self, frame: FrameBox) {
        if let Some(driver) = self.0.upgrade() {
            if let Err(frame) = driver.ready.offer_with_discard_handoff(frame) {
                give_up(frame, None, DeadLetterReason::SourceDropped);
            }
            driver.discard_relay();
        } else {
            give_up(frame, None, DeadLetterReason::SourceDropped);
        }
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

pub(super) const REGISTERING: u8 = 0;
pub(super) const ATTACHED: u8 = 1;
const COMPLETE: u8 = 2;
const RETIRED: u8 = 3;

pub(super) struct AttachedDriver {
    pub(super) driver: Arc<ServerDriver>,
    pub(super) barrier: Arc<StopBarrier>,
    pub(super) downstream: DownstreamSlot,
    pub(super) state: AtomicU8,
}

impl LatticeSource for AttachedDriver {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if self.state.load(Ordering::Acquire) != ATTACHED {
            return 0;
        }
        self.driver.pull_ready(consumer, stop, demand)
    }

    fn request(&self, demand: u64) {
        if demand > 0
            && self.state.load(Ordering::Acquire) == ATTACHED
            && let Some(receiver) = self.downstream.fast_receiver()
        {
            self.driver.visit(demand, &mut |frame| receiver.push(frame));
            if self.driver.can_retire(&self.barrier)
                && self
                    .state
                    .compare_exchange(ATTACHED, RETIRED, Ordering::AcqRel, Ordering::Acquire)
                    .is_ok()
            {
                self.downstream.complete_and_fire();
                self.driver.retire(&self.barrier);
            }
        }
    }

    fn complete(&self) {
        let closing =
            self.state
                .try_update(Ordering::AcqRel, Ordering::Acquire, |state| match state {
                    REGISTERING | ATTACHED => Some(COMPLETE),
                    _ => None,
                });
        match closing {
            Ok(ATTACHED) => {
                self.driver.close_relay();
                self.barrier.complete();
                self.driver.discard_relay();
                self.driver.io.complete();
            }
            Ok(REGISTERING) => {}
            _ => return,
        }
        self.downstream.complete_and_fire();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

#[expect(
    clippy::disallowed_methods,
    reason = "LIFECYCLE(http-manual-drop): wait only during caller-owned shutdown"
)]
pub(super) fn wait_for_shutdown_progress() {
    std::thread::sleep(Duration::from_millis(1));
}
