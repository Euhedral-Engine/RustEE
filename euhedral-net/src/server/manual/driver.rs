//! Visits registered sources and translates lattice demand into driver visits.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::{Arc, Weak};
use std::time::Duration;

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    AbstractExecutor, DownstreamSlot, LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell,
};
use euhedral_core::impls::{DefaultExecutor, FrameManager, Recycler};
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
        barrier.mark_retired();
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
        self.visit_while(budget, emit, || true)
    }

    fn visit_while(
        &self,
        budget: u64,
        emit: &mut dyn FnMut(FrameBox),
        active: impl Fn() -> bool,
    ) -> u64 {
        let mut count = self.pull_ready(emit, &mut |_| !active(), budget);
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
            if count == budget || !active() {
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
            count += self.pull_ready(emit, &mut |_| !active(), budget - count);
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

const REGISTERING: u8 = 0;
const ATTACHED: u8 = 1;
const COMPLETE: u8 = 2;
const RETIRED: u8 = 3;
const PAUSED: u8 = 4;

// Only this attachment's visits can issue dispatches. A claim excludes the last
// visit from reclaim, and a shared reference outlives each payload's finalizer.
#[derive(Default)]
struct Dispatch {
    pool: FrameManager<(), Delivery>,
    lost: Arc<AtomicBool>,
}

impl Dispatch {
    fn wrap(&mut self, mut payload: FrameBox) -> FrameBox {
        let mut frame = self.pool.get().unwrap_or_else(|| {
            TypedFrame::new(
                FrameHeader::new(0),
                Delivery {
                    payload: None,
                    lost: None,
                    recycler: self.pool.recycler(),
                },
            )
        });
        std::mem::swap(frame.header_mut(), payload.header_mut());
        frame.payload = Some(payload);
        frame.lost = Some(self.lost.clone());
        frame.into_box()
    }
}

struct Delivery {
    payload: Option<FrameBox>,
    lost: Option<Arc<AtomicBool>>,
    recycler: Recycler<Self>,
}

impl Drop for Delivery {
    fn drop(&mut self) {
        // A hard lattice clear can discard a staged frame without any finalizer.
        if let Some(lost) = &self.lost {
            lost.store(true, Ordering::Release);
        }
    }
}

impl Delivery {
    fn run(&mut self, header: &mut FrameHeader) {
        let mut payload = self.payload.take().expect("one payload per dispatch");
        std::mem::swap(payload.header_mut(), header);
        DefaultExecutor::new().run(payload);
    }
}

impl Frame for Delivery {
    fn execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError> {
        self.run(header);
        Ok(())
    }

    fn do_finally(mut frame: TypedFrame<Self>) {
        let (header, delivery) = frame.parts_mut();
        if delivery.payload.is_some() {
            // A dead envelope skipped execution. Restore the original kill switch
            // so the executor finalizes the dead payload without executing it.
            if header.is_alive() {
                return;
            }
            delivery.run(header);
        }
        let flight = delivery.lost.take();
        Recycler::recycle_owned(frame, |frame| Some(&frame.recycler));
        drop(flight);
    }
}

pub(in crate::server) struct AttachedDriver {
    driver: Arc<ServerDriver>,
    barrier: Arc<StopBarrier>,
    downstream: DownstreamSlot,
    state: AtomicU8,
    dispatch: Option<SourceCell<Dispatch>>,
}

impl AttachedDriver {
    pub(super) fn fixed(driver: Arc<ServerDriver>, barrier: Arc<StopBarrier>) -> Self {
        Self {
            driver,
            barrier,
            downstream: DownstreamSlot::new(),
            state: AtomicU8::new(REGISTERING),
            dispatch: None,
        }
    }

    pub(super) fn live(driver: Arc<ServerDriver>, barrier: Arc<StopBarrier>) -> Self {
        Self {
            dispatch: Some(SourceCell::default()),
            ..Self::fixed(driver, barrier)
        }
    }

    pub(super) fn supports_live_detach(&self) -> bool {
        self.dispatch.is_some()
    }

    pub(super) fn activate(&self) -> bool {
        // Exclude the first live visit until the dedicated engine covers pending I/O.
        let visit = self.dispatch.as_ref().map(SourceCell::enter);
        if self
            .state
            .compare_exchange(REGISTERING, ATTACHED, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return false;
        }
        if visit.is_some() {
            self.driver.io.preserve_socket_operations_on_thread_exit();
        }
        true
    }

    pub(super) fn pause(&self) -> bool {
        !self.barrier.stop_started()
            && self
                .state
                .compare_exchange(ATTACHED, PAUSED, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
    }

    pub(super) fn resume(&self) {
        let _ = self
            .state
            .compare_exchange(PAUSED, ATTACHED, Ordering::AcqRel, Ordering::Acquire);
    }

    pub(super) fn interrupted(&self) -> bool {
        self.state.load(Ordering::Acquire) != PAUSED
            || self.barrier.stop_started()
            || self
                .dispatch
                .as_ref()
                .and_then(SourceCell::try_enter)
                .is_some_and(|dispatch| dispatch.lost.load(Ordering::Acquire))
    }

    pub(super) fn reclaim(&self) -> Option<Arc<ServerDriver>> {
        let mut dispatch = self.dispatch.as_ref()?.try_enter()?;
        // Only a visit can clone this reference. Exclusive access proves that
        // every dispatched payload has finished or was dropped by the lattice.
        let lost = Arc::get_mut(&mut dispatch.lost)?;
        if *lost.get_mut() || self.barrier.stop_started() {
            return None;
        }
        self.state
            .compare_exchange(PAUSED, RETIRED, Ordering::AcqRel, Ordering::Acquire)
            .ok()?;
        drop(dispatch);
        self.downstream.complete_and_fire();
        Some(self.driver.clone())
    }

    fn active(&self) -> bool {
        self.state.load(Ordering::Acquire) == ATTACHED
    }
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
        if !self.active() {
            return 0;
        }
        let Some(dispatch) = &self.dispatch else {
            return self.driver.pull_ready(consumer, stop, demand);
        };
        let Some(mut visit) = dispatch.try_enter() else {
            return 0;
        };
        if !self.active() {
            return 0;
        }
        self.driver.pull_ready(
            &mut |frame| consumer(visit.wrap(frame)),
            &mut |frame| !self.active() || stop(frame) || !self.active(),
            demand,
        )
    }

    fn request(&self, demand: u64) {
        if demand == 0 {
            return;
        }
        match self.state.load(Ordering::Acquire) {
            ATTACHED => {}
            PAUSED if self.barrier.stop_started() => self.resume(),
            _ => return,
        }
        let Some(receiver) = self.downstream.fast_receiver() else {
            return;
        };
        // Hold the visit through the retirement check. A worker that observed
        // ATTACHED just before the pause must recheck it under this claim.
        let mut visit = None;
        if let Some(dispatch) = &self.dispatch {
            let Some(claim) = dispatch.try_enter() else {
                return;
            };
            if !self.active() {
                return;
            }
            let dispatch = visit.insert(claim);
            self.driver.visit_while(
                demand,
                &mut |frame| receiver.push(dispatch.wrap(frame)),
                || self.active(),
            );
        } else {
            self.driver.visit(demand, &mut |frame| receiver.push(frame));
        }
        if self.driver.can_retire(&self.barrier)
            && self
                .state
                .compare_exchange(ATTACHED, RETIRED, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
        {
            self.downstream.complete_and_fire();
            self.driver.retire(&self.barrier);
        }
        drop(visit);
    }

    fn complete(&self) {
        let closing =
            self.state
                .try_update(Ordering::AcqRel, Ordering::Acquire, |state| match state {
                    REGISTERING | ATTACHED | PAUSED => Some(COMPLETE),
                    _ => None,
                });
        match closing {
            Ok(ATTACHED | PAUSED) => {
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
