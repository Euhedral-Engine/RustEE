use std::collections::VecDeque;
use std::fmt;
use std::io;
use std::net::TcpStream;
use std::num::NonZeroU64;
use std::sync::atomic::{AtomicU8, Ordering};
use std::sync::{Arc, Weak};
use std::time::Duration;

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Failure, FrameBox};
use euhedral_core::generics::{
    AbstractExecutor, DownstreamSlot, LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterReason, give_up};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::Callback;
use euhedral_io::AsyncIo;

use crate::station::ReadyQueue;

use super::{HttpServerHandle, StopBarrier};

type Source = Arc<dyn LatticeSource>;

struct Sources {
    arrived: Consumer<Source, Single>,
    live: VecDeque<Option<Source>>,
}

pub(super) struct ServerDriver {
    // Drop the dedicated engine before its listeners and connections.
    io: Arc<AsyncIo>,
    register: Producer<Source, Multi>,
    sources: SourceCell<Sources>,
    ready: ReadyQueue,
}

impl ServerDriver {
    pub(super) fn new(io: Arc<AsyncIo>) -> Arc<Self> {
        let (_, register, arrived) = MpscQueue::with_pool_and_handles(16, 2);
        let driver = Arc::new(Self {
            io,
            register,
            sources: SourceCell::new(Sources {
                arrived,
                live: VecDeque::from([None]),
            }),
            ready: ReadyQueue::new(),
        });
        driver
            .io
            .clone()
            .add_downstream(Arc::new(DriverReceiver(Arc::downgrade(&driver))));
        driver
    }

    pub(super) fn io(&self) -> &Arc<AsyncIo> {
        &self.io
    }

    pub(super) fn add(self: &Arc<Self>, source: Source) {
        source
            .clone()
            .add_downstream(Arc::new(DriverReceiver(Arc::downgrade(self))));
        let _ = self.register.offer(source);
    }

    fn cancel_and_reap(&self) {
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

    fn can_retire(&self, barrier: &StopBarrier) -> bool {
        if self.ready.has_ready() || self.io.pending() != 0 {
            return false;
        }
        if barrier.closing.load(Ordering::SeqCst) {
            barrier.try_complete();
        }
        barrier.is_complete()
    }

    fn retire(self: &Arc<Self>, barrier: &StopBarrier) {
        if let Some(sockets) = barrier.handoff() {
            *sockets.driver.enter() = Some(Arc::clone(self));
        } else {
            self.io.complete();
        }
        barrier.driver_retired.store(true, Ordering::Release);
    }

    fn visit(&self, budget: u64, emit: &mut dyn FnMut(FrameBox)) -> u64 {
        let mut count = self.ready.pull_items(emit, &mut |_| false, budget);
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
            count += self.ready.pull_items(emit, &mut |_| false, budget - count);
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
            let _ = driver.ready.offer(frame);
        }
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

const REGISTERING: u8 = 0;
const ATTACHED: u8 = 1;
const COMPLETE: u8 = 2;
const RETIRED: u8 = 3;

struct AttachedDriver {
    driver: Arc<ServerDriver>,
    barrier: Arc<StopBarrier>,
    downstream: DownstreamSlot,
    state: AtomicU8,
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
        self.driver.ready.pull_items(consumer, stop, demand)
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
        if self.state.swap(COMPLETE, Ordering::AcqRel) == ATTACHED {
            self.driver.io.complete();
            self.barrier.complete();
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

/// Owns the caller-thread driver of a running HTTP server.
///
/// Dropping an active driver can block until its pending kernel operations have been canceled and
/// reaped. Use the server handle and keep driving for a graceful stop or socket detach.
pub struct ManualHttpServer {
    pub(super) handle: HttpServerHandle,
    pub(super) driver: Option<Arc<ServerDriver>>,
}

impl fmt::Debug for ManualHttpServer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ManualHttpServer")
            .field("handle", &self.handle)
            .finish_non_exhaustive()
    }
}

impl Drop for ManualHttpServer {
    fn drop(&mut self) {
        let Some(driver) = self.driver.take() else {
            return;
        };
        let handle = &self.handle.inner;
        let barrier = &handle.barrier;
        barrier.abandon();
        barrier.begin_stop();
        handle.control.stop_manual();
        barrier.release_start_sentinel();
        driver.cancel_and_reap();

        let executor = DefaultExecutor::new();
        while !driver.can_retire(barrier) {
            let driven = driver.visit(u64::MAX, &mut |frame| {
                if handle.control.is_request_frame(&frame) {
                    give_up(
                        frame,
                        driver.io.options().dead_letters.as_ref(),
                        DeadLetterReason::SourceDropped,
                    );
                } else {
                    executor.run(frame);
                }
            });
            if driven == 0 && !driver.can_retire(barrier) {
                wait_for_shutdown_progress();
            }
        }
        driver.retire(barrier);
    }
}

#[expect(
    clippy::disallowed_methods,
    reason = "LIFECYCLE(http-manual-drop): wait only during caller-owned shutdown"
)]
fn wait_for_shutdown_progress() {
    std::thread::sleep(Duration::from_millis(1));
}

impl ManualHttpServer {
    /// Returns the thread-safe server handle.
    pub fn handle(&self) -> &HttpServerHandle {
        &self.handle
    }

    /// Visits the server sources and runs at most `budget` frames on the calling thread.
    ///
    /// An empty visit can occur while operations or deadlines are pending. The caller
    /// schedules the next visit.
    pub fn drive(&mut self, budget: NonZeroU64) -> u64 {
        let Some(driver) = &self.driver else {
            return 0;
        };
        let barrier = &self.handle.inner.barrier;
        let executor = DefaultExecutor::new();
        let count = driver.visit(budget.get(), &mut |frame| executor.run(frame));
        if driver.can_retire(barrier) {
            driver.retire(barrier);
            self.driver = None;
        }
        count
    }

    /// Adopts an already-connected TCP stream using this server's TCP configuration.
    ///
    /// Returns the socket to the caller if admission is refused.
    pub fn adopt_tcp(&mut self, stream: TcpStream) -> Result<(), (io::Error, TcpStream)> {
        self.handle.inner.control.adopt_tcp(stream)
    }

    /// Gives this server's drive to `lattice`, preserving its sockets and pending work.
    ///
    /// On refusal, returns the driver for continued manual use.
    pub fn attach(
        mut self,
        lattice: &Arc<ControlPlaneLattice>,
    ) -> Result<HttpServerHandle, (io::Error, Self)> {
        let Some(driver) = &self.driver else {
            return Err((
                io::Error::new(io::ErrorKind::NotConnected, "the HTTP server has detached"),
                self,
            ));
        };
        let source = Arc::new(AttachedDriver {
            driver: Arc::clone(driver),
            barrier: self.handle.inner.barrier.clone(),
            downstream: DownstreamSlot::new(),
            state: AtomicU8::new(REGISTERING),
        });
        if let Err(error) = lattice.add_upstream(source.clone()) {
            return Err((io::Error::other(error), self));
        }
        if source
            .state
            .compare_exchange(REGISTERING, ATTACHED, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return Err((
                io::Error::other("the lattice closed during attachment"),
                self,
            ));
        }
        self.driver = None;
        Ok(self.handle.clone())
    }
}

#[cfg(test)]
#[path = "../../tests/unit/server_manual.rs"]
mod tests;
