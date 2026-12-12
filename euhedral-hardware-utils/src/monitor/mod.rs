//! Resource-pressure monitoring (upstream `monitor` package and `monitor.internal`).
//!
//! A [`ResourceMonitor`] polls a platform provider on a fixed cadence, turns the samples into a
//! smoothed [`HardwareUtilization`], keeps a [`TopologyMapper`] in step with the effective CPUs and
//! hands each result to its listeners on a dedicated thread.

mod compat;
mod dispatcher;
pub(crate) mod engine;
pub(crate) mod pressure;
pub mod sampling;
mod thread_usage;
pub mod utilization;

pub use dispatcher::ListenerId;
pub use thread_usage::ThreadUsage;
pub use utilization::{
    CoreSnapshot, CpuSnapshot, HardwareUtilization, HardwareUtilizationParts, SocketSnapshot,
    SystemSnapshot, UtilizationError,
};

use crate::topology::TopologyMapper;
use compat::LegacyAdapter;
use dispatcher::LatestValueDispatcher;
use engine::SampleStateEngine;
use euhedral_data_structures::sync::{ClaimCell, HotScope, LifecycleMutex};
use pressure::PressureState;
use sampling::{DetailedSnapshotProvider, SystemSnapshotProvider};
use std::cell::RefCell;
use std::fmt;
use std::mem;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr;
use std::sync::atomic::{AtomicPtr, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::thread::{self, JoinHandle, Thread, ThreadId};
use std::time::{Duration, Instant};

/// The default polling cadence.
pub const DEFAULT_PERIOD: Duration = Duration::from_millis(200);

/// A monotonic nanosecond clock (upstream `MonotonicClock`). Only differences between readings are
/// meaningful.
pub trait MonotonicClock: Send + Sync {
    fn now_ns(&self) -> i64;
}

/// The process's monotonic clock: nanoseconds since the first reading.
#[derive(Clone, Copy, Debug, Default)]
pub struct SystemClock;

impl MonotonicClock for SystemClock {
    fn now_ns(&self) -> i64 {
        monotonic_now_ns()
    }
}

/// [`SystemClock`]'s reading; providers use it to timestamp their signals.
pub fn monotonic_now_ns() -> i64 {
    static EPOCH: OnceLock<Instant> = OnceLock::new();
    let elapsed = EPOCH.get_or_init(Instant::now).elapsed();
    i64::try_from(elapsed.as_nanos()).unwrap_or(i64::MAX)
}

/// One reading from this platform's legacy snapshot provider (upstream
/// `SystemInfo.getSystemSnapshot()`). `None` on an unsupported platform or when the read failed.
///
/// Each calling thread keeps its own provider lazily initialized on first use, so concurrent
/// callers never contend on a shared lock; monitors own their own providers separately.
pub fn system_snapshot() -> Option<SystemSnapshot> {
    thread_local! {
        static PROVIDER: RefCell<Option<Option<Box<dyn SystemSnapshotProvider>>>> =
            const { RefCell::new(None) };
    }
    match PROVIDER.try_with(|cell| {
        let mut guard = cell.borrow_mut();
        let provider = guard
            .get_or_insert_with(crate::platform::snapshot_provider)
            .as_mut()?;
        provider.snapshot()
    }) {
        Ok(snapshot) => snapshot,
        Err(_) => crate::platform::snapshot_provider()?.snapshot(),
    }
}

/// Why a monitor could not be built or started.
#[derive(Debug)]
pub enum MonitorError {
    /// The period is zero or does not fit in `i64` nanoseconds.
    InvalidPeriod(Duration),
    /// This platform has no resource provider.
    Unsupported,
    /// The monitor was closed.
    Closed,
    /// A monitor thread could not be spawned.
    Spawn(std::io::Error),
}

impl fmt::Display for MonitorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MonitorError::InvalidPeriod(period) => write!(f, "invalid sample period {period:?}"),
            MonitorError::Unsupported => {
                write!(
                    f,
                    "resource sampling is unavailable on {}",
                    crate::util::OsName::current()
                )
            }
            MonitorError::Closed => f.write_str("the monitor is closed"),
            MonitorError::Spawn(error) => write!(f, "failed to spawn a monitor thread: {error}"),
        }
    }
}

impl std::error::Error for MonitorError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            MonitorError::Spawn(error) => Some(error),
            _ => None,
        }
    }
}

/// A monitor's lifecycle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum MonitorState {
    /// Built, never started.
    New = 0,
    /// The poller is starting.
    Starting = 1,
    Running = 2,
    /// Stopped; [`ResourceMonitor::start`] resumes.
    Stopped = 3,
    /// Shutting down; no further results are published.
    Closing = 4,
    Closed = 5,
}

impl MonitorState {
    fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::New),
            1 => Some(Self::Starting),
            2 => Some(Self::Running),
            3 => Some(Self::Stopped),
            4 => Some(Self::Closing),
            5 => Some(Self::Closed),
            _ => None,
        }
    }
}

/// Bit layout of [`Shared::lifecycle`]:
/// - bits `0..3`: [`MonitorState`] discriminant (`0..=5`)
/// - bit `3`: `coalesced_read` (set by `stop`; the poller takes one fresh reading while `Stopped`)
/// - bit `4`: `reset_counters` (set by `start` after `Stopped`; consumed by the next tick)
/// - bit `5`: `poller_alive` (set before spawning the poller, cleared in [`PollerExit::drop`])
/// - bits `8..64`: count of evaluations currently in flight
const STATE_MASK: u64 = 0b111;
const COALESCED_READ_BIT: u64 = 1 << 3;
const RESET_COUNTERS_BIT: u64 = 1 << 4;
const POLLER_ALIVE_BIT: u64 = 1 << 5;
const EVALUATING_SHIFT: u32 = 8;
const EVALUATING_UNIT: u64 = 1 << EVALUATING_SHIFT;

#[inline]
fn decode_state(raw: u64) -> MonitorState {
    MonitorState::from_u8((raw & STATE_MASK) as u8)
        .expect("lifecycle state bits always encode a valid MonitorState")
}

#[inline]
fn with_state(raw: u64, state: MonitorState) -> u64 {
    (raw & !STATE_MASK) | (state as u64)
}

#[inline]
fn decode_evaluating(raw: u64) -> u64 {
    raw >> EVALUATING_SHIFT
}

#[inline]
fn decode_poller_alive(raw: u64) -> bool {
    raw & POLLER_ALIVE_BIT != 0
}

type TopologyUpdate = Box<dyn Fn(&HardwareUtilization) + Send + Sync>;

struct Evaluation {
    provider: Box<dyn DetailedSnapshotProvider>,
    engine: SampleStateEngine,
    pressure: PressureState,
    failures: u64,
}

struct Shared {
    id: u64,
    period_ns: i64,
    clock: Arc<dyn MonotonicClock>,
    /// Whether the poller parks until each tick's deadline; tests with a synthetic clock tick
    /// without waiting.
    paced: bool,
    update_topology: TopologyUpdate,
    /// Packed lifecycle state, flags, and in-flight evaluation count.
    lifecycle: AtomicU64,
    /// Set once when the poller thread starts so `start`, `stop`, and `close` can unpark it.
    poller_thread: OnceLock<Thread>,
    /// Cold shutdown waiters registered by `close_within`; never touched on normal ticks.
    close_waiters: LifecycleMutex<Vec<Thread>>,
    /// Per-monitor evaluation state claimed without waiting.
    evaluation: ClaimCell<Evaluation>,
    /// Single-slot wait-free mailbox for the latest utilization produced on the tick path.
    ///
    /// Written only while holding the `evaluation` claim and drained only while holding `last`, so
    /// every swap transfers exclusive `Box` ownership and `last` advances monotonically.
    latest_pending: AtomicPtr<Arc<HardwareUtilization>>,
    /// Cold latest utilization cache drained from `latest_pending` by `utilization()`; never
    /// touched by the tick path.
    last: LifecycleMutex<Option<Arc<HardwareUtilization>>>,
    dispatcher: LatestValueDispatcher<Arc<HardwareUtilization>>,
}

impl Drop for Shared {
    fn drop(&mut self) {
        let raw = *self.latest_pending.get_mut();
        if !raw.is_null() {
            // SAFETY: `&mut self` guarantees exclusive access, and any non-null pointer in
            // `latest_pending` came from `Box::into_raw` in `publish_utilization`.
            drop(unsafe { Box::from_raw(raw) });
        }
    }
}

thread_local! {
    /// The monitors whose evaluation this thread is running, so a call back into one of them from
    /// its provider or topology update does not wait on itself.
    static EVALUATING: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
}

/// Ensures an in-flight evaluation always pops its thread-local marker and decrements the
/// lifecycle counter even on unwind.
struct EvaluationGuard<'a> {
    shared: &'a Shared,
}

impl Drop for EvaluationGuard<'_> {
    fn drop(&mut self) {
        let _ = EVALUATING.try_with(|stack| {
            let mut stack = stack.borrow_mut();
            if let Some(index) = stack.iter().rposition(|&id| id == self.shared.id) {
                stack.remove(index);
            }
        });
        self.shared.end_evaluation();
    }
}

/// Removes a waiter's thread handle from `close_waiters` when `close_within` returns or unwinds.
struct CloseWaiterGuard<'a> {
    shared: &'a Shared,
    id: ThreadId,
}

impl Drop for CloseWaiterGuard<'_> {
    fn drop(&mut self) {
        let mut waiters = self.shared.close_waiters.lock();
        waiters.retain(|thread| thread.id() != self.id);
    }
}

impl Shared {
    fn state(&self) -> MonitorState {
        decode_state(self.lifecycle.load(Ordering::Acquire))
    }

    fn unpark_poller(&self) {
        if let Some(thread) = self.poller_thread.get() {
            thread.unpark();
        }
    }

    fn wake_close_waiters(&self) {
        let waiters = mem::take(&mut *self.close_waiters.lock());
        for waiter in waiters {
            waiter.unpark();
        }
    }

    /// Publishes the latest utilization into the wait-free mailbox, dropping any superseded box.
    ///
    /// Must be called while holding the `evaluation` claim so publications arrive in order.
    fn publish_utilization(&self, utilization: Arc<HardwareUtilization>) {
        let raw = Box::into_raw(Box::new(utilization));
        let old = self.latest_pending.swap(raw, Ordering::AcqRel);
        if !old.is_null() {
            // SAFETY: Every non-null pointer in `latest_pending` came from `Box::into_raw` here,
            // and `swap` transferred exclusive ownership of `old` to this thread.
            drop(unsafe { Box::from_raw(old) });
        }
    }

    /// Cold read: drains any pending utilization from `latest_pending` into `last` and clones it.
    fn read_last(&self) -> Option<Arc<HardwareUtilization>> {
        let mut last = self.last.lock();
        let raw = self.latest_pending.swap(ptr::null_mut(), Ordering::AcqRel);
        if !raw.is_null() {
            // SAFETY: Every non-null pointer in `latest_pending` came from `Box::into_raw` in
            // `publish_utilization`, and `swap` transferred exclusive ownership of `raw` to this
            // thread while `self.last` serializes all readers.
            *last = Some(*unsafe { Box::from_raw(raw) });
        }
        last.clone()
    }

    fn in_evaluation(&self) -> bool {
        EVALUATING
            .try_with(|stack| stack.borrow().contains(&self.id))
            .unwrap_or(false)
    }

    /// Whether the caller would wait on itself: the poller, a listener, or code inside an evaluation.
    fn is_own_thread(&self) -> bool {
        self.poller_thread
            .get()
            .is_some_and(|thread| thread.id() == thread::current().id())
            || self.dispatcher.is_dispatch_thread()
            || self.in_evaluation()
    }

    fn fully_closed(&self) -> bool {
        let raw = self.lifecycle.load(Ordering::SeqCst);
        decode_state(raw) == MonitorState::Closed
            && !decode_poller_alive(raw)
            && self.dispatcher.is_closed()
    }

    fn begin_close(self: &Arc<Self>) {
        if !self.claim_close() {
            return;
        }
        self.unpark_poller();
        let weak = Arc::downgrade(self);
        self.dispatcher.begin_close(Some(Box::new(move || {
            if let Some(shared) = weak.upgrade() {
                shared.wake_close_waiters();
            }
        })));
        self.wake_close_waiters();
    }

    /// Starts the shutdown without a lock or a wait, for the last handle's drop: nobody is left to
    /// wake, and the poller and the dispatch thread finish on their own.
    fn begin_close_detached(&self) {
        if self.claim_close() {
            self.unpark_poller();
            self.dispatcher.close_detached();
        }
    }

    /// Atomically moves any non-closing state to `Closing` (or straight to `Closed` when no
    /// evaluation is in flight). Only the thread that wins starts the dispatcher shutdown.
    fn claim_close(&self) -> bool {
        self.lifecycle
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |raw| {
                if matches!(
                    decode_state(raw),
                    MonitorState::Closing | MonitorState::Closed
                ) {
                    return None;
                }
                let next_state = if decode_evaluating(raw) == 0 {
                    MonitorState::Closed
                } else {
                    MonitorState::Closing
                };
                Some(with_state(raw, next_state))
            })
            .is_ok()
    }

    /// Takes one sample and publishes it unless the monitor is closing (upstream
    /// `evaluateAndPublish`). A panicking provider is logged and its state discarded; the monitor
    /// keeps running.
    ///
    /// The reading after a stop (`tick == false`) only refreshes [`ResourceMonitor::utilization`]:
    /// it never reaches listeners and leaves a pending counter reset to the next tick, even when a
    /// restart overtakes it.
    fn evaluate_and_publish(&self, tick: bool) {
        if self.begin_evaluation() {
            self.run_counted_evaluation(tick);
        }
    }

    /// Counts an evaluation as in flight, or returns `false` when the monitor is closing.
    fn begin_evaluation(&self) -> bool {
        self.lifecycle
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |raw| {
                if matches!(
                    decode_state(raw),
                    MonitorState::Closing | MonitorState::Closed
                ) {
                    return None;
                }
                debug_assert!(
                    raw < u64::MAX - EVALUATING_UNIT,
                    "evaluating count overflow"
                );
                Some(raw + EVALUATING_UNIT)
            })
            .is_ok()
    }

    /// Decrements the in-flight evaluation count and moves `Closing` to `Closed` once the last
    /// evaluation finishes.
    fn end_evaluation(&self) {
        let prev = self
            .lifecycle
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |raw| {
                debug_assert!(raw >= EVALUATING_UNIT, "evaluating count underflow");
                let mut next = raw - EVALUATING_UNIT;
                if decode_state(next) == MonitorState::Closing && decode_evaluating(next) == 0 {
                    next = with_state(next, MonitorState::Closed);
                }
                Some(next)
            })
            .expect("closure always returns Some");
        if decode_state(prev) == MonitorState::Closing && decode_evaluating(prev) == 1 {
            // One-shot cold shutdown wakeup; leave any hot scope before touching `close_waiters`.
            let _cold = HotScope::leave();
            self.wake_close_waiters();
        }
    }

    /// Runs an evaluation already counted in `lifecycle`. If another evaluation currently holds
    /// the [`ClaimCell`], coalesces and returns immediately without waiting.
    fn run_counted_evaluation(&self, tick: bool) {
        let _guard = EvaluationGuard { shared: self };
        let _ = EVALUATING.try_with(|stack| stack.borrow_mut().push(self.id));
        let Some(mut evaluation) = self.evaluation.try_claim() else {
            return;
        };
        if tick {
            // Consume `reset_counters` only after winning the claim so a contended attempt never
            // drops a pending baseline reset.
            let prev = self
                .lifecycle
                .fetch_and(!RESET_COUNTERS_BIT, Ordering::AcqRel);
            if prev & RESET_COUNTERS_BIT != 0 {
                evaluation.engine.reset_counter_state();
            }
        }
        let outcome = catch_unwind(AssertUnwindSafe(|| self.evaluate(&mut evaluation, tick)));
        if outcome.is_err() {
            evaluation.engine.clear_all();
            evaluation.pressure.clear();
            evaluation.failures += 1;
            if evaluation.failures == 1 {
                log::warn!("resource monitor evaluation panicked; continuing with the next tick");
            } else {
                log::debug!(
                    "resource monitor evaluation panicked again (failure #{})",
                    evaluation.failures
                );
            }
        }
    }

    fn evaluate(&self, evaluation: &mut Evaluation, tick: bool) {
        let poll_start_ns = self.clock.now_ns();
        if evaluation.engine.is_slow_due(poll_start_ns) {
            let slow = evaluation.provider.sample_slow(poll_start_ns);
            evaluation.engine.process_slow(poll_start_ns, slow);
        }
        let fast = evaluation.provider.sample_fast(poll_start_ns);
        let evaluation_ns = self.clock.now_ns();
        let Some(interval) = evaluation.engine.process_fast(evaluation_ns, fast.as_ref()) else {
            return;
        };
        let utilization = Arc::new(pressure::evaluate(
            &interval,
            &mut evaluation.pressure,
            evaluation_ns,
        ));
        self.publish_utilization(Arc::clone(&utilization));
        let state = self.state();
        if !matches!(state, MonitorState::Closing | MonitorState::Closed) {
            (self.update_topology)(&utilization);
            if tick && state == MonitorState::Running {
                self.dispatcher.offer(utilization);
            }
        }
    }
}

/// Polls resource usage and publishes smoothed pressure (upstream `ResourceMonitor`).
///
/// Lifecycle: [`New`](MonitorState::New) -> [`start`](Self::start) -> `Running` <-> `Stopped` ->
/// [`close`](Self::close) -> `Closed`. Dropping the monitor starts the close and returns at once, on any
/// thread: it takes no lock and does not wait, so the poller finishes on its own. Call `close` or
/// `close_timeout` first to wait for the threads.
///
/// The tick path takes no locks: lifecycle transitions use atomic CAS operations with
/// `park`/`unpark` wakeups, each monitor owns its evaluation state behind a non-blocking
/// [`ClaimCell`], and each evaluation hands its latest [`HardwareUtilization`] off through a
/// single-slot atomic pointer mailbox drained on cold [`utilization`](Self::utilization) reads.
/// Results go to listeners on a dedicated thread, latest value first: a slow listener skips
/// intermediate values rather than queueing them. Each evaluation also updates the monitor's
/// [`TopologyMapper`]. Each monitor owns its provider, so monitors never share counter intervals.
pub struct ResourceMonitor {
    shared: Arc<Shared>,
    poller: LifecycleMutex<Option<JoinHandle<()>>>,
}

impl ResourceMonitor {
    /// A monitor of this platform's resources at the default 200 ms cadence.
    pub fn new(mapper: Arc<TopologyMapper>) -> Result<Self, MonitorError> {
        Self::with_period(mapper, DEFAULT_PERIOD)
    }

    /// A monitor of this platform's resources, or [`MonitorError::Unsupported`] on a platform without
    /// a provider.
    pub fn with_period(
        mapper: Arc<TopologyMapper>,
        period: Duration,
    ) -> Result<Self, MonitorError> {
        let provider = crate::platform::detailed_provider(mapper.topology())
            .ok_or(MonitorError::Unsupported)?;
        Self::with_provider(mapper, period, provider)
    }

    /// A monitor over a caller-supplied detailed provider.
    pub fn with_provider(
        mapper: Arc<TopologyMapper>,
        period: Duration,
        provider: Box<dyn DetailedSnapshotProvider>,
    ) -> Result<Self, MonitorError> {
        let span = mapper.topology().cpu_span();
        let update: TopologyUpdate = Box::new(move |utilization| mapper.update_from(utilization));
        Self::build(span, period, provider, Arc::new(SystemClock), true, update)
    }

    /// A monitor over a legacy snapshot provider (upstream wrapped these in
    /// `SystemSnapshotCompatibilityAdapter`).
    pub fn with_legacy_provider(
        mapper: Arc<TopologyMapper>,
        period: Duration,
        provider: impl SystemSnapshotProvider + 'static,
    ) -> Result<Self, MonitorError> {
        Self::with_provider(mapper, period, Box::new(LegacyAdapter::new(provider)))
    }

    fn build(
        span: usize,
        period: Duration,
        provider: Box<dyn DetailedSnapshotProvider>,
        clock: Arc<dyn MonotonicClock>,
        paced: bool,
        update_topology: TopologyUpdate,
    ) -> Result<Self, MonitorError> {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let period_ns = i64::try_from(period.as_nanos())
            .ok()
            .filter(|&ns| ns > 0)
            .ok_or(MonitorError::InvalidPeriod(period))?;
        let span = span.max(1);
        let dispatcher = LatestValueDispatcher::new("euhedral-resource-monitor-dispatcher")
            .map_err(MonitorError::Spawn)?;
        Ok(Self {
            shared: Arc::new(Shared {
                id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
                period_ns,
                clock,
                paced,
                update_topology,
                lifecycle: AtomicU64::new(MonitorState::New as u64),
                poller_thread: OnceLock::new(),
                close_waiters: LifecycleMutex::new(Vec::new()),
                evaluation: ClaimCell::new(Evaluation {
                    provider,
                    engine: SampleStateEngine::new(span, period_ns),
                    pressure: PressureState::new(span),
                    failures: 0,
                }),
                latest_pending: AtomicPtr::new(ptr::null_mut()),
                last: LifecycleMutex::new(None),
                dispatcher,
            }),
            poller: LifecycleMutex::new(None),
        })
    }

    pub fn state(&self) -> MonitorState {
        self.shared.state()
    }

    /// Starts polling, or resumes after [`stop`](Self::stop); a no-op while running. Fails on a closed
    /// monitor, or when the polling thread cannot be spawned (the monitor stays `New` and a later call
    /// may retry).
    pub fn start(&self) -> Result<(), MonitorError> {
        loop {
            let raw = self.shared.lifecycle.load(Ordering::Acquire);
            match decode_state(raw) {
                MonitorState::Closing | MonitorState::Closed => return Err(MonitorError::Closed),
                MonitorState::Starting | MonitorState::Running => return Ok(()),
                MonitorState::Stopped => {
                    let next = (with_state(raw, MonitorState::Running) & !COALESCED_READ_BIT)
                        | RESET_COUNTERS_BIT;
                    if self
                        .shared
                        .lifecycle
                        .compare_exchange_weak(raw, next, Ordering::SeqCst, Ordering::Acquire)
                        .is_ok()
                    {
                        self.shared.unpark_poller();
                        return Ok(());
                    }
                }
                MonitorState::New => return self.start_from_new(),
            }
        }
    }

    /// Cold path for the first start from [`MonitorState::New`]: serializes spawning the poller
    /// thread under `self.poller` so concurrent callers cannot spawn duplicates and `close_within`
    /// can always join the handle.
    #[cold]
    fn start_from_new(&self) -> Result<(), MonitorError> {
        let mut poller_slot = self.poller.lock();
        loop {
            let raw = self.shared.lifecycle.load(Ordering::Acquire);
            match decode_state(raw) {
                MonitorState::Closing | MonitorState::Closed => return Err(MonitorError::Closed),
                MonitorState::Starting | MonitorState::Running => return Ok(()),
                MonitorState::Stopped => {
                    let next = (with_state(raw, MonitorState::Running) & !COALESCED_READ_BIT)
                        | RESET_COUNTERS_BIT;
                    if self
                        .shared
                        .lifecycle
                        .compare_exchange_weak(raw, next, Ordering::SeqCst, Ordering::Acquire)
                        .is_ok()
                    {
                        self.shared.unpark_poller();
                        return Ok(());
                    }
                }
                MonitorState::New => {
                    let next = with_state(raw, MonitorState::Starting) | POLLER_ALIVE_BIT;
                    if self
                        .shared
                        .lifecycle
                        .compare_exchange_weak(raw, next, Ordering::SeqCst, Ordering::Acquire)
                        .is_err()
                    {
                        continue;
                    }
                    let shared = Arc::clone(&self.shared);
                    let spawned = thread::Builder::new()
                        .name("euhedral-resource-monitor".into())
                        .spawn(move || poll(&shared));
                    match spawned {
                        Ok(handle) => {
                            let thread = handle.thread().clone();
                            let _ = self.shared.poller_thread.set(thread.clone());
                            *poller_slot = Some(handle);
                            // Wake the poller if `stop` or `close` ran before `poller_thread` was
                            // published.
                            thread.unpark();
                            return Ok(());
                        }
                        Err(error) => {
                            let prev = self
                                .shared
                                .lifecycle
                                .try_update(Ordering::SeqCst, Ordering::SeqCst, |cur| {
                                    let mut reverted = cur & !POLLER_ALIVE_BIT;
                                    match decode_state(cur) {
                                        MonitorState::Closing | MonitorState::Closed => {
                                            if decode_state(reverted) == MonitorState::Closing
                                                && decode_evaluating(reverted) == 0
                                            {
                                                reverted =
                                                    with_state(reverted, MonitorState::Closed);
                                            }
                                        }
                                        _ => {
                                            reverted = with_state(reverted, MonitorState::New)
                                                & !COALESCED_READ_BIT
                                                & !RESET_COUNTERS_BIT;
                                        }
                                    }
                                    Some(reverted)
                                })
                                .expect("closure always returns Some");
                            if matches!(
                                decode_state(prev),
                                MonitorState::Closing | MonitorState::Closed
                            ) {
                                self.shared.wake_close_waiters();
                            }
                            return Err(MonitorError::Spawn(error));
                        }
                    }
                }
            }
        }
    }

    /// Stops publishing to listeners. The poller takes one more reading so
    /// [`utilization`](Self::utilization) is fresh, then idles until [`start`](Self::start).
    pub fn stop(&self) {
        let stopped = self
            .shared
            .lifecycle
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |raw| {
                if matches!(
                    decode_state(raw),
                    MonitorState::Starting | MonitorState::Running
                ) {
                    Some(with_state(raw, MonitorState::Stopped) | COALESCED_READ_BIT)
                } else {
                    None
                }
            })
            .is_ok();
        if stopped {
            self.shared.unpark_poller();
        }
    }

    /// Closes the monitor and waits for shutdown, unless called from a listener, from the poller or
    /// from inside an evaluation: those cannot wait for themselves, so they start the shutdown and
    /// return.
    pub fn close(&self) {
        self.close_within(None);
    }

    /// Closes the monitor, waiting at most `timeout`. Returns whether it is fully closed (its threads
    /// done). From a listener, the poller or inside an evaluation it never waits.
    pub fn close_timeout(&self, timeout: Duration) -> bool {
        self.close_within(Some(timeout))
    }

    fn close_within(&self, timeout: Option<Duration>) -> bool {
        let shared = &self.shared;
        let deadline = timeout.and_then(|timeout| Instant::now().checked_add(timeout));
        shared.begin_close();
        if shared.is_own_thread() {
            return shared.fully_closed();
        }
        let current = thread::current();
        let current_id = current.id();
        let _cleanup = CloseWaiterGuard {
            shared,
            id: current_id,
        };
        while !shared.fully_closed() {
            {
                let mut waiters = shared.close_waiters.lock();
                if !waiters.iter().any(|thread| thread.id() == current_id) {
                    waiters.push(current.clone());
                }
            }
            if shared.fully_closed() {
                break;
            }
            let wait = match (timeout, deadline) {
                (None, _) | (Some(_), None) => Duration::from_millis(50),
                (Some(_), Some(deadline)) => {
                    let remaining = deadline.saturating_duration_since(Instant::now());
                    if remaining.is_zero() {
                        return false;
                    }
                    // The dispatcher close hook and poller exit unpark this thread; the bounded
                    // wait also covers a hook that could not run because the dispatcher was dropped.
                    remaining.min(Duration::from_millis(50))
                }
            };
            #[allow(clippy::disallowed_methods, reason = "LIFECYCLE(H10)")]
            thread::park_timeout(wait);
        }
        if let Some(handle) = self.poller.lock().take() {
            let _ = handle.join();
        }
        true
    }

    /// Registers a listener for each published result while running.
    pub fn add_listener(
        &self,
        listener: impl Fn(&Arc<HardwareUtilization>) + Send + Sync + 'static,
    ) -> ListenerId {
        self.shared.dispatcher.add_listener(listener)
    }

    pub fn remove_listener(&self, id: ListenerId) -> bool {
        self.shared.dispatcher.remove_listener(id)
    }

    /// The latest result.
    ///
    /// Cold read path: takes a lifecycle lock to drain any pending publication from the lock-free
    /// tick mailbox and clone the latest `Arc`. Tick evaluations never touch this lock. Before the
    /// first published result, a `New` or `Stopped` monitor tries an on-demand evaluation on the
    /// calling thread without blocking: if another evaluation is already in flight, it coalesces
    /// and returns the last published value. Returns `None` when no result exists yet (for
    /// instance, the provider failed).
    pub fn utilization(&self) -> Option<Arc<HardwareUtilization>> {
        if let Some(utilization) = self.shared.read_last() {
            return Some(utilization);
        }
        let state = self.state();
        if matches!(state, MonitorState::New | MonitorState::Stopped)
            && !self.shared.in_evaluation()
        {
            self.shared.evaluate_and_publish(false);
        }
        self.shared.read_last()
    }
}

impl Drop for ResourceMonitor {
    fn drop(&mut self) {
        self.shared.begin_close_detached();
    }
}

impl fmt::Debug for ResourceMonitor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResourceMonitor")
            .field("state", &self.state())
            .field("period_ns", &self.shared.period_ns)
            .finish_non_exhaustive()
    }
}

/// Marks the poller gone on every exit path, including a panic, and closes the monitor so no caller
/// waits for a poller that no longer exists.
struct PollerExit<'a>(&'a Arc<Shared>);

impl Drop for PollerExit<'_> {
    fn drop(&mut self) {
        let shared = self.0;
        if thread::panicking() {
            log::error!("resource monitor poller terminated by a panic; closing the monitor");
        }
        shared.begin_close();
        let _ = shared
            .lifecycle
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |raw| {
                let mut next = raw & !POLLER_ALIVE_BIT;
                if decode_state(next) == MonitorState::Closing && decode_evaluating(next) == 0 {
                    next = with_state(next, MonitorState::Closed);
                }
                Some(next)
            });
        shared.wake_close_waiters();
    }
}

enum Wake {
    Tick,
    Reanchor,
    Recheck,
}

/// The polling loop: ticks on a grid anchored at start, skipping missed points rather than catching
/// up, and re-anchoring when the clock goes backwards.
fn poll(shared: &Arc<Shared>) {
    let _ = shared.poller_thread.set(thread::current());
    let _exit = PollerExit(shared);
    let period = shared.period_ns;
    let mut anchor = shared.clock.now_ns();
    let mut next = anchor.saturating_add(period);
    let mut last_now = anchor;
    loop {
        let raw = shared.lifecycle.load(Ordering::SeqCst);
        match decode_state(raw) {
            MonitorState::Closing | MonitorState::Closed => return,
            MonitorState::Stopped => {
                if raw & COALESCED_READ_BIT != 0 {
                    // Atomically take the coalesced-read flag and count the evaluation in flight
                    // so a racing close cannot finish before this reading completes.
                    debug_assert!(
                        raw < u64::MAX - EVALUATING_UNIT,
                        "evaluating count overflow"
                    );
                    let next_raw = (raw & !COALESCED_READ_BIT) + EVALUATING_UNIT;
                    if shared
                        .lifecycle
                        .compare_exchange(raw, next_raw, Ordering::SeqCst, Ordering::Acquire)
                        .is_ok()
                    {
                        shared.run_counted_evaluation(false);
                    }
                } else {
                    #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
                    thread::park();
                }
                continue;
            }
            MonitorState::Starting | MonitorState::New => {
                let _ = shared.lifecycle.compare_exchange(
                    raw,
                    with_state(raw, MonitorState::Running),
                    Ordering::SeqCst,
                    Ordering::Acquire,
                );
                continue;
            }
            MonitorState::Running => {}
        }
        let now = shared.clock.now_ns();
        if now < last_now {
            anchor = now;
            next = now.saturating_add(period);
        } else if now >= next {
            let skipped = (now - anchor) / period;
            next = anchor.saturating_add((skipped + 1).saturating_mul(period));
        }
        last_now = now;
        match wait_for_tick(shared, next, last_now) {
            Wake::Tick => {
                shared.evaluate_and_publish(true);
                last_now = last_now.max(shared.clock.now_ns());
            }
            Wake::Reanchor => {
                anchor = shared.clock.now_ns();
                next = anchor.saturating_add(period);
                last_now = anchor;
            }
            Wake::Recheck => {}
        }
    }
}

/// Waits until the clock reaches `deadline` while running.
fn wait_for_tick(shared: &Shared, deadline: i64, last_now: i64) -> Wake {
    loop {
        if decode_state(shared.lifecycle.load(Ordering::SeqCst)) != MonitorState::Running {
            return Wake::Recheck;
        }
        let now = shared.clock.now_ns();
        if now < last_now {
            return Wake::Reanchor;
        }
        if now >= deadline || !shared.paced {
            return Wake::Tick;
        }
        let remaining = Duration::from_nanos(u64::try_from(deadline - now).unwrap_or(0));
        #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
        thread::park_timeout(remaining);
    }
}

#[cfg(test)]
#[path = "../../tests/unit/monitor/tests.rs"]
mod tests;
