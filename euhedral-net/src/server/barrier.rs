//! Collects intake and stop acknowledgments from transport sources.

use super::{SocketHandoff, StopPolicy, manual::AttachedDriver};
use crate::station::ReadyQueue;
use euhedral_core::frames::FrameBox;
use euhedral_core::generics::{
    AbstractExecutor, DownstreamSlot, LatticeReceiver, LatticeSource, SourceCell,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_core::ingest::{DeadLetterReason, give_up};
use euhedral_data_structures::atomics::{ClosableCount, Leaving};
use euhedral_data_structures::sync::Callback;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock, Weak};
use std::time::Instant;

const RUNNING: u8 = 0;
const STOPPING: u8 = 1;
const DETACHING: u8 = 2;
const HARD_CLOSED: u8 = 3;

struct Detach {
    sockets: Weak<SocketHandoff>,
    policy: StopPolicy,
    started: Instant,
}

/// Lightweight shutdown and intake-closed barrier attached as a `LatticeSource` once per server.
///
/// Holds registered `on_intake_closed` waiters until the listener socket drops and every active
/// connection refuses new requests and streams, and holds `stopped` waiters until every listener,
/// TCP connection source, and QUIC endpoint has reaped all `AsyncIo` ops and completed its
/// `LatticeSource`. Exposes both queues via `pull()` and `request()` (using
/// `DownstreamSlot::fast_receiver()`), always draining intake waiters before stopped waiters, and
/// completes cleanly once both queues drain after the last server handle drops.
pub(crate) struct StopBarrier {
    dedicated: bool,
    pub(super) live: SourceCell<Weak<AttachedDriver>>,
    sentinel_released: AtomicBool,
    pending_components: AtomicUsize,
    pending_intake: AtomicUsize,
    stop_mode: AtomicU8,
    detach: OnceLock<Detach>,
    retired: AtomicBool,
    pub(super) forced_closed: AtomicBool,
    intake_closed: AtomicBool,
    done: AtomicBool,
    handle_dropped: AtomicBool,
    pub(super) closing: AtomicBool,
    callbacks: ClosableCount,
    downstream: DownstreamSlot,
    intake_waiters: ReadyQueue,
    waiters: ReadyQueue,
}

impl StopBarrier {
    pub(crate) fn new(initial_components: usize) -> Arc<Self> {
        Self::with_driver(initial_components, false)
    }

    pub(super) fn with_driver(initial_components: usize, dedicated: bool) -> Arc<Self> {
        Arc::new(Self {
            // +1 sentinel on both counts released when stop is first initiated, preventing
            // premature completion during dynamic per-connection churn.
            pending_components: AtomicUsize::new(initial_components + 1),
            dedicated,
            live: SourceCell::default(),
            pending_intake: AtomicUsize::new(initial_components + 1),
            stop_mode: AtomicU8::new(RUNNING),
            sentinel_released: AtomicBool::new(false),
            detach: OnceLock::new(),
            retired: AtomicBool::new(false),
            forced_closed: AtomicBool::new(false),
            intake_closed: AtomicBool::new(false),
            done: AtomicBool::new(false),
            handle_dropped: AtomicBool::new(false),
            closing: AtomicBool::new(false),
            callbacks: ClosableCount::new(),
            downstream: DownstreamSlot::new(),
            intake_waiters: ReadyQueue::with_pool(8, 2),
            waiters: ReadyQueue::with_pool(8, 2),
        })
    }

    #[inline]
    pub(crate) fn add_component(&self) {
        self.pending_components.fetch_add(1, Ordering::AcqRel);
    }

    #[inline]
    pub(crate) fn add_intake(&self) {
        self.pending_intake.fetch_add(1, Ordering::AcqRel);
    }

    pub(crate) fn register_intake_waiter(&self, intake_closed: FrameBox) {
        self.register(&self.intake_waiters, intake_closed);
    }

    pub(crate) fn register_waiter(&self, stopped: FrameBox) {
        self.register(&self.waiters, stopped);
    }

    fn register(&self, queue: &ReadyQueue, frame: FrameBox) {
        if !self.callbacks.enter() {
            self.callbacks.leave(1);
            self.finish_late_callback(frame);
            return;
        }
        if let Err(frame) = queue.offer_with_discard_handoff(frame) {
            self.callbacks.leave(1);
            self.finish_late_callback(frame);
        }
        self.discard_closed_callbacks();
    }

    fn finish_late_callback(&self, frame: FrameBox) {
        if self.is_hard_closed() {
            give_up(frame, None, DeadLetterReason::SourceDropped);
        } else {
            DefaultExecutor::new().run(frame);
        }
    }

    pub(super) fn is_hard_closed(&self) -> bool {
        self.stop_mode.load(Ordering::SeqCst) == HARD_CLOSED
    }

    fn discard_closed_callbacks(&self) {
        if !self.is_hard_closed() {
            return;
        }
        let removed = Leaving::new(&self.callbacks);
        let mut discard = |frame| {
            removed.add(1);
            give_up(frame, None, DeadLetterReason::SourceDropped);
        };
        self.intake_waiters.discard_items(&mut discard);
        self.waiters.discard_items(&mut discard);
    }

    #[inline]
    pub(crate) fn is_intake_closed(&self) -> bool {
        self.intake_closed.load(Ordering::Acquire)
    }

    /// Whether a stop has begun; connection sources arm their stop timeouts only after it.
    pub(crate) fn stop_started(&self) -> bool {
        self.stop_mode.load(Ordering::Acquire) != RUNNING
    }

    pub(crate) fn begin_stop(&self) -> bool {
        self.stop_mode
            .compare_exchange(RUNNING, STOPPING, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
    }

    pub(in crate::server) fn detaching(&self) -> bool {
        self.stop_mode.load(Ordering::Acquire) == DETACHING
    }

    fn sockets(&self) -> Option<Arc<SocketHandoff>> {
        self.detach.get()?.sockets.upgrade()
    }

    pub(super) fn handoff(&self) -> Option<Arc<SocketHandoff>> {
        if self.detaching() && !self.forced_closed.load(Ordering::Acquire) {
            self.sockets()
        } else {
            None
        }
    }

    pub(super) fn detach_policy(&self) -> Option<(StopPolicy, Instant)> {
        if !self.detaching() {
            return None;
        }
        self.detach
            .get()
            .map(|detach| (detach.policy, detach.started))
    }

    pub(super) fn begin_detach(
        &self,
        sockets: &Arc<SocketHandoff>,
        policy: StopPolicy,
        started: Instant,
    ) -> bool {
        let detach = Detach {
            sockets: Arc::downgrade(sockets),
            policy,
            started,
        };
        if self.detach.set(detach).is_err() {
            return false;
        }
        self.stop_mode
            .compare_exchange(RUNNING, DETACHING, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
    }

    /// Signals that one component has closed intake. Every component must call this before
    /// [`component_done`](Self::component_done) so `intake_closed` is published before `done`.
    pub(super) fn release_start_sentinel(&self) {
        if !self.sentinel_released.swap(true, Ordering::AcqRel) {
            self.intake_done();
            self.component_done();
        }
    }

    pub(crate) fn intake_done(&self) {
        let prev = self.pending_intake.fetch_sub(1, Ordering::AcqRel);
        if prev == 1 {
            self.intake_closed.store(true, Ordering::Release);
        }
    }

    pub(crate) fn component_done(&self) {
        let prev = self.pending_components.fetch_sub(1, Ordering::AcqRel);
        if prev == 1 {
            // Dekker handoff with `mark_handle_dropped`: whichever sees both flags true starts
            // graceful drain-before-complete on both waiter queues.
            self.done.store(true, Ordering::SeqCst);
            if self.handle_dropped.load(Ordering::SeqCst)
                || self.detaching()
                || self.forced_closed.load(Ordering::SeqCst)
            {
                self.begin_closing();
            }
        }
    }

    /// Called once when the last server handle drops; allows the barrier source to complete
    /// once `done == true` and all registered intake and stop waiters have drained.
    pub(crate) fn mark_handle_dropped(&self) {
        self.handle_dropped.store(true, Ordering::SeqCst);
        if self.done.load(Ordering::SeqCst) {
            self.begin_closing();
        }
    }

    fn begin_closing(&self) {
        self.closing.store(true, Ordering::SeqCst);
        if !self.dedicated {
            self.try_complete();
        }
    }

    pub(super) fn abandon(&self) {
        self.forced_closed.store(true, Ordering::SeqCst);
        if let Some(sockets) = self.sockets() {
            sockets.discard();
        }
        if self.done.load(Ordering::SeqCst) {
            self.begin_closing();
        }
    }

    pub(super) fn try_complete(&self) {
        if self.callbacks.close_if_empty() {
            self.complete_downstream();
        }
    }

    fn complete_downstream(&self) {
        if self.downstream.complete_and_fire() && !self.dedicated {
            self.mark_retired();
        }
    }

    pub(super) fn mark_retired(&self) {
        self.retired.store(true, Ordering::Release);
    }

    pub(super) fn is_retired(&self) -> bool {
        self.retired.load(Ordering::Acquire)
    }

    pub(super) fn is_dedicated(&self) -> bool {
        self.dedicated
    }

    fn drain(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0
            || !self.is_intake_closed()
            || self.downstream.is_complete()
            || (self.forced_closed.load(Ordering::Acquire) && !self.done.load(Ordering::Acquire))
        {
            return 0;
        }
        let removed = Leaving::new(&self.callbacks);
        let mut delivered = 0;
        let mut deliver = |frame| {
            removed.add(1);
            if self.is_hard_closed() {
                give_up(frame, None, DeadLetterReason::SourceDropped);
            } else {
                consumer(frame);
                delivered += 1;
            }
        };
        let mut stop = |frame: &FrameBox| !self.is_hard_closed() && stop(frame);
        let count = self
            .intake_waiters
            .pull_items(&mut deliver, &mut stop, demand);
        let remaining = demand.saturating_sub(count);
        if remaining > 0 && self.done.load(Ordering::Acquire) && !self.intake_waiters.has_ready() {
            self.waiters.pull_items(&mut deliver, &mut stop, remaining);
        }
        removed.leave_now();
        // A closer may have found either consumer claim held by this visit.
        self.discard_closed_callbacks();
        if !self.dedicated && self.closing.load(Ordering::SeqCst) {
            self.try_complete();
        }
        delivered
    }
}

impl LatticeSource for StopBarrier {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.drain(consumer, stop, demand)
    }

    fn request(&self, demand: u64) {
        if let Some(downstream) = self.downstream.fast_receiver() {
            self.drain(&mut |frame| downstream.push(frame), &mut |_| false, demand);
        }
    }

    fn complete(&self) {
        if self.stop_mode.swap(HARD_CLOSED, Ordering::SeqCst) == HARD_CLOSED {
            return;
        }
        self.forced_closed.store(true, Ordering::Release);
        self.intake_closed.store(true, Ordering::Release);
        self.callbacks.close();
        self.intake_waiters.close_now();
        self.waiters.close_now();
        if let Some(sockets) = self.sockets() {
            sockets.discard();
        }
        self.discard_closed_callbacks();
        self.complete_downstream();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}
