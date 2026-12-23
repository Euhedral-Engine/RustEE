//! Direct callback-fed pullable [`RetirePool`] (`LatticeSource`) and retirement arming helpers.

use std::fmt;
use std::marker::PhantomData;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering, fence};

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{FrameBox, FrameHeader};
use euhedral_core::generics::{DownstreamSlot, LatticeReceiver, LatticeSource};
use euhedral_core::ingest::DeadLetterHandle;
use euhedral_core::utils::spin_wait::await_while;
use euhedral_data_structures::atomics::thread_random;
use euhedral_data_structures::queues::queue_utils::MAX_SIZE;
use euhedral_data_structures::queues::{
    Consumer, MpscQueue, Multi, PointerMpscQueue, PointerSlot, Producer, Single,
};
use euhedral_data_structures::sync::{Callback, ClaimCell, ClaimGuard};
use euhedral_graph::{LanePool, RetireSlot};

use crate::{GpuError, RetireTicket, Stream};

use super::continuation::{Continuation, Parcel, RetireError};
use super::notify::RetireNotify;

/// Default queue chunk size for [`RetirePoolSpec`] (rounded up to a power of two).
pub const DEFAULT_RETIRE_CHUNK_SIZE: usize = if cfg!(miri) { 64 } else { 256 };

/// Bit 63: pool has completed (no further frames will be delivered).
const COMPLETE_BIT: u64 = 1 << 63;
/// Bit 62: graceful drain requested (new retirements refused; completes when `in_flight` hits 0).
const GRACEFUL_BIT: u64 = 1 << 62;
/// Bits `0..=61`: count of armed or ready continuations not yet delivered or abandoned.
const IN_FLIGHT_MASK: u64 = !(COMPLETE_BIT | GRACEFUL_BIT);

/// Configuration for building a [`RetirePool`].
#[derive(Clone)]
pub struct RetirePoolSpec {
    lanes: Arc<LanePool>,
    readiness: Option<Arc<dyn Fn() + Send + Sync>>,
    dead_letters: Option<DeadLetterHandle>,
    chunk_size: usize,
}

impl RetirePoolSpec {
    /// Creates a spec over `lanes` with default chunk size, no readiness hook, and no default
    /// dead-letter handle.
    pub fn new(lanes: Arc<LanePool>) -> Self {
        Self {
            lanes,
            readiness: None,
            dead_letters: None,
            chunk_size: DEFAULT_RETIRE_CHUNK_SIZE,
        }
    }

    /// Registers a readiness check invoked on worker visits (`pull` and `request`) so callers can
    /// inspect device health and call [`LanePool::declare_dead`]. Must not wait.
    pub fn with_readiness(mut self, check: impl Fn() + Send + Sync + 'static) -> Self {
        self.readiness = Some(Arc::new(check));
        self
    }

    /// Sets the default [`DeadLetterHandle`] used for stranded continuations when [`retire_into`]
    /// or [`retire_into_with`] is not passed a per-call handle.
    pub fn with_dead_letters(mut self, handle: DeadLetterHandle) -> Self {
        self.dead_letters = Some(handle);
        self
    }

    /// Sets the frame chunk size of the internal ready queue (rounded up to a power of two).
    ///
    /// Returns `Err(GpuError::Invalid)` if `frames == 0` or `frames as u64 > MAX_SIZE`.
    pub fn with_chunk_size(mut self, frames: usize) -> Result<Self, GpuError> {
        validate_chunk_size(frames)?;
        self.chunk_size = frames;
        Ok(self)
    }
}

impl fmt::Debug for RetirePoolSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RetirePoolSpec")
            .field("lanes", &self.lanes.len())
            .field("chunk_size", &self.chunk_size)
            .field("has_readiness", &self.readiness.is_some())
            .field("has_dead_letters", &self.dead_letters.is_some())
            .finish()
    }
}

fn validate_chunk_size(frames: usize) -> Result<(), GpuError> {
    if frames == 0 || frames as u64 > MAX_SIZE {
        return Err(GpuError::Invalid(format!(
            "retire pool chunk_size must be in 1..={MAX_SIZE}, got {frames}"
        )));
    }
    Ok(())
}

/// Shared atomic lifecycle and in-flight offer tracking held by [`RetirePool`] and each armed
/// [`RetireEntry`]. Kept separate from `RetirePool` so pending callbacks never hold a strong
/// reference cycle back to the pool.
struct PoolShared {
    lifecycle: AtomicU64,
    /// Number of threads currently between checking `!COMPLETE_BIT` and finishing an offer into
    /// `ready_tx` or `pending_tx`. `complete()` waits for this to reach 0 after setting
    /// `COMPLETE_BIT` so no callback can leave a frame in `ready_tx` after the final drain.
    active_offers: AtomicU32,
}

struct OfferGuard<'a>(&'a AtomicU32);

impl Drop for OfferGuard<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Release);
    }
}

/// Per-retirement callback handle bridging the backend callback thread and [`RetirePool`].
struct RetireEntry {
    slot: Arc<RetireSlot>,
    armed: AtomicBool,
    dispatched: AtomicBool,
    frame: ClaimCell<Option<FrameBox>>,
    ready_tx: Producer<FrameBox, Multi, PointerSlot<FrameBox>>,
    shared: Arc<PoolShared>,
}

impl RetireEntry {
    fn new(
        slot: Arc<RetireSlot>,
        ready_tx: Producer<FrameBox, Multi, PointerSlot<FrameBox>>,
        shared: Arc<PoolShared>,
    ) -> Self {
        Self {
            slot,
            armed: AtomicBool::new(false),
            dispatched: AtomicBool::new(false),
            frame: ClaimCell::new(None),
            ready_tx,
            shared,
        }
    }

    /// Attempts to move the continuation frame into `ready_tx` once.
    ///
    /// Lock-free and non-blocking: makes no driver calls and never drops a frame.
    fn try_dispatch(&self) {
        self.shared.active_offers.fetch_add(1, Ordering::SeqCst);
        let _guard = OfferGuard(&self.shared.active_offers);
        // Paired with `complete()`'s `fetch_or(COMPLETE_BIT, SeqCst)` + `active_offers.load(SeqCst)`
        // Dekker StoreLoad barrier so neither side can miss the other.
        if (self.shared.lifecycle.load(Ordering::SeqCst) & COMPLETE_BIT) != 0 {
            return;
        }
        if !self.dispatched.swap(true, Ordering::AcqRel)
            && let Some(mut cell) = self.frame.try_claim()
            && let Some(frame) = cell.take()
        {
            // `PointerMpscQueue` is unbounded, so `offer` always succeeds and never drops `frame`
            // on the callback thread.
            let _ = self.ready_tx.offer(frame);
        }
    }
}

impl fmt::Debug for RetireEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RetireEntry")
            .field("armed", &self.armed.load(Ordering::Relaxed))
            .field("dispatched", &self.dispatched.load(Ordering::Relaxed))
            .finish()
    }
}

impl RetireNotify for RetireEntry {
    fn notify(&self, status: i32) {
        self.slot.arrive(status);
        // Full barrier paired with `retire_into_with` between storing `armed` and checking
        // `slot.arrived()`, ensuring neither side misses the other.
        fence(Ordering::SeqCst);
        if !self.armed.load(Ordering::Acquire) {
            return;
        }
        self.try_dispatch();
    }
}

struct PendingState {
    rx: Consumer<Arc<RetireEntry>, Single>,
    live: Vec<Arc<RetireEntry>>,
}

struct ReadyState {
    rx: Consumer<FrameBox, Single, PointerSlot<FrameBox>>,
    peeked: Option<FrameBox>,
}

/// Callback-fed pullable [`LatticeSource`] for GPU retirement continuations.
///
/// Backend callbacks push ready continuations directly into a lock-free queue without driver calls,
/// locks, or frame drops. Workers drain ready continuations through [`LatticeSource::pull`] or
/// [`LatticeSource::request`]. Supports forced [`complete`](Self::complete), graceful
/// [`complete_gracefully`](Self::complete_gracefully), and [`on_complete`](Self::on_complete).
///
/// Continuations are unordered, so independent ones may run in parallel on different workers.
///
/// Thread safe (`Send + Sync`).
pub struct RetirePool<S: Stream, T: Send + 'static = ()> {
    ready_tx: Producer<FrameBox, Multi, PointerSlot<FrameBox>>,
    ready_state: ClaimCell<ReadyState>,
    pending_tx: Producer<Arc<RetireEntry>, Multi>,
    pending_state: ClaimCell<PendingState>,
    downstream: DownstreamSlot,
    shared: Arc<PoolShared>,
    lanes: Arc<LanePool>,
    readiness: Option<Arc<dyn Fn() + Send + Sync>>,
    dead_letters: Option<DeadLetterHandle>,
    /// Spreads continuations across workers through their routing hashes.
    seed: AtomicU64,
    _types: PhantomData<fn() -> (S, T)>,
}

impl<S: Stream, T: Send + 'static> fmt::Debug for RetirePool<S, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RetirePool")
            .field("lanes", &self.lanes.len())
            .field("in_flight", &self.in_flight())
            .field("is_closing", &self.is_closing())
            .field("is_complete", &self.is_complete())
            .finish()
    }
}

impl<S: Stream, T: Send + 'static> RetirePool<S, T> {
    /// Builds a pool from `spec` and attaches it as an upstream source on `lattice`.
    ///
    /// Returns `Err(GpuError::Invalid)` if `spec`'s chunk size is invalid or the lattice refuses
    /// the attachment.
    pub fn attached(
        lattice: &ControlPlaneLattice,
        spec: RetirePoolSpec,
    ) -> Result<Arc<Self>, GpuError> {
        let pool = Self::unattached(spec)?;
        lattice.add_upstream(pool.clone()).map_err(|e| {
            GpuError::Invalid(format!("failed to attach retire pool to lattice: {e:?}"))
        })?;
        Ok(pool)
    }

    /// Builds a pool from `spec` without attaching it to a lattice, for manual [`LatticeSource`]
    /// driving in tests or custom runtimes.
    ///
    /// Returns `Err(GpuError::Invalid)` if `spec`'s chunk size is out of range.
    pub fn unattached(spec: RetirePoolSpec) -> Result<Arc<Self>, GpuError> {
        validate_chunk_size(spec.chunk_size)?;
        let ready = PointerMpscQueue::new(spec.chunk_size);
        let ready_tx = ready.producer();
        let ready_rx = ready.consumer();
        let pending = MpscQueue::new(spec.chunk_size);
        let pending_tx = pending.producer();
        let pending_rx = pending.consumer();
        Ok(Arc::new(Self {
            ready_tx,
            ready_state: ClaimCell::new(ReadyState {
                rx: ready_rx,
                peeked: None,
            }),
            pending_tx,
            pending_state: ClaimCell::new(PendingState {
                rx: pending_rx,
                live: Vec::new(),
            }),
            downstream: DownstreamSlot::new(),
            shared: Arc::new(PoolShared {
                lifecycle: AtomicU64::new(0),
                active_offers: AtomicU32::new(0),
            }),
            lanes: spec.lanes,
            readiness: spec.readiness,
            dead_letters: spec.dead_letters,
            seed: AtomicU64::new(thread_random::next_u64()),
            _types: PhantomData,
        }))
    }

    fn next_seed(&self) -> u64 {
        // Only spreads work across workers, so a lost or repeated count is harmless: no atomic increment needed.
        let seed = self.seed.load(Ordering::Relaxed);
        self.seed.store(seed.wrapping_add(1), Ordering::Relaxed);
        seed
    }

    /// Creates an unattached pool over `lanes` with default settings.
    pub fn new(lanes: Arc<LanePool>) -> Arc<Self> {
        Self::unattached(RetirePoolSpec::new(lanes))
            .expect("default RetirePoolSpec chunk size is always valid")
    }

    /// Forces immediate completion, synchronously abandoning all pending and ready continuations
    /// (forwarding to dead letters or stranding per [`Continuation`]'s drop contract) and firing
    /// [`on_complete`](Self::on_complete) once after release finishes.
    ///
    /// Escalates cleanly if [`complete_gracefully`](Self::complete_gracefully) is already active.
    /// Idempotent and thread safe.
    pub fn complete(&self) {
        let prev = self
            .shared
            .lifecycle
            .fetch_or(COMPLETE_BIT, Ordering::SeqCst);
        if (prev & COMPLETE_BIT) != 0 {
            return;
        }
        self.downstream.complete();
        // Wait for any callback or enrollment that observed `!COMPLETE_BIT` to finish its
        // bounded lock-free queue offer before the final drain (`SeqCst` pairs with
        // `active_offers.fetch_add(1, SeqCst)` + `lifecycle.load(SeqCst)`).
        await_while(|| self.shared.active_offers.load(Ordering::SeqCst) != 0);
        self.drain_and_abandon();
        self.downstream.fire_completion();
    }

    /// Initiates graceful completion: refuses all new [`retire_into`] / [`retire_into_with`] calls
    /// while letting already-armed retirements drain normally through `pull` and `request`.
    ///
    /// Completes and fires [`on_complete`](Self::on_complete) immediately when `in_flight() == 0`,
    /// or as soon as the final in-flight retirement is delivered or rolled back. Escalating with
    /// [`complete`](Self::complete) abandons remaining frames and fires `on_complete` once.
    /// Idempotent and thread safe.
    pub fn complete_gracefully(&self) {
        let mut cur = self.shared.lifecycle.load(Ordering::Acquire);
        loop {
            if (cur & (COMPLETE_BIT | GRACEFUL_BIT)) != 0 {
                return;
            }
            let in_flight = cur & IN_FLIGHT_MASK;
            let next = if in_flight == 0 {
                cur | GRACEFUL_BIT | COMPLETE_BIT
            } else {
                cur | GRACEFUL_BIT
            };
            match self.shared.lifecycle.compare_exchange_weak(
                cur,
                next,
                Ordering::SeqCst,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    if in_flight == 0 {
                        self.downstream.complete_and_fire();
                    }
                    return;
                }
                Err(seen) => cur = seen,
            }
        }
    }

    /// Registers a one-shot callback invoked once completion and synchronous release have finished.
    ///
    /// Invokes `callback` immediately if already complete; refuses duplicate registration by
    /// returning `Err(callback)` untouched. Panics in `callback` are caught and logged without
    /// unwinding into workers. Thread safe.
    pub fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }

    /// Returns `true` once completion has been reached.
    pub fn is_complete(&self) -> bool {
        (self.shared.lifecycle.load(Ordering::Acquire) & COMPLETE_BIT) != 0
    }

    /// Returns `true` once either [`complete_gracefully`](Self::complete_gracefully) or
    /// [`complete`](Self::complete) has been called.
    pub fn is_closing(&self) -> bool {
        (self.shared.lifecycle.load(Ordering::Acquire) & (COMPLETE_BIT | GRACEFUL_BIT)) != 0
    }

    /// Returns the number of armed or ready continuations not yet delivered or abandoned.
    pub fn in_flight(&self) -> usize {
        (self.shared.lifecycle.load(Ordering::Acquire) & IN_FLIGHT_MASK) as usize
    }

    /// Returns the lane pool this retirement pool serves.
    pub fn lanes(&self) -> &Arc<LanePool> {
        &self.lanes
    }

    fn try_enter_in_flight(&self) -> bool {
        let mut cur = self.shared.lifecycle.load(Ordering::Acquire);
        loop {
            if (cur & (COMPLETE_BIT | GRACEFUL_BIT)) != 0 {
                return false;
            }
            let next = cur + 1;
            debug_assert_eq!(next & (COMPLETE_BIT | GRACEFUL_BIT), 0);
            match self.shared.lifecycle.compare_exchange_weak(
                cur,
                next,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return true,
                Err(seen) => cur = seen,
            }
        }
    }

    fn leave_in_flight(&self) {
        let prev = self.shared.lifecycle.fetch_sub(1, Ordering::AcqRel);
        let remaining = (prev & IN_FLIGHT_MASK) - 1;
        if remaining == 0 && (prev & GRACEFUL_BIT) != 0 && (prev & COMPLETE_BIT) == 0 {
            let prev_complete = self
                .shared
                .lifecycle
                .fetch_or(COMPLETE_BIT, Ordering::SeqCst);
            if (prev_complete & COMPLETE_BIT) == 0 {
                self.downstream.complete_and_fire();
            }
        }
    }

    fn poll_dead_lanes(&self) {
        if let Some(readiness) = &self.readiness {
            readiness();
        }
        if self.is_complete() {
            return;
        }
        let Some(mut pending) = self.pending_state.try_claim() else {
            return;
        };
        let dead = self.lanes.is_dead();
        while let Some(entry) = pending.rx.poll() {
            if dead {
                entry.try_dispatch();
            }
            if !entry.dispatched.load(Ordering::Acquire) {
                pending.live.push(entry);
            }
        }
        pending.live.retain(|entry| {
            if dead {
                entry.try_dispatch();
            }
            !entry.dispatched.load(Ordering::Acquire)
        });
    }

    fn drain_and_abandon(&self) {
        let mut abandoned = Vec::new();
        {
            let mut pending = claim_blocking(&self.pending_state);
            while let Some(entry) = pending.rx.poll() {
                pending.live.push(entry);
            }
            for entry in pending.live.drain(..) {
                if !entry.dispatched.swap(true, Ordering::AcqRel)
                    && let Some(mut cell) = entry.frame.try_claim()
                    && let Some(frame) = cell.take()
                {
                    abandoned.push(frame);
                }
            }
        }
        {
            let mut ready = claim_blocking(&self.ready_state);
            if let Some(frame) = ready.peeked.take() {
                abandoned.push(frame);
            }
            while let Some(frame) = ready.rx.poll() {
                abandoned.push(frame);
            }
        }
        for mut frame in abandoned {
            if let Some(cont) = frame.downcast_mut::<Continuation<S, T>>() {
                cont.mark_stranded();
            }
            self.shared.lifecycle.fetch_sub(1, Ordering::AcqRel);
            let _ = catch_unwind(AssertUnwindSafe(|| drop(frame)));
        }
    }
}

fn claim_blocking<T>(cell: &ClaimCell<T>) -> ClaimGuard<'_, T> {
    loop {
        if let Some(guard) = cell.try_claim() {
            return guard;
        }
        await_while(|| cell.is_claimed());
    }
}

struct InFlightGuard<'a, S: Stream, T: Send + 'static>(&'a RetirePool<S, T>);

impl<S: Stream, T: Send + 'static> Drop for InFlightGuard<'_, S, T> {
    fn drop(&mut self) {
        self.0.leave_in_flight();
    }
}

impl<S: Stream, T: Send + 'static> Drop for RetirePool<S, T> {
    fn drop(&mut self) {
        self.complete();
    }
}

impl<S: Stream, T: Send + 'static> LatticeSource for RetirePool<S, T> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 || self.is_complete() {
            return 0;
        }
        self.poll_dead_lanes();
        let mut delivered = 0u64;
        while delivered < demand {
            if self.is_complete() {
                break;
            }
            let next = {
                let Some(mut ready) = self.ready_state.try_claim() else {
                    break;
                };
                let frame = ready.peeked.take().or_else(|| ready.rx.poll());
                let Some(frame) = frame else {
                    break;
                };
                if stop(&frame) {
                    ready.peeked = Some(frame);
                    break;
                }
                frame
            };
            delivered += 1;
            let _in_flight = InFlightGuard(self);
            consumer(next);
        }
        delivered
    }

    fn request(&self, demand: u64) {
        if demand == 0 || self.is_complete() {
            return;
        }
        self.poll_dead_lanes();
        let mut pushed = 0u64;
        while pushed < demand {
            if self.is_complete() {
                break;
            }
            let Some(rx) = self.downstream.fast_receiver() else {
                break;
            };
            let next = {
                let Some(mut ready) = self.ready_state.try_claim() else {
                    break;
                };
                ready.peeked.take().or_else(|| ready.rx.poll())
            };
            let Some(frame) = next else {
                break;
            };
            pushed += 1;
            let _in_flight = InFlightGuard(self);
            rx.push(frame);
        }
    }

    fn complete(&self) {
        RetirePool::complete(self);
    }

    fn is_complete(&self) -> bool {
        RetirePool::is_complete(self)
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        RetirePool::on_complete(self, callback)
    }
}

/// Arms a retirement on `stream` whose continuation runs on a lattice worker fed by `pool`.
///
/// The stream moves by value into the continuation and is handed back to `then(stream, ticket,
/// pool)`. Refuses untouched (returning `stream` in `Err(RetireError)`) if `stream` does not belong
/// to `pool`'s lanes, if `pool` is closing or complete, or if arming fails. Thread safe.
pub fn retire_into<S: Stream>(
    stream: S,
    pool: &Arc<RetirePool<S>>,
    dead_letters: Option<&DeadLetterHandle>,
    then: impl FnOnce(S, RetireTicket, &Arc<RetirePool<S>>) + Send + 'static,
) -> Result<(), RetireError<S>> {
    retire_into_with(
        stream,
        (),
        pool,
        dead_letters,
        move |stream, (), ticket, pool| {
            then(stream, ticket, pool);
        },
    )
}

/// Like [`retire_into`], carrying caller `state` along with `stream` and returning both untouched
/// in `Err(RetireError)` on refusal or arm failure. Thread safe.
pub fn retire_into_with<S: Stream, T: Send + 'static>(
    mut stream: S,
    state: T,
    pool: &Arc<RetirePool<S, T>>,
    dead_letters: Option<&DeadLetterHandle>,
    then: impl FnOnce(S, T, RetireTicket, &Arc<RetirePool<S, T>>) + Send + 'static,
) -> Result<(), RetireError<S, T>> {
    let lane = stream.lane();
    let known = pool
        .lanes
        .lane(lane)
        .ok()
        .filter(|known| known.id() == stream.id());
    if known.is_none() {
        return Err(RetireError {
            stream,
            state,
            error: GpuError::Invalid(
                "the stream's lane is not one of the continuation pool's lanes".into(),
            ),
        });
    }
    if !pool.try_enter_in_flight() {
        return Err(RetireError {
            stream,
            state,
            error: GpuError::Invalid("the continuation pool is closing or has completed".into()),
        });
    }
    // Rolls back `in_flight` automatically if arming returns an error or panics.
    struct EnterGuard<'a, S: Stream, T: Send + 'static> {
        pool: &'a RetirePool<S, T>,
        armed: bool,
    }
    impl<S: Stream, T: Send + 'static> EnterGuard<'_, S, T> {
        fn disarm(mut self) {
            self.armed = false;
        }
    }
    impl<S: Stream, T: Send + 'static> Drop for EnterGuard<'_, S, T> {
        fn drop(&mut self) {
            if self.armed {
                self.pool.leave_in_flight();
            }
        }
    }
    let enter_guard = EnterGuard { pool, armed: true };
    let slot = Arc::new(RetireSlot::new());
    let entry = Arc::new(RetireEntry::new(
        slot.clone(),
        pool.ready_tx.clone(),
        pool.shared.clone(),
    ));
    let seq = match stream.arm_retirement_notify(entry.clone()) {
        Ok(seq) => seq,
        Err(error) => {
            drop(enter_guard);
            return Err(RetireError {
                stream,
                state,
                error,
            });
        }
    };
    let parcel = Parcel {
        stream,
        state,
        then: Box::new(then),
        seq,
        slot,
        pool: Arc::downgrade(pool),
        dead_letters: dead_letters.cloned().or_else(|| pool.dead_letters.clone()),
    };
    let mut header = FrameHeader::new(0);
    header.randomize_hash(pool.next_seed());
    let frame = Continuation::frame(header, parcel).into_box();
    if let Some(mut cell) = entry.frame.try_claim() {
        *cell = Some(frame);
    }
    // Hold `active_offers` while enrolling so a racing `complete()` either becomes visible here
    // (`SeqCst` Dekker pair) or waits until `entry` is published to `pending_tx` and/or `ready_tx`.
    pool.shared.active_offers.fetch_add(1, Ordering::SeqCst);
    let offer_guard = OfferGuard(&pool.shared.active_offers);
    if (pool.shared.lifecycle.load(Ordering::SeqCst) & COMPLETE_BIT) != 0 {
        let frame = entry.frame.try_claim().and_then(|mut c| c.take());
        enter_guard.disarm();
        pool.leave_in_flight();
        let _ = catch_unwind(AssertUnwindSafe(|| drop(frame)));
        drop(offer_guard);
        return Ok(());
    }
    let _ = pool.pending_tx.offer(entry.clone());
    enter_guard.disarm();
    entry.armed.store(true, Ordering::Release);
    fence(Ordering::SeqCst);
    if (entry.slot.arrived() || pool.lanes.is_dead())
        && !entry.dispatched.swap(true, Ordering::AcqRel)
        && let Some(mut cell) = entry.frame.try_claim()
        && let Some(frame) = cell.take()
    {
        let _ = pool.ready_tx.offer(frame);
    }
    drop(offer_guard);
    Ok(())
}

/// Monotonic per-stream counter numbering armed retirements (`0, 1, 2, ...`).
///
/// Single-owner (`&mut self`, not thread safe).
#[derive(Debug, Default)]
pub struct Retirements {
    next: u64,
}

impl Retirements {
    /// Creates a counter starting at sequence `0`.
    pub const fn new() -> Self {
        Self { next: 0 }
    }

    /// Allocates and returns the sequence number for a newly armed retirement.
    pub fn handoff(&mut self) -> u64 {
        self.next += 1;
        self.next - 1
    }

    /// Returns the sequence number that the next retirement will receive.
    pub fn next_seq(&self) -> u64 {
        self.next
    }
}
