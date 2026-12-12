//! Blocking calls that wait for a moment when nothing is in flight.
//!
//! On the CUDA driver, a handful of calls make every other thread's enqueue on the same context wait for the kernels that
//! are running when the call is made: `cuModuleLoadDataEx`, `cuMemFree`, `cuMemFreeHost` and `cuMemHostUnregister`. A
//! `cuEventRecord` on an unrelated stream, a lane's marker, then takes as long as the longest running kernel. Running the call on another thread does not help: the stall is the
//! context's, not the caller's. `cuMemHostAlloc` and `cuMemHostRegister` hold the driver for their own length instead. A
//! call that stalls has to be made when no lane has work in flight.
//!
//! [`DeferredCalls`] is a [`LatticeSource`] that holds such calls until that moment. It belongs to a device
//! (`cuda::Device::attach_deferral` in the `cuda` feature), and what the device
//! allocates and loads (`DeviceMemory::free`, `PinnedHost::trim`, dropping an `Imported`, and caller-deferred
//! driver calls such as module unloads) queues its call through a [`Deferral`], the producer handle, instead of
//! making it where the resource is dropped.
//!
//! - **Ownership.** The owner keeps the `Arc<DeferredCalls>`. The device holds only a [`WeakDeferral`] and the source holds the
//!   lane pool weakly, so a queued call that owns the device (it must keep the context alive) does not keep the source alive:
//!   when the owner lets go, the source drops and makes what is still queued; the device then makes its calls where they are
//!   dropped.
//! - **One consumer.** The calls are made by one thread at a time, in the order they were queued, each exactly once: the
//!   consumer's end of the queue lives in the source's [`SourceCell`]. A call is made inside the cell, and a drain also
//!   makes the calls queued while it runs. A thread that finds the cell entered does not see an empty queue, it sees a
//!   busy one: [`DeferredCalls::drain`] returns 0 at once and [`DeferredCalls::run_through`] waits.
//! - **Key frames.** The calls leave as blocking key frames, pushed by `request`, never handed out by `pull`:
//!   [`DeferredCalls::pull`] hands out nothing and pushes nothing. The owner gives the source a receiver that is a vertex of
//!   the lattice that may block (`add_downstream`) and whose workers visit the source, and asks for frames with `request`.
//!   A receiver that requests once and is never visited again (an executor terminal's `add_upstream` does) never gets a
//!   later call: frees never drain, and `drain_soon` and the bounds do nothing. A frame drains the whole queue.
//! - **When the frame leaves.** Only a worker's `request` on the source pushes it, when calls are queued and either the attached lane pool has nothing in flight ([`LanePool::idle`], every lane's last marker reached), or a
//!   bound is passed (the queued **device** bytes reach [`Bounds::max_bytes`], or the oldest call has waited
//!   [`Bounds::max_age`]), or a thread asked for one with [`DeferredCalls::drain_soon`]. **A forced drain stalls every
//!   stream's markers for as long as the kernels running at that moment.** `defer` and `drain_soon` only queue and set a
//!   flag; they never push, so a call or a drain request waits for the next `request` a worker makes on the source (a
//!   worker that finds nothing to do asks again on every cycle).
//! - **Bytes.** A call carries the bytes it gives back and where ([`Place`]): [`DeferredCalls::pending_bytes`] says how
//!   much, per place, for a planner that counts it as certain reclaim.
//! - **Tickets.** `defer` returns a [`Ticket`]. [`DeferredCalls::run_through`] makes every call that is queued when it is
//!   called, which includes the ticket's, on the calling thread: it becomes the consumer as soon as the cell is free and
//!   makes as many calls as had been counted when it was called (a producer counts before it claims its place, and a place
//!   claimed and not yet published ends what a drain can see, so it waits for that too), so it cannot return before the
//!   ticket's call has been made. It is for the owner that
//!   cannot go on without the memory (an allocation that ran out of it), never for a thread that must not block: those use
//!   `drain_soon`.
//! - **Panics.** Each call runs under `catch_unwind`; a panic is counted ([`DeferredCalls::panicked`]) and the rest still run.
//! - **Drop.** Dropping the source makes the calls still queued, on the dropping thread: a deferred free is a promise to free,
//!   and the values a call owns (a mapping that must be unmapped after it is unregistered) are never dropped unrun. A call
//!   queued after [`DeferredCalls::stop`] is made by its caller, at once.
//!
//! The queue is lock-free. A `defer` makes one allocation (the boxed call) and a chunk of the queue per 64 calls (pooled).

use euhedral_data_structures::sync::Callback;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering, fence};
use std::sync::{Arc, OnceLock, Weak};
use std::time::{Duration, Instant};

use euhedral_core::flow_control::RoutingPolicy;
use euhedral_core::frames::{FrameBox, RunnableFrame};
use euhedral_core::generics::{DownstreamSlot, LatticeReceiver, LatticeSource, SourceCell};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::HotScope;
use euhedral_graph::LanePool;

/// A position in the queue: a call's ticket is its number among the calls queued.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Ticket(u64);

impl Ticket {
    /// The ticket of nothing queued: already reached.
    pub const NONE: Ticket = Ticket(0);
}

/// Where the memory a call gives back is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// Device memory: counts toward [`Bounds::max_bytes`] and toward a device planner's reclaim.
    Device,
    /// Pinned or other host memory.
    Host,
}

/// When a drain is forced although lanes have work in flight.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bounds {
    /// Queued device bytes (the sizes the callers gave `defer`) that force a drain.
    pub max_bytes: u64,
    /// How long the oldest queued call may wait before a drain is forced.
    pub max_age: Duration,
}

impl Default for Bounds {
    fn default() -> Self {
        Bounds {
            max_bytes: 512 << 20,
            max_age: Duration::from_secs(1),
        }
    }
}

struct Call {
    place: Place,
    bytes: u64,
    /// When it was queued: milliseconds since the source's start, plus one.
    at: u64,
    run: Box<dyn FnOnce() + Send>,
}

/// The consumer's plain state, entered by one thread at a time.
struct Drain {
    consumer: Consumer<Call, Single>,
    /// Calls made so far (the value `completed` publishes).
    made: u64,
}

thread_local! {
    /// This thread is inside a drain (a call made by it is running): a nested wait would never end.
    static DRAINING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The deferred calls of one device: a `LatticeSource` of key frames with one consumer. See the [module](self).
pub struct DeferredCalls {
    // Held so the queue outlives its two ends.
    _queue: MpscQueue<Call>,
    producer: Producer<Call, Multi>,
    drain: SourceCell<Drain>,
    /// Calls queued: each `defer` adds one before it claims its place in the queue, so a call that is being offered is counted
    /// and a place claimed is always counted.
    queued: AtomicU64,
    /// Calls made (the consumer publishes after each).
    completed: AtomicU64,
    /// Bytes queued and not yet made, per place.
    device_bytes: AtomicU64,
    host_bytes: AtomicU64,
    /// When the oldest queued call was queued (its `at`); 0 when the queue is empty.
    oldest: AtomicU64,
    epoch: Instant,
    panicked: AtomicU64,
    /// After `stop`, `defer` makes its call at once.
    stopped: AtomicBool,
    /// A thread asked for a drain (`drain_soon`); the next drain frame clears it.
    drain_requested: AtomicBool,
    bounds: Bounds,
    pool: OnceLock<Weak<LanePool>>,
    downstream: DownstreamSlot,
    /// Frames the owner asked for and has not been given (`u64::MAX`: unbounded). Only `request` touches it.
    demand: SourceCell<u64>,
    /// A drain frame is out (pushed and not yet finished or dropped).
    frame_out: AtomicBool,
    me: Weak<DeferredCalls>,
    #[cfg(test)]
    hooks: Hooks,
}

/// Test points between a producer's count and its offer, and after a call is counted made.
#[cfg(test)]
#[derive(Default)]
struct Hooks {
    after_count: std::sync::Mutex<Option<Arc<dyn Fn() + Send + Sync>>>,
    after_made: std::sync::Mutex<Option<Arc<dyn Fn() + Send + Sync>>>,
}

#[cfg(test)]
impl Hooks {
    fn run(slot: &std::sync::Mutex<Option<Arc<dyn Fn() + Send + Sync>>>) {
        let hook = slot.lock().unwrap().clone();
        if let Some(hook) = hook {
            hook();
        }
    }
}

impl fmt::Debug for DeferredCalls {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeferredCalls")
            .field("pending", &self.pending())
            .field("device_bytes", &self.pending_bytes(Place::Device))
            .field("host_bytes", &self.pending_bytes(Place::Host))
            .field("panicked", &self.panicked())
            .finish_non_exhaustive()
    }
}

/// Returned when a lane pool is attached already.
#[derive(Debug, PartialEq, Eq)]
pub struct PoolAttached;

/// The producer end: any thread queues a call through it. Cloning shares the same queue.
#[derive(Clone)]
pub struct Deferral(Arc<DeferredCalls>);

impl fmt::Debug for Deferral {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// A [`Deferral`] that does not keep the source alive: what a device holds.
#[derive(Clone, Debug)]
pub struct WeakDeferral(Weak<DeferredCalls>);

impl WeakDeferral {
    /// The producer end, or `None` once the owner has let go of the source.
    pub fn upgrade(&self) -> Option<Deferral> {
        self.0.upgrade().map(Deferral)
    }
}

impl Deferral {
    /// Queues `call` (`bytes` is the memory it gives back at `place`, 0 if none) and returns its ticket. Never waits and
    /// pushes nothing: the drain frame leaves at the next worker `request` on the source.
    pub fn defer(&self, place: Place, bytes: u64, call: impl FnOnce() + Send + 'static) -> Ticket {
        self.0.push(place, bytes, Box::new(call))
    }

    /// A handle that does not keep the source alive.
    pub fn downgrade(&self) -> WeakDeferral {
        WeakDeferral(Arc::downgrade(&self.0))
    }

    /// The ticket of the last call queued.
    pub fn last_ticket(&self) -> Ticket {
        self.0.last_ticket()
    }

    /// Makes the calls queued now, through `ticket`'s; see [`DeferredCalls::run_through`].
    pub fn run_through(&self, ticket: Ticket) -> bool {
        self.0.run_through(ticket)
    }

    /// Asks for a drain without waiting for it; see [`DeferredCalls::drain_soon`].
    pub fn drain_soon(&self) {
        self.0.drain_soon();
    }

    /// Whether a drain can still be asked for: the source is not stopped and its downstream has not completed. A thread that waits
    /// for memory the queue holds checks it, so that it does not wait for a drain that no frame will make (at a shutdown).
    pub fn can_drain(&self) -> bool {
        self.0.can_drain()
    }

    /// How many calls wait, including calls on their way into the queue.
    pub fn pending(&self) -> usize {
        self.0.pending()
    }

    /// The memory the waiting calls give back at `place`.
    pub fn pending_bytes(&self, place: Place) -> u64 {
        self.0.pending_bytes(place)
    }

    /// For an allocation that failed for lack of memory, on a thread that may block: makes the calls that were waiting, on
    /// this thread (waiting for a drain that is running), and says whether any were, so the allocation is worth trying once
    /// more.
    pub fn reclaim(&self) -> bool {
        self.0.reclaim()
    }
}

impl DeferredCalls {
    /// An empty source with `bounds`. Give it a receiver with `add_downstream` and frames with `request`, and the device's
    /// lane pool with [`attach_pool`](Self::attach_pool).
    pub fn new(bounds: Bounds) -> Arc<Self> {
        let queue = MpscQueue::with_pool(64, 4);
        let producer = queue.producer();
        let consumer = queue.consumer();
        Arc::new_cyclic(|me| DeferredCalls {
            _queue: queue,
            producer,
            drain: SourceCell::new(Drain { consumer, made: 0 }),
            queued: AtomicU64::new(0),
            completed: AtomicU64::new(0),
            device_bytes: AtomicU64::new(0),
            host_bytes: AtomicU64::new(0),
            oldest: AtomicU64::new(0),
            epoch: Instant::now(),
            panicked: AtomicU64::new(0),
            stopped: AtomicBool::new(false),
            drain_requested: AtomicBool::new(false),
            bounds,
            pool: OnceLock::new(),
            downstream: DownstreamSlot::new(),
            demand: SourceCell::new(0),
            frame_out: AtomicBool::new(false),
            me: me.clone(),
            #[cfg(test)]
            hooks: Hooks::default(),
        })
    }

    /// The producer handle.
    pub fn handle(self: &Arc<Self>) -> Deferral {
        Deferral(self.clone())
    }

    /// The lane pool whose idle moments release the calls (once). The source holds it weakly: a pool that is gone is never idle.
    pub fn attach_pool(&self, pool: &Arc<LanePool>) -> Result<(), PoolAttached> {
        self.pool
            .set(Arc::downgrade(pool))
            .map_err(|_| PoolAttached)
    }

    /// Ends deferral: from now on `defer` makes its call at once, on the calling thread. The owner's stop is `stop()`, then
    /// `drain()` once the last user of the device has let go; a call that raced `stop` and was queued after that drain is made
    /// when the source drops.
    pub fn stop(&self) {
        self.stopped.store(true, Ordering::Relaxed);
    }

    /// Whether frames can still leave: not [stopped](Self::stop), and the downstream has not completed (`complete`, which the owner
    /// calls when the lattice that makes the drains is closing). Calls queued before then wait for the owner's `drain` or the drop.
    pub fn can_drain(&self) -> bool {
        !self.stopped.load(Ordering::Relaxed) && !self.downstream.is_complete()
    }

    /// How many calls wait, including calls on their way into the queue.
    pub fn pending(&self) -> usize {
        let queued = self.queued.load(Ordering::Relaxed);
        let made = self.completed.load(Ordering::Relaxed);
        usize::try_from(queued.saturating_sub(made)).unwrap_or(usize::MAX)
    }

    /// The memory the waiting calls give back at `place` (what the callers said): memory the owner's books may count as certain
    /// reclaim.
    pub fn pending_bytes(&self, place: Place) -> u64 {
        match place {
            Place::Device => self.device_bytes.load(Ordering::Relaxed),
            Place::Host => self.host_bytes.load(Ordering::Relaxed),
        }
    }

    /// Calls that panicked (the rest of the queue still ran).
    pub fn panicked(&self) -> u64 {
        self.panicked.load(Ordering::Relaxed)
    }

    /// The ticket of the last call queued.
    pub fn last_ticket(&self) -> Ticket {
        Ticket(self.queued.load(Ordering::Relaxed))
    }

    fn bytes_of(&self, place: Place) -> &AtomicU64 {
        match place {
            Place::Device => &self.device_bytes,
            Place::Host => &self.host_bytes,
        }
    }

    fn now(&self) -> u64 {
        self.epoch.elapsed().as_millis() as u64 + 1
    }

    fn push(&self, place: Place, bytes: u64, run: Box<dyn FnOnce() + Send>) -> Ticket {
        if self.stopped.load(Ordering::Relaxed) {
            run_call(&self.panicked, run);
            return self.last_ticket();
        }
        let at = self.now();
        // Counted before the place is claimed: any place claimed before a thread reads `queued` was counted by then, whether or
        // not its call is published yet (`run_through` waits for that many calls). The count is of calls being offered too.
        let ticket = Ticket(self.queued.fetch_add(1, Ordering::AcqRel) + 1);
        #[cfg(test)]
        Hooks::run(&self.hooks.after_count);
        self.bytes_of(place).fetch_add(bytes, Ordering::Relaxed);
        // `MpscQueue::with_pool` is unbounded and `offer` hands an item back only when a bounded queue is full, so it cannot
        // refuse. There is no recovery path on purpose: a call that was counted and not queued would never be made, and a
        // `run_through` that read the count would wait for it for ever.
        if self
            .producer
            .offer(Call {
                place,
                bytes,
                at,
                run,
            })
            .is_err()
        {
            unreachable!("an unbounded queue never refuses a call");
        }
        // After the offer, and a full fence between the two sides: either the consumer that just emptied the queue sees this call
        // when it looks for the next oldest, or this store comes after its reset.
        fence(Ordering::SeqCst);
        let _ = self
            .oldest
            .compare_exchange(0, at, Ordering::Relaxed, Ordering::Relaxed);
        ticket
    }

    /// Whether the oldest call has waited too long or the queued device bytes passed their bound.
    fn forced(&self) -> bool {
        if self.pending_bytes(Place::Device) >= self.bounds.max_bytes {
            return true;
        }
        let oldest = self.oldest.load(Ordering::Relaxed);
        oldest != 0 && self.now().saturating_sub(oldest) >= self.bounds.max_age.as_millis() as u64
    }

    fn quiet(&self) -> bool {
        self.pool
            .get()
            .and_then(Weak::upgrade)
            .is_some_and(|pool| pool.idle())
    }

    /// Whether the drain frame is wanted: calls wait, no drain frame is out, and the pool is idle, a bound is passed or a
    /// drain was asked for. Cheap when nothing waits (two atomic loads).
    fn due(&self) -> bool {
        self.pending() != 0
            && !self.frame_out.load(Ordering::Relaxed)
            && (self.drain_requested.load(Ordering::Relaxed) || self.forced() || self.quiet())
    }

    /// Asks for a drain without waiting for it: sets a flag and nothing else. The next worker `request` on the source
    /// (when a downstream asked for frames) pushes the drain frame, and whichever thread runs it makes the calls. For a
    /// thread that must not block (a lane's worker that found the memory it wants is waiting in the queue).
    pub fn drain_soon(&self) {
        self.drain_requested.store(true, Ordering::Relaxed);
    }

    fn push_frame(&self, demand: &mut u64) {
        let Some(me) = self.me.upgrade() else { return };
        let Some(receiver) = self.downstream.fast_receiver() else {
            return;
        };
        if self.downstream.is_complete() || self.frame_out.swap(true, Ordering::Relaxed) {
            return;
        }
        // One frame of the demand; `u64::MAX` is unbounded.
        if *demand == 0 {
            self.frame_out.store(false, Ordering::Relaxed);
            return;
        }
        if *demand != u64::MAX {
            *demand -= 1;
        }
        // The guard clears `frame_out` when the frame is dropped, run or not (a killed frame is dropped unrun).
        struct Out(Arc<DeferredCalls>);
        impl Drop for Out {
            fn drop(&mut self) {
                self.0.frame_out.store(false, Ordering::Relaxed);
            }
        }
        let out = Out(me);
        let id =
            euhedral_hashing::hasher_api::mix_with_zero_check(Arc::as_ptr(&out.0) as usize as u64);
        let frame = RunnableFrame::new(
            id,
            Arc::new(move || {
                out.0.drain_requested.store(false, Ordering::Relaxed);
                out.0.drain();
            }),
        );
        let mut frame = frame.into_box();
        // A drain blocks: the mark a placement policy reads to keep such a frame off the workers that run short work.
        frame
            .header_mut()
            .set_routing_policy(RoutingPolicy::CacheLocal);
        receiver.push(frame);
    }

    /// Makes the calls that are queued, in order, on this thread, and returns how many it made. Returns 0 at once, having
    /// made none, when another thread (or this one, inside a call) is draining: the queue is then busy, not empty
    /// (`pending` says). Never waits.
    pub fn drain(&self) -> usize {
        let _cold = HotScope::leave();
        let Some(mut drain) = self.drain.try_enter() else {
            return 0;
        };
        let was = DRAINING.replace(true);
        let made = self.make_all(&mut drain);
        DRAINING.set(was);
        made
    }

    fn make_all(&self, drain: &mut Drain) -> usize {
        let mut ran = 0;
        while let Some(call) = drain.consumer.poll() {
            run_call(&self.panicked, call.run);
            drain.made += 1;
            ran += 1;
            self.bytes_of(call.place)
                .fetch_sub(call.bytes, Ordering::Relaxed);
            self.completed.store(drain.made, Ordering::Release);
            #[cfg(test)]
            Hooks::run(&self.hooks.after_made);
        }
        // The oldest is what is left: nothing (reset, then look again, with the producers' fence), or the next call.
        self.oldest.store(0, Ordering::Relaxed);
        fence(Ordering::SeqCst);
        if let Some(next) = drain.consumer.peek() {
            self.oldest.store(next.at, Ordering::Relaxed);
        }
        ran
    }

    /// Makes every call that is queued when it is called, which includes `ticket`'s, on this thread, waiting for a drain
    /// another thread is running and for a producer that has counted its call and not yet published it: it becomes the
    /// consumer as soon as the cell is free, and it does not return before as many calls have been made as were counted when
    /// it was called, so it never returns before the ticket's call has been made. Returns `false` only when called from
    /// inside a call (it cannot wait for itself). For an allocation that ran out of memory: a build-time call, which may
    /// block.
    #[allow(
        clippy::disallowed_methods,
        reason = "LIFECYCLE(deferred-wait): a build-time call waits for the drain that holds the calls it needs"
    )]
    pub fn run_through(&self, ticket: Ticket) -> bool {
        if ticket == Ticket::NONE {
            return true;
        }
        let _cold = HotScope::leave();
        // Every call counted so far, which includes every place claimed before this load, the ticket's call's among them: a
        // producer counts before it claims, and this thread's own claim comes after those it read from. The calls are made in
        // the order of the places, so once this many are made the ticket's is. A call counted and not yet published is made
        // as soon as its thread, which is running, publishes it.
        let target = self.queued.load(Ordering::Acquire);
        loop {
            if DRAINING.get() {
                return false;
            }
            if self.completed.load(Ordering::Acquire) >= target {
                return true;
            }
            if let Some(mut drain) = self.drain.try_enter() {
                // The queue ends at the first place that is claimed and not yet published, so a drain can stop short of calls
                // that are counted. The cell is left between tries so that a drain or another waiter is not held up.
                let was = DRAINING.replace(true);
                self.make_all(&mut drain);
                DRAINING.set(was);
                if drain.made >= target {
                    return true;
                }
            }
            std::thread::yield_now();
        }
    }

    /// For an allocation that failed for lack of memory, on a thread that may block: makes the calls that were waiting and
    /// says whether any were.
    pub fn reclaim(&self) -> bool {
        if self.pending() == 0 {
            return false;
        }
        self.run_through(self.last_ticket())
    }
}

fn run_call(panicked: &AtomicU64, call: Box<dyn FnOnce() + Send>) {
    if catch_unwind(AssertUnwindSafe(call)).is_err() {
        panicked.fetch_add(1, Ordering::Relaxed);
    }
}

impl Drop for DeferredCalls {
    fn drop(&mut self) {
        let _cold = HotScope::leave();
        let drain = self.drain.get_mut();
        while let Some(call) = drain.consumer.poll() {
            run_call(&self.panicked, call.run);
        }
    }
}

impl LatticeSource for DeferredCalls {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    /// Hands out nothing: the calls leave as key frames, pushed by [`request`](Self::request).
    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    /// Banks `demand` frames (`u64::MAX`: unbounded) and pushes the drain frame if the conditions hold (see the
    /// [module](self)). This is the only place a frame leaves: `defer` and `drain_soon` never push.
    fn request(&self, demand: u64) {
        if demand == 0 || self.downstream.is_complete() {
            return;
        }
        let Some(mut banked) = self.demand.try_enter() else {
            return;
        };
        *banked = banked.saturating_add(demand);
        if self.due() {
            self.push_frame(&mut banked);
        }
    }

    /// Stops pushing frames and tells the downstream. The calls still queued stay for [`drain`](DeferredCalls::drain) and the
    /// drop.
    fn complete(&self) {
        self.downstream.complete_and_fire();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }

    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        self.downstream.on_complete(callback)
    }
}

#[cfg(test)]
#[path = "../tests/unit/deferred.rs"]
mod tests;
