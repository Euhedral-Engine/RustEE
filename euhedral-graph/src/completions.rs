//! Completions found by polls (the upstream Java `GpuCompletions`).

use std::any::Any;
use std::cell::Cell;
use std::collections::hash_map::Entry;
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::mem;
use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, AtomicUsize, Ordering, fence};
use std::sync::{Arc, Weak};
#[cfg(feature = "testing")]
use std::time::Duration;
use std::time::Instant;

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    DownstreamSlot, KeyPacing, KeySlot, LatticeReceiver, LatticeSource, SourceCell, SourceGuard,
};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_data_structures::collections::{IndexedHeap, ListHead, ListLink, Slab};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single, SpscQueue};
use euhedral_data_structures::sync::HotScope;
use euhedral_hashing::hasher_api::mix_with_zero_check;

use euhedral_core::metrics::Histogram;

use crate::lanes::{LanePool, Marker, RetireCell, RetireNotify};
#[cfg(feature = "testing")]
use crate::testing::StepClock;

/// Timer state discriminants shared between [`TimerHandle`] and `Waits::At`.
const TIMER_ARMED: u8 = 0;
const TIMER_CANCELED: u8 = 1;
const TIMER_FIRED: u8 = 2;

/// Why a [`Completions`] registration was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompletionRefusal {
    /// The source is complete: it takes no registration.
    Complete = 0,
    /// The source has no lanes ([`Completions::without_lanes`]): it takes no marker.
    NoLanes = 1,
}

/// A registration [`Completions`] refused: what the caller passed, untouched, and why.
///
/// The refusal runs no lifecycle method on the frame and drops nothing: the caller decides what becomes of it.
pub struct CompletionRefused<T> {
    /// Why the registration was refused.
    pub reason: CompletionRefusal,
    /// What the caller passed, exactly as passed: the frame, with its `Ready`, `RetireCell`, marker or `Pending`
    /// when the method took one (a tuple, frame last), and only the frame for [`Completions::at`].
    pub refused: T,
}

impl<T> CompletionRefused<T> {
    /// Why the registration was refused.
    pub fn reason(&self) -> CompletionRefusal {
        self.reason
    }

    /// Returns what the caller passed.
    pub fn into_inner(self) -> T {
        self.refused
    }
}

impl<T> fmt::Debug for CompletionRefused<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompletionRefused")
            .field("reason", &self.reason)
            .finish_non_exhaustive()
    }
}

impl<T> fmt::Display for CompletionRefused<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.reason {
            CompletionRefusal::Complete => f.write_str("the completions source is complete"),
            CompletionRefusal::NoLanes => f.write_str("the completions source has no lanes"),
        }
    }
}

impl<T> std::error::Error for CompletionRefused<T> {}

/// What [`Completions::after`] hands back when it refuses.
type ReadyAndFrame = (Box<dyn Ready>, FrameBox);

/// What the crate's wake-up registration hands back when it refuses.
type WakeAndFrame = (Arc<dyn Wake>, FrameBox);

/// Handle returned by [`Completions::at`] that cancels the timer before it fires.
///
/// Dropping a `TimerHandle` without calling [`cancel`](Self::cancel) leaves the timer armed.
#[derive(Clone)]
pub struct TimerHandle {
    state: Arc<AtomicU8>,
    timer_id: u64,
    source: Weak<Completions>,
}

impl fmt::Debug for TimerHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let state = match self.state.load(Ordering::Acquire) {
            TIMER_ARMED => "Armed",
            TIMER_CANCELED => "Canceled",
            TIMER_FIRED => "Fired",
            _ => "Unknown",
        };
        f.debug_struct("TimerHandle")
            .field("timer_id", &self.timer_id)
            .field("state", &state)
            .finish()
    }
}

impl TimerHandle {
    /// Cancels the timer before it fires. Lock-free and safe to call from any thread or hot path.
    ///
    /// Returns `true` if this call won the cancellation: on the next poll or reap, the timer is
    /// removed from the timer heap in `O(log T)` without waiting for its deadline, its frame is
    /// dropped plainly (no lifecycle method runs: the caller asked for the end), and `pending` is decremented.
    ///
    /// Returns `false` with no side effects if the timer was already canceled, already fired, or
    /// its [`Completions`] source has already completed or been dropped.
    pub fn cancel(&self) -> bool {
        let _hot = HotScope::enter();
        let Some(source) = self.source.upgrade() else {
            return false;
        };
        if source.complete.load(Ordering::Acquire) {
            return false;
        }
        if self
            .state
            .compare_exchange(
                TIMER_ARMED,
                TIMER_CANCELED,
                Ordering::AcqRel,
                Ordering::Acquire,
            )
            .is_err()
        {
            return false;
        }
        // The queue is unbounded: an offer is never refused.
        let _ = source.incoming.offer(Slot::CancelTimer(self.timer_id));
        source.events.fetch_add(1, Ordering::Release);
        if source.complete.load(Ordering::SeqCst) {
            source.sweep();
        }
        true
    }
}

/// Where a [`Completions`] reads its current instant.
pub(crate) enum Clock {
    Wall(Instant),
    #[cfg(feature = "testing")]
    Stepped {
        epoch: Instant,
        clock: Arc<StepClock>,
    },
}

impl Clock {
    pub(crate) fn wall() -> Self {
        Self::Wall(Instant::now())
    }

    #[cfg(feature = "testing")]
    pub(crate) fn stepped(clock: Arc<StepClock>) -> Self {
        Self::Stepped {
            epoch: Instant::now(),
            clock,
        }
    }

    fn epoch(&self) -> Instant {
        match self {
            Self::Wall(epoch) => *epoch,
            #[cfg(feature = "testing")]
            Self::Stepped { epoch, .. } => *epoch,
        }
    }

    pub(crate) fn now(&self) -> Instant {
        match self {
            Self::Wall(_) => Instant::now(),
            #[cfg(feature = "testing")]
            Self::Stepped { epoch, clock } => *epoch + Duration::from_nanos(clock.now_ns()),
        }
    }
}

/// Whether an operation has completed. One cheap query; never blocks.
pub trait Ready: Send {
    fn is_ready(&mut self) -> bool;
}

/// A condition that its owner keeps and registers again and again ([`Completions::after_wake`]): polled through a
/// shared reference, so the registration holds a clone of an `Arc` and allocates nothing. The owner prepares the
/// condition before each registration and does not touch it again until the frame it was registered with has been
/// emitted.
pub(crate) trait Wake: Send + Sync {
    /// Whether the condition holds now. Called by the polling thread, once per poll, until it does.
    fn is_ready(&self) -> bool;
}

/// An operation in flight and what continues it: polled until it yields the continuation frame. Use
/// it when the completion carries a result (a result fetched from a driver without
/// waiting, a model's output); use [`Completions::after`] when it doesn't.
pub trait Pending: Send {
    /// `Some(frame)` once the operation completed (the frame carries its result or its error);
    /// `None` while it is in flight. Never blocks.
    fn poll(&mut self) -> Option<FrameBox>;
}

/// A [`LatticeSource`] of continuations behind completions.
///
/// [`after`](Self::after), [`after_marker`](Self::after_marker), [`at`](Self::at) and
/// [`register`](Self::register) may be called from any thread. **Looking at the operations is a frame's
/// work.** `request` and `pull` run at every visit of a worker, and querying every operation that waits (with the
/// application's code) is high-frequency work, so they hand out the continuations that are already ready, within the
/// demand, and query no operation. While operations wait and no poll frame is out,
/// `request` pushes the source's one key frame, the *poll frame*, and a worker runs it like any other frame. The poll is
/// long work (every registration, and the application's `Pending::poll` code, whatever it costs), so it leaves only
/// through a `request`'s push. A `pull` neither pushes it nor hands it out: a worker that was handed it by a pull would
/// run it through its executor while it holds the handle's lock, and nothing else could take ready work. Its `execute` ([`reap`](Self::reap)) queries each pending operation once (a completion's `is_ready`, a
/// [`Pending`]'s `poll`, a marker, a timer) and queues the continuations of those that completed, in the
/// order they were registered, for the hand-out. When the frame has run it goes home, and the next `request`
/// may push it again, but only when there is something to look at, so that a source that only waits reads
/// unproductive and the worker parks: a registration since the last poll, a timer's deadline (`at`; a timer is not
/// polled before it), a bell that rang (`after_retired`: the lane's callback rings the source's bell when it fills the
/// cell, so the wait costs nothing until then), or, for a wait that can only be polled blind (a marker, a `Ready`, a
/// `Wake`, a `Pending`), the end of a window of time after an empty poll (16 us, doubling to 100 us:
/// [`KeyPacing`]). A find ends the window.
/// If a query panics (a `Ready`, a `Wake`, a `Pending`), its entry is finished without running (or dropped), counted
/// ([`panicked`](Self::panicked)) and logged, and the entries behind it are queried all the same. So an operation's query is measured as the frame's cost, and nothing is pushed while
/// nothing waits.
///
/// **Driving it by hand** (tests, or any caller outside a lattice): call [`reap`](Self::reap), which does
/// what the poll frame does, then `pull`, which hands the ready continuations to its `consumer`. A reap
/// finds only what completed by then: reap and pull again until the continuations you expect came out.
///
/// A `pull` stops before the first ready continuation its `stop` matches, leaving it (and everything
/// registered after it) for a later hand-out; the lattice's direct pulls stop before ordered frames, which
/// then go out through `request`'s pushes and the lattice's routing, so continuations on one ordered lane
/// keep their registration order. A completed operation is never queried again.
///
/// **In-order delivery within a chain.** Continuations whose frames are ordered and share a routing hash (one
/// chain) are emitted in registration order whatever they wait on (a marker, a retirement, a `Ready`, a `Wake`): a
/// chain's head holds the rest until it completes, fails or is cancelled, and only heads are queried (the next entry
/// takes its place, and is queried in the same scan, once the head is found done). Timers have no chain (one clock
/// reading serves a scan, and a timer goes out at its own deadline), and a `Pending` has no frame to order until it
/// yields one. Operations of different chains, and unordered ones, are emitted as they are found.
///
/// A head that can never complete holds its chain until the consumer cancels it: nothing here times it out or
/// releases it. Cancelling is setting the kill switch of the frame; the next visit to the entry finds it, ends
/// it as a dead continuation (handed out, skipped by the executor, its `do_finally` ending what it holds) and
/// promotes the next entry of its chain. This holds for every waiting entry with a frame, chain or not: unordered
/// entries and timers too, so a cancelled timer an hour out does not occupy the source for the hour. A head that
/// panics in its query, or whose marker's pool is gone, ends the same way. A cancellation is found by the next visit
/// of the source (a poll, which a registration or a bell causes): it does not wake the source, and an entry that no
/// poll visits (one behind a head in a chain) ends when it becomes the head. A [`Pending`] has no frame to cancel.
/// A cancelled entry is not queried: its `do_finally` may run before its marker is reached, its retirement arrived or
/// its `Ready` got ready. A consumer whose frame stands
/// for work that may still use what it holds keeps that hold itself, past the cancellation: [`StageGraph`](crate::StageGraph)
/// hands a marker to a wait whose frame has no kill switch and no order, and keeps a host completion's `Ready` in the
/// frame (the entry only polls it) to register it again the same way, so no chain holds it and no cancellation ends it.
///
/// A continuation is handed out even if its frame has died (its kill switch is set): the executor then
/// skips it and runs its `do_finally`, which ends what it holds. An entry whose condition never arrives
/// while the source is alive (and whose frame is not killed) stays pending indefinitely and keeps its
/// frame and held resources alive; nothing times it out.
///
/// [`LatticeSource::complete`] sets the complete flag, offers one `Closed` marker into the incoming queue,
/// and notifies the downstream receiver once. A completed source ignores further `request`s and pushes no
/// poll frame:
/// - Entries already pending ahead of the `Closed` marker are not canceled by `complete` itself. A manual
///   [`reap`](Self::reap) and [`pull`](LatticeSource::pull) can still emit them once ready, and any still
///   waiting or unpulled when the last reference to the source drops are given up (an alive frame goes to the
///   source's dead-letter queue as `SourceDropped`, if it has one, and any other frame is dropped plainly; no lifecycle
///   method runs) (or leaked and counted in [`leaked_unreached`](Self::leaked_unreached) if
///   they wait on an unreached marker or an unarrived retirement cell; a [`Pending`] is dropped). Callers
///   that want in-flight registrations (such as device markers before dropping a [`LanePool`]) emitted by
///   the lattice before shutdown wait for [`pending`](Self::pending) to reach zero before calling
///   `complete`, though `complete` itself does not require it.
/// - Entries behind the `Closed` marker (registrations that raced `complete` before the flag was visible)
///   are canceled by the next poll ([`reap`](Self::reap): the poll frame, or a registration's own sweep) or
///   by the last drop of the source, given up the same way (again leaking unreached
///   markers and unarrived retirement cells, and dropping [`Pending`]). That cancellation does not panic:
///   only the polling or dropping thread sees it, and it cannot tell a misuse from a poll that was late. A
///   `request` or `pull` of a completed source cancels nothing (it runs no application code of its own).
///
/// Registering *after* `complete` is visible is refused: the registration methods return
/// [`CompletionRefused`], which hands back the frame and what came with it, untouched, with no lifecycle method run
/// and nothing dropped or counted. A registration that raced `complete` (it passed the check before the flag was set)
/// is given up as above. A [`Pending`] refused comes back to the caller as well.
pub struct Completions {
    /// The lanes polled for markers, held weakly: the pool's owner decides where the lanes are destroyed, and the
    /// source never keeps them alive for a frame it has emitted (a scan holds an upgrade only for one marker entry's
    /// query, and releases it before it emits a frame). A marker counts as reached when its lane says so, also after the source has
    /// completed. Once the pool is gone no marker is reached any more (see [`Completions::new`]). `None` for a
    /// source built [`without_lanes`](Self::without_lanes): it takes no markers, and none is ever reached.
    lanes: Option<Weak<LanePool>>,
    /// Registered since the last poll; any thread appends, lock-free. [`LatticeSource::complete`]
    /// appends one [`Slot::Closed`] marker: what is behind it was registered too late.
    incoming: Producer<Slot, Multi>,
    /// The polling side (the poll frame's, or a caller driving by hand): the queue's consumer, what
    /// it drained and has not found completed, and the end of the queue the completed continuations go to.
    /// State the holder mutates, so a `SourceCell`: [`reap`](Self::reap) enters it, a late registration's
    /// sweep enters it only if free, and whoever finds it entered leaves its work to the holder, which
    /// looks for it after letting go.
    poll: SourceCell<Poll>,
    /// The hand-out side (`request` and `pull`): the continuations found completed, waiting to go out.
    out: SourceCell<Out>,
    /// A sweep waiting for the holder of `poll`: set before the claim is tried, read by the holder
    /// after it releases.
    sweep_pending: AtomicBool,
    /// A request waiting for the holder of `out`; its demand is already banked in `demand`.
    request_pending: AtomicBool,
    /// Registered and not yet handed out.
    pending: AtomicUsize,
    /// Registered and not yet found completed: what a poll has to look at. The poll frame is pushed only
    /// while it is not zero.
    waiting: AtomicUsize,
    demand: AtomicU64,
    downstream: DownstreamSlot,
    complete: AtomicBool,
    /// Registrations whose marker was still unreached when they were cancelled, leaked (see
    /// `cancel`); shared, so it can be read after the drop.
    leaked: Arc<AtomicUsize>,
    /// How late each emission was, in µs, since the start (lock-free: polls record, readers copy).
    lateness: Histogram,
    /// The poll frame, while it is home.
    key: KeySlot<PollFrame>,
    /// The back-off of the poll frame while it polls blind (see [`KeyPacing`]).
    pacing: KeyPacing,
    /// The things that give the poll frame something new to look at: a registration (counted after it is queued) and a
    /// bell that rang (a retirement callback that filled its cell and pushed its slot). Shared with the cells that ring it.
    events: Arc<RetireNotify>,
    /// Weak self-handle handed to [`TimerHandle`]s created by [`at`](Self::at).
    self_weak: Weak<Self>,
    /// Monotonic identifier assigned to each timer registered via [`at`](Self::at).
    next_timer_id: AtomicU64,
    /// Where the source reads its current instant and measures deadline offsets from.
    clock: Clock,
    /// The earliest deadline of the timers waiting (`u64::MAX`: none), as the last poll saw them or a registration
    /// lowered it. A timer needs no polling before its deadline.
    next_at: AtomicU64,
    /// Some waiting entry can only be polled blind (a query that has no deadline and rings no bell).
    blind: AtomicBool,
    /// Entries whose query panicked: given up (their frame) or dropped, and counted.
    panicked: AtomicUsize,
    /// Where an alive frame goes when the source gives it up (see [`give_up`](Self::give_up)); none drops it plainly.
    dead_letters: Option<DeadLetterHandle>,
    /// Structural counters for unit tests verifying reap complexity without wall-clock timing.
    #[cfg(test)]
    reap_polled_visits: AtomicUsize,
    #[cfg(test)]
    reap_timer_peeks: AtomicUsize,
    #[cfg(test)]
    reap_timer_pops: AtomicUsize,
    #[cfg(test)]
    reap_retired_checks: AtomicUsize,
    #[cfg(test)]
    reap_killable_visits: AtomicUsize,
}

/// What travels through the registration queue.
enum Slot {
    Waiting(Waiting),
    /// Cancels an armed timer by its `timer_id`, removing it from `timer_heap` in `O(log T)`.
    CancelTimer(u64),
    /// Appended once, by `complete`, after it set the flag: everything behind it was registered
    /// after the source completed.
    Closed,
}

/// What only the polling side touches.
struct Poll {
    consumer: Consumer<Slot, Single>,
    /// Slab slot indices pushed by `RetireCell::arrive` for `O(1)` retirement wakeup.
    arrived_retirements: Consumer<usize, Single>,
    /// Drained from the queue, oldest first, and not yet found completed: the heads of the chains and the
    /// operations that have no chain.
    lists: Lists,
    /// The `Closed` marker was drained: whatever is drained from now on is late.
    closed: bool,
    /// Where the continuations found completed go, in the order they were found.
    ready: Producer<FrameBox, Single>,
}

/// Which active structure currently owns a waiting entry in [`Lists::slab`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ActiveKind {
    /// Held behind a chain's head (linked in `chains[chain]`, not yet active).
    Chained,
    /// Active timer stored in `timer_heap` (also in `killable` if its frame has a kill switch).
    Timer,
    /// Active `Waits::Retired` watched via [`RetireNotify`] (also in `killable` if its frame has a
    /// kill switch).
    RetiredWatched,
    /// Active entry polled on each reap (`Ready`, `Wake`, `Marker`, `Pending`, or blind `Retired`),
    /// linked in `polled` (or transiently in `deferred_polled` during a reap).
    Polled,
    /// Unlinked from its active structure and queued in `due_scratch` to be emitted during the
    /// current reap.
    Settling,
}

/// One waiting entry stored in [`Lists::slab`].
struct EntryNode {
    seq: u64,
    waiting: Waiting,
    kind: ActiveKind,
    /// Link for `polled` / `deferred_polled` (when `Polled`) or its chain's tail list (when
    /// `Chained`). Never linked into both at once.
    primary: ListLink,
    /// Link for `killable` (used only for `Timer` and `RetiredWatched` entries whose frame carries
    /// a kill switch).
    killable: ListLink,
}

/// The operations waiting, kept in a reusable [`Slab`] with `O(1)` intrusive lists and an
/// [`IndexedHeap`] for timers:
/// - Entries of one chain (ordered frames with one routing hash) wait in registration order behind
///   their chain's head (`chains[chain]`); only the head is active, and when it finishes the next
///   entry is promoted and evaluated in the same scan.
/// - Active timers (`Waits::At`) live in `timer_heap` (`O(1)` `next_at`, `O(k log T)` due pops).
/// - Active claimed retirements (`Waits::Retired` whose cell notifies this source) live in
///   `RetiredWatched` and wake via `arrived_retirements` in `O(1)` per arrival.
/// - Active blind-polled entries (`Ready`, `Wake`, `Marker`, `Pending`, or unclaimed `Retired`)
///   live in `polled`, with `O(1)` intrusive unlink on completion.
/// - Only `Timer` and `RetiredWatched` entries carrying a kill switch join `killable`, so plain
///   timers and retirements are never scanned while unready.
struct Lists {
    slab: Slab<EntryNode>,
    polled: ListHead,
    deferred_polled: ListHead,
    timer_heap: IndexedHeap<Instant>,
    /// Maps active timer ids to their `slab` slot for `O(log T)` cancellation via `timer_heap.remove`.
    timers_by_id: HashMap<u64, usize>,
    killable: ListHead,
    chains: HashMap<u64, ListHead>,
    next_seq: u64,
    /// Reusable buffer of `(seq, slot)` ready non-polled entries for the current reap.
    due_scratch: Vec<(u64, usize)>,
    /// Slots of `RetiredWatched` entries whose cell had already arrived when watched.
    ready_retired: Vec<usize>,
}

const INITIAL_REAP_SCRATCH: usize = 16;

impl Lists {
    fn new() -> Self {
        Self {
            slab: Slab::new(),
            polled: ListHead::new(),
            deferred_polled: ListHead::new(),
            timer_heap: IndexedHeap::new(),
            timers_by_id: HashMap::new(),
            killable: ListHead::new(),
            chains: HashMap::new(),
            next_seq: 0,
            due_scratch: Vec::with_capacity(INITIAL_REAP_SCRATCH),
            ready_retired: Vec::with_capacity(INITIAL_REAP_SCRATCH),
        }
    }

    /// Puts a registration behind its chain's last entry, or activates it as a head (or an entry
    /// without a chain).
    fn enqueue(&mut self, waiting: Waiting, notify: &Arc<RetireNotify>) {
        let seq = self.next_seq;
        self.next_seq += 1;
        let chain = waiting.what.chain();
        let slot = self.slab.insert(EntryNode {
            seq,
            waiting,
            kind: ActiveKind::Chained,
            primary: ListLink::new(),
            killable: ListLink::new(),
        });
        let Some(chain) = chain else {
            self.activate(slot, notify);
            return;
        };
        match self.chains.entry(chain) {
            Entry::Vacant(vacant) => {
                vacant.insert(ListHead::new());
                self.activate(slot, notify);
            }
            Entry::Occupied(mut occupied) => {
                let linked = occupied
                    .get_mut()
                    .push_back(&mut self.slab, slot, |node| &mut node.primary);
                debug_assert!(linked, "fresh chained entry must link cleanly");
            }
        }
    }

    /// Activates `slot` into the structure matching its wait kind.
    fn activate(&mut self, slot: usize, notify: &Arc<RetireNotify>) {
        enum Target {
            Timer {
                deadline: Instant,
                timer_id: u64,
                killable: bool,
            },
            RetiredWatched {
                already_arrived: bool,
                killable: bool,
            },
            Polled,
        }

        let target = match &self.slab[slot].waiting.what {
            Waits::At {
                deadline,
                frame,
                timer_id,
                ..
            } => Target::Timer {
                deadline: *deadline,
                timer_id: *timer_id,
                killable: frame.header().kill_switch().is_some(),
            },
            Waits::Retired(cell, frame) if cell.rings(notify) => match cell.watch(slot) {
                Ok(already_arrived) => Target::RetiredWatched {
                    already_arrived,
                    killable: frame.header().kill_switch().is_some(),
                },
                // Another active slot in this source is already watching this cell: poll blind.
                Err(()) => Target::Polled,
            },
            _ => Target::Polled,
        };

        match target {
            Target::Timer {
                deadline,
                timer_id,
                killable,
            } => {
                self.slab[slot].kind = ActiveKind::Timer;
                let pushed = self.timer_heap.push(slot, deadline);
                debug_assert!(pushed.is_ok(), "fresh timer slot must push into timer_heap");
                let prev = self.timers_by_id.insert(timer_id, slot);
                debug_assert!(prev.is_none(), "timer_id must be unique");
                if killable {
                    let linked = self
                        .killable
                        .push_back(&mut self.slab, slot, |node| &mut node.killable);
                    debug_assert!(linked, "fresh killable timer must link cleanly");
                }
            }
            Target::RetiredWatched {
                already_arrived,
                killable,
            } => {
                self.slab[slot].kind = ActiveKind::RetiredWatched;
                if killable {
                    let linked = self
                        .killable
                        .push_back(&mut self.slab, slot, |node| &mut node.killable);
                    debug_assert!(linked, "fresh killable retirement must link cleanly");
                }
                if already_arrived {
                    self.ready_retired.push(slot);
                }
            }
            Target::Polled => {
                self.slab[slot].kind = ActiveKind::Polled;
                let linked = self
                    .polled
                    .push_back(&mut self.slab, slot, |node| &mut node.primary);
                debug_assert!(linked, "fresh polled entry must link cleanly");
            }
        }
    }

    /// Pops the next waiting entry behind the finished head of `chain`, or removes `chain` when
    /// none remains.
    fn promote_chain(&mut self, chain: u64) -> Option<usize> {
        let tail = self.chains.get_mut(&chain)?;
        if let Some(next_slot) = tail.pop_front(&mut self.slab, |node| &mut node.primary) {
            return Some(next_slot);
        }
        self.chains.remove(&chain);
        None
    }

    /// Removes an active timer by `timer_id` in `O(log T)` via `timer_heap.remove`.
    fn cancel_timer(&mut self, timer_id: u64) -> Option<Waits> {
        let slot = self.timers_by_id.remove(&timer_id)?;
        debug_assert_eq!(
            self.slab[slot].kind,
            ActiveKind::Timer,
            "timers_by_id entry must be an active Timer"
        );
        let removed = self.timer_heap.remove(slot);
        debug_assert!(removed.is_some(), "canceled timer must exist in timer_heap");
        if self.slab[slot].killable.is_linked() {
            let ok = self
                .killable
                .unlink(&mut self.slab, slot, |node| &mut node.killable);
            debug_assert!(ok, "linked killable timer must unlink cleanly");
        }
        let node = self
            .slab
            .remove(slot)
            .expect("canceled timer slot must exist in slab");
        Some(node.waiting.what)
    }

    /// Everything still waiting, heads and tails, in registration order, for the last drop.
    fn take_all(&mut self, out: &mut Vec<Waits>) {
        self.polled.clear(&mut self.slab, |node| &mut node.primary);
        self.deferred_polled
            .clear(&mut self.slab, |node| &mut node.primary);
        self.killable
            .clear(&mut self.slab, |node| &mut node.killable);
        for tail in self.chains.values_mut() {
            tail.clear(&mut self.slab, |node| &mut node.primary);
        }
        self.chains.clear();
        self.timer_heap.clear();
        self.timers_by_id.clear();
        self.due_scratch.clear();
        self.ready_retired.clear();

        let mut remaining: Vec<(u64, Waits)> = Vec::with_capacity(self.slab.len());
        for (slot, node) in self.slab.drain() {
            if node.kind == ActiveKind::RetiredWatched
                && let Waits::Retired(cell, _) = &node.waiting.what
            {
                cell.unwatch(slot);
            }
            remaining.push((node.seq, node.waiting.what));
        }
        remaining.sort_unstable_by_key(|(seq, _)| *seq);
        out.extend(remaining.into_iter().map(|(_, what)| what));
    }
}

/// Outcome of querying one waiting entry inside `catch_unwind`.
enum QueryOutcome {
    Pending,
    Done(Option<FrameBox>),
    Panicked(Box<dyn Any + Send>),
}

/// What only the hand-out side touches.
struct Out {
    /// The continuations found completed, in the order they were found.
    ready: Consumer<FrameBox, Single>,
    /// Continuations a pull's `stop` matched, the oldest first: they go out before anything in `ready`.
    held: VecDeque<FrameBox>,
}

/// A registered operation and when it was last seen in flight. For an operation polled blind (a marker, a `Ready`, a
/// `Wake`, a `Pending`) the poll that finds it done measures its lateness from this: at most the time since the
/// previous look.
struct Waiting {
    what: Waits,
    last_seen: Instant,
}

enum Waits {
    Ready(Box<dyn Ready>, FrameBox),
    /// A condition its owner keeps (see [`Wake`]).
    Wake(Arc<dyn Wake>, FrameBox),
    Marker(Marker, FrameBox),
    /// A lane's retirement callback, named by the cell it fills.
    Retired(Arc<RetireCell>, FrameBox),
    At {
        deadline: Instant,
        frame: FrameBox,
        timer_id: u64,
        state: Arc<AtomicU8>,
    },
    Pending(Box<dyn Pending>),
}

impl Waits {
    /// The routing hash of the continuation's chain: `Some` when the frame is ordered and the operation is one a lane
    /// or an owner moves on (a marker, a retirement, a `Ready`, a `Wake`), so that frames with the same hash leave in
    /// registration order. A timer has none: one clock reading serves a whole scan, so timers cannot be found done
    /// out of order, and each goes out at its own deadline. A `Pending` has no frame until it yields one: no chain.
    fn chain(&self) -> Option<u64> {
        if matches!(self, Waits::At { .. }) {
            return None;
        }
        let header = self.frame()?.header();
        header.is_ordered().then(|| header.routing_hash())
    }

    /// The continuation, once there is one (a `Pending` has none until it yields).
    fn frame(&self) -> Option<&FrameBox> {
        match self {
            Waits::Ready(_, frame)
            | Waits::Wake(_, frame)
            | Waits::Marker(_, frame)
            | Waits::Retired(_, frame)
            | Waits::At { frame, .. } => Some(frame),
            Waits::Pending(_) => None,
        }
    }

    /// Whether the operation's frame was cancelled (its kill switch is set): the consumer's way to release an entry
    /// that can never complete, or not for a long time. It ends as found done at the next visit, so its frame is
    /// handed out, skipped by the executor, and its `do_finally` ends what it holds; in a chain the next entry takes
    /// its place. A `Pending` has no frame until it yields one: it is never cancelled.
    fn cancelled(&self) -> bool {
        self.frame().is_some_and(|frame| !frame.header().is_alive())
    }
}

/// A source whose work runs in one reusable key frame.
pub(crate) trait Keyed: Send + Sync + Sized + 'static {
    fn key(&self) -> &KeySlot<KeyFrame<Self>>;

    /// The key's work, run by the worker the key is pushed to.
    fn run_key(&self);
}

/// The key frame of a [`Keyed`] source. Its id hash and starting routing seed derive from the source's address so
/// distinct sources spread independently across workers.
pub(crate) struct KeyFrame<T: Keyed> {
    source: Weak<T>,
    /// Per-source push counter seeded from the source's id hash so each push routes independently.
    seed: u64,
}

/// The key frame of a [`Completions`]: its `execute` polls ([`Completions::reap`]).
type PollFrame = KeyFrame<Completions>;

impl<T: Keyed> KeyFrame<T> {
    pub(crate) fn new(source: Weak<T>) -> TypedFrame<Self> {
        let id = mix_with_zero_check(source.as_ptr().cast::<()>().addr() as u64);
        TypedFrame::new(FrameHeader::new(id), Self { source, seed: id })
    }

    /// Unordered, and a new routing hash for each push: the key may run on any worker.
    fn arm(frame: &mut TypedFrame<Self>) {
        let (header, body) = frame.parts_mut();
        body.seed = body.seed.wrapping_add(1);
        header.randomize_hash(body.seed);
    }

    /// Pushes `source`'s key to `receiver` if the key is home. The key is a control frame, not part of the demand.
    pub(crate) fn push(source: &T, receiver: &Arc<dyn LatticeReceiver>) {
        let Some(mut key) = source.key().take() else {
            return;
        };
        Self::arm(&mut key);
        receiver.push(key.into_box());
    }
}

impl<T: Keyed> Frame for KeyFrame<T> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(source) = self.source.upgrade() {
            source.run_key();
        }
        Ok(())
    }

    /// The key goes home. (A source that is gone has no home: the frame is dropped.)
    fn recycle(frame: TypedFrame<Self>) {
        if let Some(source) = frame.source.upgrade() {
            source.key().home(frame);
        }
    }
}

impl<T: Keyed> Drop for KeyFrame<T> {
    /// A key that is dropped without having run (a lattice that discarded it) must not strand the source: a new
    /// one goes home. A key that is homed does not get here, and there is no other: the slot is empty.
    fn drop(&mut self) {
        if let Some(source) = self.source.upgrade() {
            source
                .key()
                .home_replacement(KeyFrame::new(self.source.clone()), |frame| {
                    frame.source = Weak::new();
                });
        }
    }
}

impl Keyed for Completions {
    fn key(&self) -> &KeySlot<KeyFrame<Self>> {
        &self.key
    }

    fn run_key(&self) {
        // A blind poll that found nothing is followed by a window of time in which a visit pushes this frame only for
        // something new, so that the handle reads unproductive between polls and the worker parks.
        self.pacing.polling(self.events.load(Ordering::Acquire));
        if self.reap() > 0 {
            self.pacing.found();
        } else {
            self.pacing
                .empty_at(self.events.load(Ordering::Acquire), self.now());
        }
    }
}

/// Logs a caught panic payload and drops it inside `catch_unwind`, leaking any secondary panic
/// payload if that drop itself panics, so dropping a payload cannot escape or abort an active
/// unwind.
pub(crate) fn log_and_drop_panic(label: &str, panic: Box<dyn Any + Send>) {
    let message = panic
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| panic.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("non-string panic payload");
    log::error!("{label} panicked: {message}");
    if let Err(inner) = panic::catch_unwind(AssertUnwindSafe(|| drop(panic))) {
        mem::forget(inner);
    }
}

/// Gives up a frame its source can no longer carry: sent to `dead_letters` with `reason` (which drops a dead frame plainly), dropped
/// plainly when there is no queue or no `reason` (the frame's owner asked for the end). No lifecycle method
/// of the frame runs. Runs inside `catch_unwind` (also guarding the panic payload's drop), so a panicking `Drop` never
/// skips remaining frames and never aborts an active unwind.
fn give_up(
    frame: FrameBox,
    dead_letters: Option<&DeadLetterHandle>,
    reason: Option<DeadLetterReason>,
) {
    run_guarded(
        || match (dead_letters, reason) {
            (Some(handle), Some(reason)) => handle.send(frame, reason),
            _ => drop(frame),
        },
        "Completions frame give-up",
    );
}

/// Runs `action` inside `catch_unwind`, logging any panic and guarding the payload's drop.
fn run_guarded(action: impl FnOnce(), label: &str) {
    if let Err(panic) = panic::catch_unwind(AssertUnwindSafe(action)) {
        log_and_drop_panic(label, panic);
    }
}

impl Drop for Completions {
    /// The last owner lets go: no thread can register any more, and none will poll. What is still
    /// in the queue, and what was absorbed and never found completed, ends here through `Completions::cancel`
    /// (finished, or leaked when its marker is unreached), and so do the continuations that were found
    /// completed and never handed out, so no registration is left without an end. Every finalizer and
    /// user-object drop runs inside `catch_unwind` (with panic-payload drops caught too), so one
    /// panicking entry never skips the rest and never aborts an active unwind.
    fn drop(&mut self) {
        let events = &self.events;
        let poll = self.poll.get_mut();
        let mut ends = Self::absorb(poll, events);
        poll.lists.take_all(&mut ends);
        for what in ends {
            self.cancel(what, Some(DeadLetterReason::SourceDropped));
        }
        let dead_letters = self.dead_letters.as_ref();
        let out = self.out.get_mut();
        while let Some(frame) = out.held.pop_front() {
            give_up(frame, dead_letters, Some(DeadLetterReason::SourceDropped));
        }
        while let Some(frame) = out.ready.poll() {
            give_up(frame, dead_letters, Some(DeadLetterReason::SourceDropped));
        }
    }
}

/// Serves what was refused the poll while it was held, when a poll lets go. `serves` says whether the holder may also
/// serve the requests that arrived meanwhile, which pushes: a `request` and a poll frame may, a `pull` may not (it
/// only runs the sweeps; the requests wait in `request_pending` and the ready continuations in `out`, for the next
/// `pull` to hand out or the next `request` to serve).
struct AfterRelease<'a> {
    source: &'a Completions,
    armed: bool,
    serves: bool,
}

impl Drop for AfterRelease<'_> {
    fn drop(&mut self) {
        if !self.armed {
            return;
        }
        // The entry is a plain drop on the unwinding path: order the reads below after it.
        fence(Ordering::SeqCst);
        if std::thread::panicking() {
            run_guarded(
                || self.source.after_release(self.serves),
                "Completions post-release work",
            );
        } else {
            self.source.after_release(self.serves);
        }
    }
}

impl fmt::Debug for Completions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Completions")
            .field("pending", &self.pending())
            .finish_non_exhaustive()
    }
}

/// Slots per chunk of the registration queue (rounded to a power of two by the queue).
const INCOMING_CHUNK: usize = 256;

impl Completions {
    /// Polls of `marker`s use `lanes`.
    ///
    /// The source holds the pool **weakly**. The owner's drop of the last strong reference destroys the lanes, on the
    /// thread that drops it, wherever the lattice has let go of the source, **provided no marker registration is pending
    /// and no poll is reading a marker at that moment**. A poll upgrades the pool once, at its first marker, and holds
    /// it until the scan ends: a drop by the owner in that short window is a residual race inherent to a weak
    /// reference, and the poll's worker then runs the teardown. So the order is required, not advisory: let the
    /// marker registrations be emitted (`pending() == 0`) and only then complete the source (a completed source gets no poll
    /// frame, so what is pending after `complete` is polled only by a `reap` and `pull` by hand), then drop the pool, then
    /// release the device. Frames a
    /// source holds may own the pool strongly themselves (a stage graph's continuation does): while such a frame
    /// is registered the source keeps the pool alive through it, and the last drop happens where the frame ends.
    ///
    /// The pool handed in must live as long as the lanes it views: a pool that is a view of another (a typed pool's
    /// query side, [`as_queues`](LanePool::as_queues)) must be held for as long as that other pool, or markers are
    /// leaked while the lanes still live.
    ///
    /// A marker registration still pending when the pool is gone can no longer be observed, so it is not finished as
    /// reached: the next poll (or the source's drop) leaks its frame and counts it in
    /// [`leaked_unreached`](Self::leaked_unreached), as for a marker refused unreached. A marker registered after
    /// that is leaked and counted the same way, at the next poll. A completed source is pushed no poll frame by the
    /// lattice, so after the pool is gone [`pending`](Self::pending) can stay above zero until the source drops (which
    /// leaks and counts what is left): assert `pending() == 0` before dropping the pool. Registrations that do not name a lane ([`at`](Self::at),
    /// [`register`](Self::register), [`after`](Self::after), [`after_retired`](Self::after_retired)) are unaffected.
    pub fn new(lanes: &Arc<LanePool>) -> Arc<Self> {
        Self::build(Some(Arc::downgrade(lanes)), Clock::wall(), None)
    }

    /// A source with no device lanes: for a program with no device open (or between closing one and opening the
    /// next) that still runs frames at deadlines ([`at`](Self::at)), polls its own pending work
    /// ([`register`](Self::register), [`after`](Self::after)) and waits on retirement cells
    /// ([`after_retired`](Self::after_retired), whose cell is filled by whoever armed it). It has no marker to poll, so
    /// [`after_marker`](Self::after_marker) refuses its frame (see there). Everything else, the poll frame, the bell
    /// and the reap, is as on a source built by [`new`](Self::new).
    pub fn without_lanes() -> Arc<Self> {
        Self::build(None, Clock::wall(), None)
    }

    /// A source like [`new`](Self::new) (or like [`without_lanes`](Self::without_lanes) for `None`) that sends the alive
    /// frames it gives up to `dead_letters` (see [`give_up`](Self::give_up)) instead of dropping them.
    pub fn with_dead_letters(
        lanes: Option<&Arc<LanePool>>,
        dead_letters: DeadLetterHandle,
    ) -> Arc<Self> {
        Self::build(lanes.map(Arc::downgrade), Clock::wall(), Some(dead_letters))
    }

    /// A source whose clock is driven by `clock` instead of the wall clock (feature `testing`).
    ///
    /// Pass `Some(&lanes)` to poll device markers against `lanes` (held weakly, as in
    /// [`new`](Self::new)), or `None` for a source with no device lanes (as in
    /// [`without_lanes`](Self::without_lanes)). Use [`now`](Self::now) to compute deadlines on the
    /// stepped timeline.
    #[cfg(feature = "testing")]
    pub fn with_step_clock(lanes: Option<&Arc<LanePool>>, clock: Arc<StepClock>) -> Arc<Self> {
        Self::build(lanes.map(Arc::downgrade), Clock::stepped(clock), None)
    }

    /// The current instant according to this source's clock (the wall clock by default, or the
    /// `StepClock` passed to `with_step_clock` under feature `testing`).
    pub fn now(&self) -> Instant {
        self.clock.now()
    }

    fn build(
        lanes: Option<Weak<LanePool>>,
        clock: Clock,
        dead_letters: Option<DeadLetterHandle>,
    ) -> Arc<Self> {
        let queue: MpscQueue<Slot> = MpscQueue::with_pool(INCOMING_CHUNK, 2);
        let arrived: MpscQueue<usize> = MpscQueue::with_pool(INCOMING_CHUNK, 2);
        let ready: SpscQueue<FrameBox> = SpscQueue::with_pool(INCOMING_CHUNK, 2);
        Arc::new_cyclic(|me| Self {
            lanes,
            incoming: queue.producer(),
            poll: SourceCell::new(Poll {
                consumer: queue.consumer(),
                arrived_retirements: arrived.consumer(),
                lists: Lists::new(),
                closed: false,
                ready: ready.producer(),
            }),
            out: SourceCell::new(Out {
                ready: ready.consumer(),
                held: VecDeque::new(),
            }),
            sweep_pending: AtomicBool::new(false),
            request_pending: AtomicBool::new(false),
            pending: AtomicUsize::new(0),
            waiting: AtomicUsize::new(0),
            demand: AtomicU64::new(0),
            downstream: DownstreamSlot::new(),
            complete: AtomicBool::new(false),
            leaked: Arc::new(AtomicUsize::new(0)),
            lateness: Histogram::new(),
            key: KeySlot::with_key(PollFrame::new(me.clone())),
            pacing: KeyPacing::new(),
            events: Arc::new(RetireNotify::new(arrived.producer())),
            self_weak: me.clone(),
            next_timer_id: AtomicU64::new(0),
            clock,
            next_at: AtomicU64::new(u64::MAX),
            blind: AtomicBool::new(false),
            panicked: AtomicUsize::new(0),
            dead_letters,
            #[cfg(test)]
            reap_polled_visits: AtomicUsize::new(0),
            #[cfg(test)]
            reap_timer_peeks: AtomicUsize::new(0),
            #[cfg(test)]
            reap_timer_pops: AtomicUsize::new(0),
            #[cfg(test)]
            reap_retired_checks: AtomicUsize::new(0),
            #[cfg(test)]
            reap_killable_visits: AtomicUsize::new(0),
        })
    }

    /// The pool, if it is still alive: one upgrade, for a caller that looks at several markers.
    fn pool(&self) -> Option<Arc<LanePool>> {
        self.lanes.as_ref().and_then(Weak::upgrade)
    }

    /// Whether `marker` is reached: never, with no lanes or once the pool is gone.
    pub(crate) fn reached(&self, marker: Marker) -> bool {
        self.pool().is_some_and(|lanes| lanes.reached(marker))
    }

    /// Registers `what`. Exactly one end for its frame, whatever races `complete` (the argument is
    /// on [`LatticeSource::complete`]'s implementation below).
    fn add(&self, what: Waits) {
        let _hot = HotScope::enter();
        // A registration that raced `complete` (the public methods refuse one that sees the flag first): the flag
        // is set and visible, so nothing is queued and the frame ends here. One that misses the flag takes the
        // queue and is told apart by its position behind `Slot::Closed`.
        if self.complete.load(Ordering::SeqCst) {
            self.cancel(what, Some(DeadLetterReason::SourceCompleted));
            return;
        }
        // Counted before it can be seen, so `pending` never reads zero while a registration is
        // between here and the queue.
        self.pending.fetch_add(1, Ordering::AcqRel);
        self.waiting.fetch_add(1, Ordering::AcqRel);
        let deadline = match &what {
            Waits::At { deadline, .. } => Some(self.nanos(*deadline)),
            _ => None,
        };
        let slot = Slot::Waiting(Waiting {
            what,
            last_seen: self.now(),
        });
        if let Err(Slot::Waiting(Waiting { what, .. })) = self.incoming.offer(slot) {
            // Unreachable for the unbounded queue; ends the frame rather than losing it.
            self.pending.fetch_sub(1, Ordering::AcqRel);
            self.waiting.fetch_sub(1, Ordering::AcqRel);
            self.cancel(what, Some(DeadLetterReason::SourceCompleted));
            return;
        }
        // Published: tell the poll frame. The deadline first, the count last: a visit that sees the count move sees
        // the deadline.
        if let Some(deadline) = deadline {
            self.next_at.fetch_min(deadline, Ordering::Release);
        }
        self.events.fetch_add(1, Ordering::Release);
        // Racing `complete`: the flag may be set by now, and this one may be behind the marker.
        // Do not wait for the next poll to find it (best effort; the poll, or the last drop, is
        // what guarantees it).
        if self.complete.load(Ordering::SeqCst) {
            self.sweep();
        }
    }

    /// Ends what a refused, late or abandoned registration holds: its frame is given up (see [`give_up`]: sent to the
    /// source's dead-letter queue with `reason` while it is alive, else dropped plainly, with no lifecycle method
    /// run); a [`Pending`] has no frame, so it is dropped. `None` says the frame's owner asked for the end.
    ///
    /// A registration that waits for a lane's marker the lane has still not reached is **leaked**
    /// instead (`mem::forget`) and counted in [`leaked_unreached`](Completions::leaked_unreached):
    /// the device may still use what its frame holds, and finishing the frame would release it. It
    /// is the choice an I/O ring makes for its in-flight buffers. Wherever a frame's resources
    /// could be released while the device may still use them, they are not.
    ///
    /// A frame whose kill switch is set is ended by the reap before its marker is reached (see
    /// [`after_marker`](Self::after_marker)). A consumer whose frame stands for work that may still use what it holds
    /// registers a frame with no kill switch, or keeps the hold itself.
    fn cancel(&self, what: Waits, reason: Option<DeadLetterReason>) {
        let unreached = match &what {
            Waits::Marker(marker, _) => {
                !panic::catch_unwind(AssertUnwindSafe(|| self.reached(*marker))).unwrap_or_else(
                    |panic| {
                        log_and_drop_panic("Completions marker check", panic);
                        false
                    },
                )
            }
            Waits::Retired(cell, _) => !cell.arrived(),
            _ => false,
        };
        if unreached {
            self.leaked.fetch_add(1, Ordering::Release);
            std::mem::forget(what);
            return;
        }
        match what {
            Waits::Ready(ready, frame) => {
                // Dropped first: a `Ready` that hands its work on to its frame has done so by then.
                run_guarded(|| drop(ready), "Completions Ready drop");
                give_up(frame, self.dead_letters.as_ref(), reason);
            }
            Waits::Wake(wake, frame) => {
                run_guarded(|| drop(wake), "Completions Wake drop");
                give_up(frame, self.dead_letters.as_ref(), reason);
            }
            Waits::Marker(_, frame) | Waits::Retired(_, frame) => {
                give_up(frame, self.dead_letters.as_ref(), reason);
            }
            Waits::At { frame, state, .. } => {
                // A timer its owner already cancelled is dropped plainly: the owner asked for its end.
                let armed = state
                    .compare_exchange(
                        TIMER_ARMED,
                        TIMER_CANCELED,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    )
                    .is_ok();
                give_up(frame, self.dead_letters.as_ref(), reason.filter(|_| armed));
            }
            Waits::Pending(pending) => {
                run_guarded(|| drop(pending), "Completions Pending drop");
            }
        }
    }

    /// Moves what landed in the queue into `poll.lists`, processes `CancelTimer` slots, and takes
    /// out what landed behind the `Closed` marker or was canceled before entering `poll.lists`.
    /// Returns the entries to cancel.
    fn absorb(poll: &mut Poll, notify: &Arc<RetireNotify>) -> Vec<Waits> {
        let Poll {
            consumer,
            lists,
            closed,
            ..
        } = poll;
        let mut canceled = Vec::new();
        consumer.drain_all(|slot| match slot {
            Slot::Closed => *closed = true,
            Slot::CancelTimer(timer_id) => {
                if let Some(what) = lists.cancel_timer(timer_id) {
                    canceled.push(what);
                }
            }
            Slot::Waiting(entry) if *closed => canceled.push(entry.what),
            Slot::Waiting(entry) => {
                if let Waits::At { state, .. } = &entry.what
                    && state.load(Ordering::Acquire) == TIMER_CANCELED
                {
                    canceled.push(entry.what);
                    return;
                }
                lists.enqueue(entry, notify);
            }
        });
        canceled
    }

    /// Cancels the late ones `absorb` found.
    fn cancel_late(&self, late: Vec<Waits>) {
        if late.is_empty() {
            return;
        }
        let count = late.len();
        for what in late {
            self.cancel(what, Some(DeadLetterReason::SourceCompleted));
        }
        self.pending.fetch_sub(count, Ordering::AcqRel);
        self.waiting.fetch_sub(count, Ordering::AcqRel);
    }

    /// Cancels what landed too late now, unless a poll holds the claim: that holder absorbs the
    /// queue itself, and looks for this sweep after it lets go. For a late registration (which is the
    /// registering thread's own work; `request` and `pull` cancel nothing).
    fn sweep(&self) {
        // The wakeup is published before the claim is tried: the releasing holder either sees it,
        // or this call takes the claim itself.
        self.sweep_pending.store(true, Ordering::SeqCst);
        self.run_sweeps();
    }

    /// Absorbs the queue and cancels the late ones while a sweep is waiting and the claim is free.
    fn run_sweeps(&self) {
        while self.sweep_pending.load(Ordering::SeqCst) {
            let Some(mut poll) = self.poll.try_enter() else {
                return;
            };
            // One read-modify-write takes the wakeup and synchronizes with the store that set it, so
            // the registration made before that store is seen by the absorb below.
            if !self.sweep_pending.swap(false, Ordering::SeqCst) {
                poll.release_seq_cst();
                continue;
            }
            let late = Self::absorb(&mut poll, &self.events);
            self.cancel_late(late);
            poll.release_seq_cst();
        }
    }

    /// What a holder of a claim does after it lets go: the sweeps and requests that arrived while
    /// it held the claim (and so were refused it), as a queue sink's holder serves its requests. A pull's `serves` is
    /// false: the requests refused meanwhile stay banked, since a pull must not push.
    fn after_release(&self, serves: bool) {
        self.run_sweeps();
        if serves {
            self.serve_requests();
        }
    }

    /// Pushes the ready continuations to the downstream, up to the banked demand, while requests are
    /// waiting and the hand-out side is free.
    fn serve_requests(&self) {
        while self.request_pending.load(Ordering::SeqCst) {
            let Some(mut out) = self.out.try_enter() else {
                return;
            };
            // As in `run_sweeps`: the read-modify-write sees the demand banked before the request's
            // store, which a plain store of `false` over a racing request's would not guarantee.
            if !self.request_pending.swap(false, Ordering::SeqCst) {
                out.release_seq_cst();
                continue;
            }
            if let Some(downstream) = self.downstream.receiver()
                && !self.complete.load(Ordering::SeqCst)
            {
                // Counted before each push, so a push that panics still counts: the frame left
                // the source.
                let pushed = Cell::new(0_u64);
                let handed = panic::catch_unwind(AssertUnwindSafe(|| {
                    self.hand_out(
                        &mut out,
                        &mut |frame| {
                            pushed.set(pushed.get() + 1);
                            downstream.push(frame);
                        },
                        &mut |_| false,
                        self.demand.load(Ordering::SeqCst),
                    )
                }));
                if pushed.get() > 0 {
                    // Accounted before the side is released, so the next holder cannot
                    // over-deliver.
                    let _ = self
                        .demand
                        .try_update(Ordering::SeqCst, Ordering::SeqCst, |d| {
                            Some(d.saturating_sub(pushed.get()))
                        });
                }
                if let Err(panic) = handed {
                    // The wakeups refused meanwhile are still served.
                    out.release_seq_cst();
                    run_guarded(|| self.after_release(true), "Completions post-release work");
                    panic::resume_unwind(panic);
                }
            }
            out.release_seq_cst();
        }
    }

    /// Nanoseconds from the epoch to `at` (0 for an instant before it).
    fn nanos(&self, at: Instant) -> u64 {
        u64::try_from(at.saturating_duration_since(self.clock.epoch()).as_nanos())
            .unwrap_or(u64::MAX - 1)
    }

    /// Whether there is something to look at now: an event since the last poll started (a registration, a bell), a
    /// timer's deadline, or, for entries that can only be polled blind, the end of the back-off window. Nothing else
    /// is: an entry that waits for a bell, or for a deadline not yet reached, is not polled. One clock read, and only
    /// while a timer or a blind entry waits.
    fn poll_due(&self) -> bool {
        if self.pacing.fresh(self.events.load(Ordering::Acquire)) {
            return true;
        }
        let blind = self.blind.load(Ordering::Relaxed);
        let next_at = self.next_at.load(Ordering::Relaxed);
        if !blind && next_at == u64::MAX {
            return false;
        }
        let now = self.now();
        (blind && self.pacing.ready_at(now)) || (next_at != u64::MAX && self.nanos(now) >= next_at)
    }

    /// Pushes the poll frame to the downstream: operations wait, there is something to look at, the source is not
    /// complete and the poll frame is home. The key is a control frame, not part of the demand (like a hot source's
    /// pushes), and there is at most one. Does nothing without a downstream (a caller driving by hand has none). Only
    /// `request` calls it: the key is long, so no `pull` hands it out or pushes it.
    fn push_poll(&self) {
        if self.waiting.load(Ordering::Acquire) == 0 || self.complete.load(Ordering::Acquire) {
            return;
        }
        let Some(downstream) = self.downstream.receiver() else {
            return;
        };
        if !self.poll_due() {
            return;
        }
        KeyFrame::push(self, downstream);
    }

    /// Why a registration is refused now: the source is complete.
    fn refusal(&self) -> Option<CompletionRefusal> {
        self.complete
            .load(Ordering::SeqCst)
            .then_some(CompletionRefusal::Complete)
    }

    /// Emits `frame` once `ready` reports completion.
    ///
    /// # Errors
    ///
    /// Refused once the source is complete: `ready` and `frame` come back untouched.
    pub fn after(
        &self,
        ready: Box<dyn Ready>,
        frame: FrameBox,
    ) -> Result<(), CompletionRefused<ReadyAndFrame>> {
        if let Some(reason) = self.refusal() {
            return Err(CompletionRefused {
                reason,
                refused: (ready, frame),
            });
        }
        self.add(Waits::Ready(ready, frame));
        Ok(())
    }

    /// Emits `frame` once `wake` holds. Nothing is allocated: the registration holds a clone of the `Arc`.
    pub(crate) fn after_wake(
        &self,
        wake: Arc<dyn Wake>,
        frame: FrameBox,
    ) -> Result<(), CompletionRefused<WakeAndFrame>> {
        if let Some(reason) = self.refusal() {
            return Err(CompletionRefused {
                reason,
                refused: (wake, frame),
            });
        }
        self.add(Waits::Wake(wake, frame));
        Ok(())
    }

    /// Emits `frame` once `marker`'s work completed (a completion edge on a device lane). A marker of a queue that
    /// is not in this source's pool is never reached, so its frame is never emitted.
    ///
    /// A frame whose kill switch is set is emitted (dead) at the next visit, before the marker is reached, as any
    /// cancelled entry: a consumer that needs the marker reached before the frame ends registers a frame with no kill
    /// switch, or keeps the hold itself.
    ///
    /// # Errors
    ///
    /// Refused once the source is complete, and always for a source built [`without_lanes`](Self::without_lanes)
    /// (it has no lane for any marker): `marker` and `frame` come back untouched, and nothing is counted in
    /// [`leaked_unreached`](Self::leaked_unreached) or [`pending`](Self::pending).
    pub fn after_marker(
        &self,
        marker: Marker,
        frame: FrameBox,
    ) -> Result<(), CompletionRefused<(Marker, FrameBox)>> {
        let reason = if self.lanes.is_none() {
            Some(CompletionRefusal::NoLanes)
        } else {
            self.refusal()
        };
        if let Some(reason) = reason {
            return Err(CompletionRefused {
                reason,
                refused: (marker, frame),
            });
        }
        self.add(Waits::Marker(marker, frame));
        Ok(())
    }

    /// Emits `frame` once a lane's retirement callback filled `cell` (see
    /// [`LaneControl::notify_retired`](crate::LaneControl::notify_retired)): the work submitted before the retirement was
    /// armed has ended, and `cell` holds its status. Nothing is allocated: the registration holds a clone of the `Arc`.
    /// A source dropped before the callback arrived leaks the registration, as it does for a marker not reached.
    ///
    /// # Errors
    ///
    /// Refused once the source is complete: `cell` and `frame` come back untouched, and the cell is not rung.
    pub fn after_retired(
        &self,
        cell: Arc<RetireCell>,
        frame: FrameBox,
    ) -> Result<(), CompletionRefused<(Arc<RetireCell>, FrameBox)>> {
        if let Some(reason) = self.refusal() {
            return Err(CompletionRefused {
                reason,
                refused: (cell, frame),
            });
        }
        // The callback rings this source's bell when it fills the cell: the wait costs nothing until then. (A cell
        // another source claimed is polled blind.) One look follows from the registration itself.
        cell.ring(&self.events);
        self.add(Waits::Retired(cell, frame));
        Ok(())
    }

    /// Emits `frame` at or after `deadline` (timers: a periodic tick, a watchdog, a backoff).
    ///
    /// Returns a [`TimerHandle`] that cancels the timer before it fires. Dropping the handle
    /// without calling [`TimerHandle::cancel`] leaves the timer armed.
    ///
    /// # Errors
    ///
    /// Refused once the source is complete: `frame` comes back untouched.
    pub fn at(
        &self,
        deadline: Instant,
        frame: FrameBox,
    ) -> Result<TimerHandle, CompletionRefused<FrameBox>> {
        if let Some(reason) = self.refusal() {
            return Err(CompletionRefused {
                reason,
                refused: frame,
            });
        }
        let timer_id = self.next_timer_id.fetch_add(1, Ordering::Relaxed);
        let state = Arc::new(AtomicU8::new(TIMER_ARMED));
        self.add(Waits::At {
            deadline,
            frame,
            timer_id,
            state: state.clone(),
        });
        Ok(TimerHandle {
            state,
            timer_id,
            source: self.self_weak.clone(),
        })
    }

    /// Polls `pending` until it yields its continuation.
    ///
    /// # Errors
    ///
    /// Refused once the source is complete: `pending` comes back untouched.
    pub fn register(
        &self,
        pending: Box<dyn Pending>,
    ) -> Result<(), CompletionRefused<Box<dyn Pending>>> {
        if let Some(reason) = self.refusal() {
            return Err(CompletionRefused {
                reason,
                refused: pending,
            });
        }
        self.add(Waits::Pending(pending));
        Ok(())
    }

    /// How many registrations the source leaked, instead of finishing them, because they were
    /// late or abandoned while their marker was still unreached (see `cancel`), plus the refused ones a caller
    /// leaks and adds here itself, and, once the lane pool is
    /// gone, every marker registration it ended for that reason, reached or not (a marker of a gone pool cannot be
    /// observed). The counter outlives the source.
    pub fn leaked_unreached(&self) -> Arc<AtomicUsize> {
        self.leaked.clone()
    }

    /// Entries lost because their query panicked (see [`reap`](Self::reap)).
    pub fn panicked(&self) -> usize {
        self.panicked.load(Ordering::Relaxed)
    }

    /// Operations still in flight.
    pub fn pending(&self) -> usize {
        self.pending.load(Ordering::Acquire)
    }

    /// The per-source id hash assigned to this source's poll frame.
    #[cfg(test)]
    fn key_id(&self) -> u64 {
        mix_with_zero_check(std::ptr::from_ref(self).cast::<()>().addr() as u64)
    }

    /// How late emissions were after completion, in µs (p50, p99, max since the start, each rounded
    /// up): the cost of finding completions by polls. The maximum is exact; the percentiles are
    /// interpolated within a bucket of [`Histogram`], so they are within one bucket's width (a
    /// quarter of the value) of the exact ones.
    ///
    /// Each sample is the time from the earliest instant the source could have seen the wait done to
    /// the poll that found it done (its emission is queued then):
    /// - a timer ([`at`](Self::at)): from its deadline. Exact.
    /// - a lane's retirement ([`after_retired`](Self::after_retired)): from the callback's arrival
    ///   (the instant [`RetireCell::arrive`] began). Exact, whether the cell rings this source's bell or
    ///   is polled blind. The wait itself is not counted.
    /// - a marker, a [`Ready`], a `Wake`, a [`Pending`]: from the last look that found it in flight
    ///   (its registration if there was none). An upper bound: the completion happened somewhere
    ///   after that look, and these are polled blind, so while a worker visits the source it is at most the blind-poll window
    ///   (16 to 100 us); with no visit it is the time since the last one.
    pub fn lateness_us(&self) -> (u64, u64, u64) {
        let h = self.lateness.snapshot();
        let up = |us: f64| us.ceil() as u64;
        (
            up(h.percentile(0.5).unwrap_or(0.0)),
            up(h.percentile(0.99).unwrap_or(0.0)),
            up(h.max),
        )
    }

    /// Polls once: each operation that can be found done is queried once (the entries of one chain, ordered frames
    /// with one routing hash, are queried in registration order up to the first not done; the ones behind it wait
    /// unqueried), and the continuations of those that completed are
    /// queued, in the order they were registered, for the hand-out ([`pull`](LatticeSource::pull) and
    /// `request`). Returns how many it queued. Returns 0 at once if another poll is inside.
    ///
    /// This is the work of the poll frame that `request` pushes into a lattice, which runs on a worker like
    /// any other frame; `request` and `pull` never do it. A caller that drives a `Completions` by hand calls
    /// it before it pulls. A completed source is polled too (it cancels what landed behind its marker).
    pub fn reap(&self) -> usize {
        // Declared before the claim, so it runs after the claim is let go, also when a query unwinds: the
        // requests and sweeps refused meanwhile are still served.
        let mut after = AfterRelease {
            source: self,
            armed: false,
            serves: true,
        };
        let Some(mut poll) = self.poll.try_enter() else {
            return 0;
        };
        after.armed = true;
        let queued = self.reap_entered(&mut poll);
        poll.release_seq_cst();
        if queued > 0 && self.demand.load(Ordering::SeqCst) > 0 {
            // What was found goes out within the demand already banked, without waiting for the next
            // request: `after` serves it as it drops.
            self.request_pending.store(true, Ordering::SeqCst);
        }
        queued
    }

    /// [`reap`](Self::reap) by the holder of the claim.
    fn reap_entered(&self, poll: &mut SourceGuard<'_, Poll>) -> usize {
        let late = Self::absorb(poll, &self.events);
        self.cancel_late(late);
        let Poll {
            lists,
            ready,
            arrived_retirements,
            ..
        } = &mut **poll;
        if lists.slab.is_empty() {
            arrived_retirements.drain_all(|_| {});
            lists.ready_retired.clear();
            self.next_at.store(u64::MAX, Ordering::Relaxed);
            self.blind.store(false, Ordering::Relaxed);
            return 0;
        }
        let now = self.now();
        let mut queued = 0;

        // 1. Collect due non-polled active entries into `lists.due_scratch` without scanning
        //    future plain timers or unarrived plain retirements.
        lists.due_scratch.clear();

        // (a) Pop only due timers (`deadline <= now`) from `timer_heap`: O(k log T).
        while let Some((slot, &deadline)) = lists.timer_heap.peek() {
            #[cfg(test)]
            self.reap_timer_peeks.fetch_add(1, Ordering::Relaxed);
            if deadline > now {
                break;
            }
            let popped = lists.timer_heap.pop();
            debug_assert_eq!(popped.map(|(s, _)| s), Some(slot));
            #[cfg(test)]
            self.reap_timer_pops.fetch_add(1, Ordering::Relaxed);
            if lists.slab[slot].killable.is_linked() {
                let ok = lists
                    .killable
                    .unlink(&mut lists.slab, slot, |node| &mut node.killable);
                debug_assert!(ok, "linked killable timer must unlink cleanly");
            }
            let fired = match &lists.slab[slot].waiting.what {
                Waits::At {
                    timer_id, state, ..
                } => {
                    lists.timers_by_id.remove(timer_id);
                    state
                        .compare_exchange(
                            TIMER_ARMED,
                            TIMER_FIRED,
                            Ordering::AcqRel,
                            Ordering::Acquire,
                        )
                        .is_ok()
                }
                _ => unreachable!("timer_heap slot must hold Waits::At"),
            };
            if !fired {
                let node = lists
                    .slab
                    .remove(slot)
                    .expect("canceled due timer slot must exist in slab");
                self.cancel(node.waiting.what, None);
                self.pending.fetch_sub(1, Ordering::AcqRel);
                self.waiting.fetch_sub(1, Ordering::AcqRel);
                continue;
            }
            lists.slab[slot].kind = ActiveKind::Settling;
            lists.due_scratch.push((lists.slab[slot].seq, slot));
        }

        // (b) Drain arrived watched retirements in O(1) per arrival without scanning unarrived
        //     `Waits::Retired` entries.
        let mut collect_arrived_retired = |slot: usize| {
            let Some(node) = lists.slab.get(slot) else {
                return;
            };
            if node.kind != ActiveKind::RetiredWatched {
                return;
            }
            let Waits::Retired(cell, _) = &node.waiting.what else {
                unreachable!("RetiredWatched slot must hold Waits::Retired");
            };
            #[cfg(test)]
            self.reap_retired_checks.fetch_add(1, Ordering::Relaxed);
            if !cell.arrived() {
                return;
            }
            cell.unwatch(slot);
            if lists.slab[slot].killable.is_linked() {
                let ok = lists
                    .killable
                    .unlink(&mut lists.slab, slot, |node| &mut node.killable);
                debug_assert!(ok, "linked killable retirement must unlink cleanly");
            }
            lists.slab[slot].kind = ActiveKind::Settling;
            lists.due_scratch.push((lists.slab[slot].seq, slot));
        };
        for idx in 0..lists.ready_retired.len() {
            let slot = lists.ready_retired[idx];
            collect_arrived_retired(slot);
        }
        lists.ready_retired.clear();
        arrived_retirements.drain_all(collect_arrived_retired);

        // (c) Check kill-switch-bearing timers and watched retirements only (plain entries are
        //     never linked here).
        let mut kill_cursor = lists.killable.front();
        while let Some(slot) = kill_cursor {
            let next = lists.slab[slot].killable.next();
            #[cfg(test)]
            self.reap_killable_visits.fetch_add(1, Ordering::Relaxed);
            if lists.slab[slot].waiting.what.cancelled() {
                let ok = lists
                    .killable
                    .unlink(&mut lists.slab, slot, |node| &mut node.killable);
                debug_assert!(ok, "killable entry must unlink cleanly");
                match lists.slab[slot].kind {
                    ActiveKind::Timer => {
                        let removed = lists.timer_heap.remove(slot);
                        debug_assert!(removed.is_some(), "killed timer must exist in timer_heap");
                        let claimed = match &lists.slab[slot].waiting.what {
                            Waits::At {
                                timer_id, state, ..
                            } => {
                                lists.timers_by_id.remove(timer_id);
                                state
                                    .compare_exchange(
                                        TIMER_ARMED,
                                        TIMER_FIRED,
                                        Ordering::AcqRel,
                                        Ordering::Acquire,
                                    )
                                    .is_ok()
                            }
                            _ => unreachable!("ActiveKind::Timer slot must hold Waits::At"),
                        };
                        if !claimed {
                            let node = lists
                                .slab
                                .remove(slot)
                                .expect("canceled killable timer slot must exist in slab");
                            self.cancel(node.waiting.what, None);
                            self.pending.fetch_sub(1, Ordering::AcqRel);
                            self.waiting.fetch_sub(1, Ordering::AcqRel);
                            kill_cursor = next;
                            continue;
                        }
                    }
                    ActiveKind::RetiredWatched => {
                        if let Waits::Retired(cell, _) = &lists.slab[slot].waiting.what {
                            cell.unwatch(slot);
                        }
                    }
                    _ => unreachable!("only Timer and RetiredWatched entries live in killable"),
                }
                lists.slab[slot].kind = ActiveKind::Settling;
                lists.due_scratch.push((lists.slab[slot].seq, slot));
            }
            kill_cursor = next;
        }

        // Restore registration order among the `k` ready non-polled entries (`O(k log k)`, skipped
        // for `k <= 1`).
        if lists.due_scratch.len() > 1 {
            lists.due_scratch.sort_unstable_by_key(|&(seq, _)| seq);
        }

        // 2. Merge-walk `lists.polled` and `lists.due_scratch` in registration order so
        //    cross-kind registration order and immediate pool-release before subsequent queries
        //    hold.
        let mut due_idx = 0;
        let mut cursor = lists.polled.front();
        while let Some(slot) = cursor {
            let next = lists.slab[slot].primary.next();
            let polled_seq = lists.slab[slot].seq;

            while due_idx < lists.due_scratch.len() && lists.due_scratch[due_idx].0 < polled_seq {
                let due_slot = lists.due_scratch[due_idx].1;
                due_idx += 1;
                queued += self.settle_ready_slot(lists, ready, due_slot, now);
            }

            queued += self.eval_polled_slot(lists, ready, slot, now);
            cursor = next;
        }

        while due_idx < lists.due_scratch.len() {
            let due_slot = lists.due_scratch[due_idx].1;
            due_idx += 1;
            queued += self.settle_ready_slot(lists, ready, due_slot, now);
        }
        lists.due_scratch.clear();

        // Splice newly promoted non-done `Polled` entries onto `polled` for the next reap so none
        // is queried twice in this scan.
        lists
            .polled
            .append(&mut lists.deferred_polled, &mut lists.slab, |node| {
                &mut node.primary
            });

        // 3. Update `next_at` and `blind` in O(1). A registration that raced this scan moved
        //    the event count, which the key's `execute` sees: the values overwritten here are
        //    looked at again at the next visit.
        let earliest = lists
            .timer_heap
            .peek()
            .map_or(u64::MAX, |(_, &deadline)| self.nanos(deadline));
        let blind = !lists.polled.is_empty();
        self.next_at.store(earliest, Ordering::Relaxed);
        self.blind.store(blind, Ordering::Relaxed);
        queued
    }

    /// Emits a `Settling` slot (due timer, arrived watched retirement, or killed timer/retirement)
    /// and evaluates any promoted chain successors in the same scan.
    fn settle_ready_slot(
        &self,
        lists: &mut Lists,
        ready: &mut Producer<FrameBox, Single>,
        slot: usize,
        now: Instant,
    ) -> usize {
        let node = lists
            .slab
            .remove(slot)
            .expect("settling slot must exist in slab");
        let chain = node.waiting.what.chain();
        self.emit_waiting(ready, node.waiting, None, now);
        let mut queued = 1;
        if let Some(chain) = chain {
            queued += self.promote_and_eval_chain(lists, ready, chain, now);
        }
        queued
    }

    /// Evaluates one active entry currently linked in `lists.polled`, unlinking it in O(1) if it
    /// finishes (completed, canceled, pool gone, or panicked) and promoting its chain in the same
    /// scan.
    fn eval_polled_slot(
        &self,
        lists: &mut Lists,
        ready: &mut Producer<FrameBox, Single>,
        slot: usize,
        now: Instant,
    ) -> usize {
        #[cfg(test)]
        self.reap_polled_visits.fetch_add(1, Ordering::Relaxed);
        // Upgraded at a marker entry only and kept for that entry alone (never across entries), so
        // a scan with no marker never holds the pool, and none holds it while application code runs
        // for another entry or while a frame it emitted may run.
        let mut pool: Option<Option<Arc<LanePool>>> = None;
        let entry = &mut lists.slab[slot].waiting;
        let cancelled = entry.what.cancelled();
        let pool_gone = !cancelled
            && matches!(entry.what, Waits::Marker(..))
            && pool.get_or_insert_with(|| self.pool()).is_none();
        if pool_gone {
            let ok = lists
                .polled
                .unlink(&mut lists.slab, slot, |node| &mut node.primary);
            debug_assert!(ok, "polled slot must unlink cleanly");
            let node = lists.slab.remove(slot).expect("polled slot must exist");
            let chain = node.waiting.what.chain();
            drop(pool);
            self.cancel(node.waiting.what, Some(DeadLetterReason::SourceDropped));
            self.pending.fetch_sub(1, Ordering::AcqRel);
            self.waiting.fetch_sub(1, Ordering::AcqRel);
            return chain.map_or(0, |chain| {
                self.promote_and_eval_chain(lists, ready, chain, now)
            });
        }
        let queried = self.query_waiting(&mut lists.slab[slot].waiting, cancelled, now, &mut pool);
        let yielded = match queried {
            QueryOutcome::Pending => {
                lists.slab[slot].waiting.last_seen = now;
                return 0;
            }
            QueryOutcome::Done(yielded) => yielded,
            QueryOutcome::Panicked(panic) => {
                self.panicked.fetch_add(1, Ordering::Relaxed);
                log_and_drop_panic("Completions query", panic);
                // Ending the entry runs application code: no upgrade of the pool is held while it
                // does.
                drop(pool);
                let ok = lists
                    .polled
                    .unlink(&mut lists.slab, slot, |node| &mut node.primary);
                debug_assert!(ok, "polled slot must unlink cleanly");
                let node = lists.slab.remove(slot).expect("polled slot must exist");
                let chain = node.waiting.what.chain();
                self.cancel(node.waiting.what, Some(DeadLetterReason::QueryPanicked));
                self.pending.fetch_sub(1, Ordering::AcqRel);
                self.waiting.fetch_sub(1, Ordering::AcqRel);
                return chain.map_or(0, |chain| {
                    self.promote_and_eval_chain(lists, ready, chain, now)
                });
            }
        };
        let ok = lists
            .polled
            .unlink(&mut lists.slab, slot, |node| &mut node.primary);
        debug_assert!(ok, "done polled slot must unlink cleanly");
        let node = lists
            .slab
            .remove(slot)
            .expect("done polled slot must exist");
        let chain = node.waiting.what.chain();
        // Release any pool upgrade before dropping the operation and offering the frame.
        drop(pool);
        self.emit_waiting(ready, node.waiting, yielded, now);
        let mut queued = 1;
        if let Some(chain) = chain {
            queued += self.promote_and_eval_chain(lists, ready, chain, now);
        }
        queued
    }

    /// Promotes entries behind a finished head of `chain` and evaluates them immediately in the
    /// same scan up to the first entry that is not done.
    fn promote_and_eval_chain(
        &self,
        lists: &mut Lists,
        ready: &mut Producer<FrameBox, Single>,
        chain: u64,
        now: Instant,
    ) -> usize {
        let mut queued = 0;
        while let Some(slot) = lists.promote_chain(chain) {
            let cancelled = lists.slab[slot].waiting.what.cancelled();
            if cancelled {
                let node = lists.slab.remove(slot).expect("promoted slot must exist");
                self.emit_waiting(ready, node.waiting, None, now);
                queued += 1;
                continue;
            }
            // A promoted `Waits::Retired` claimed by this source installs its watch atomically so
            // it never enters `polled` (keeping `blind` false while waiting on a bell).
            if let Waits::Retired(cell, frame) = &lists.slab[slot].waiting.what
                && cell.rings(&self.events)
            {
                let killable = frame.header().kill_switch().is_some();
                match cell.watch(slot) {
                    Ok(true) => {
                        let node = lists.slab.remove(slot).expect("promoted slot must exist");
                        self.emit_waiting(ready, node.waiting, None, now);
                        queued += 1;
                        continue;
                    }
                    Ok(false) => {
                        lists.slab[slot].waiting.last_seen = now;
                        lists.slab[slot].kind = ActiveKind::RetiredWatched;
                        if killable {
                            let linked = lists
                                .killable
                                .push_back(&mut lists.slab, slot, |node| &mut node.killable);
                            debug_assert!(linked, "promoted killable retirement must link cleanly");
                        }
                        break;
                    }
                    Err(()) => {
                        // Duplicate cell already watched by another active entry: fall through to
                        // blind polling below.
                    }
                }
            }

            let mut pool: Option<Option<Arc<LanePool>>> = None;
            let pool_gone = matches!(lists.slab[slot].waiting.what, Waits::Marker(..))
                && pool.get_or_insert_with(|| self.pool()).is_none();
            if pool_gone {
                let node = lists.slab.remove(slot).expect("promoted slot must exist");
                drop(pool);
                self.cancel(node.waiting.what, Some(DeadLetterReason::SourceDropped));
                self.pending.fetch_sub(1, Ordering::AcqRel);
                self.waiting.fetch_sub(1, Ordering::AcqRel);
                continue;
            }

            let queried = self.query_waiting(&mut lists.slab[slot].waiting, false, now, &mut pool);
            let yielded = match queried {
                QueryOutcome::Pending => {
                    lists.slab[slot].waiting.last_seen = now;
                    lists.slab[slot].kind = ActiveKind::Polled;
                    let linked = lists
                        .deferred_polled
                        .push_back(&mut lists.slab, slot, |node| &mut node.primary);
                    debug_assert!(linked, "promoted polled entry must link cleanly");
                    break;
                }
                QueryOutcome::Done(yielded) => yielded,
                QueryOutcome::Panicked(panic) => {
                    self.panicked.fetch_add(1, Ordering::Relaxed);
                    log_and_drop_panic("Completions query", panic);
                    drop(pool);
                    let node = lists.slab.remove(slot).expect("promoted slot must exist");
                    self.cancel(node.waiting.what, Some(DeadLetterReason::QueryPanicked));
                    self.pending.fetch_sub(1, Ordering::AcqRel);
                    self.waiting.fetch_sub(1, Ordering::AcqRel);
                    continue;
                }
            };
            let node = lists.slab.remove(slot).expect("promoted slot must exist");
            drop(pool);
            self.emit_waiting(ready, node.waiting, yielded, now);
            queued += 1;
        }
        queued
    }

    /// Queries one waiting entry inside `catch_unwind`.
    fn query_waiting(
        &self,
        entry: &mut Waiting,
        cancelled: bool,
        now: Instant,
        pool: &mut Option<Option<Arc<LanePool>>>,
    ) -> QueryOutcome {
        let queried = panic::catch_unwind(AssertUnwindSafe(|| match &mut entry.what {
            _ if cancelled => (true, None),
            Waits::Ready(ready, _) => (ready.is_ready(), None),
            Waits::Wake(wake, _) => (wake.is_ready(), None),
            Waits::Marker(marker, _) => (
                pool.get_or_insert_with(|| self.pool())
                    .as_ref()
                    .is_some_and(|pool| pool.reached(*marker)),
                None,
            ),
            Waits::Retired(cell, _) => (cell.arrived(), None),
            Waits::At { deadline, .. } => (now >= *deadline, None),
            Waits::Pending(pending) => {
                let yielded = pending.poll();
                (yielded.is_some(), yielded)
            }
        }));
        match queried {
            Ok((true, yielded)) => QueryOutcome::Done(yielded),
            Ok((false, _)) => QueryOutcome::Pending,
            Err(panic) => QueryOutcome::Panicked(panic),
        }
    }

    /// Drops any associated user operation inside `run_guarded`, records emission lateness,
    /// decrements `waiting`, and queues the continuation frame.
    fn emit_waiting(
        &self,
        ready: &mut Producer<FrameBox, Single>,
        Waiting { what, last_seen }: Waiting,
        mut yielded: Option<FrameBox>,
        now: Instant,
    ) {
        // Nothing this scan holds may keep the lanes alive past the offer: once the frame is
        // offered another worker may take and run it, and the last quantum's end drops its stage
        // state, which an owner takes to mean that no lane is held. So the application's operation
        // (a `MarkerAndHost` or a `RetryWake` holds the pool) is dropped first.
        let (frame, since) = match what {
            Waits::Ready(op, frame) => {
                run_guarded(|| drop(op), "Completions Ready drop");
                (frame, last_seen)
            }
            Waits::Wake(op, frame) => {
                run_guarded(|| drop(op), "Completions Wake drop");
                (frame, last_seen)
            }
            Waits::Marker(_, frame) => (frame, last_seen),
            // The callback's arrival, not the last look: a cell that rings is not polled before it.
            Waits::Retired(cell, frame) => (frame, cell.arrived_at().unwrap_or(last_seen)),
            Waits::At {
                deadline, frame, ..
            } => (frame, deadline),
            Waits::Pending(op) => {
                run_guarded(|| drop(op), "Completions Pending drop");
                (
                    yielded.take().expect("a pending that is done yielded"),
                    last_seen,
                )
            }
        };
        self.waiting.fetch_sub(1, Ordering::AcqRel);
        // The poll claim is held, so one thread records at a time.
        self.lateness
            .record_owned(now.saturating_duration_since(since).as_micros() as f64);
        // The queue is unbounded: an offer is never refused.
        let _ = ready.offer(frame);
    }

    /// Hands up to `demand` ready continuations to `consumer`, in the order they were found, holding back
    /// the first one `stop` matches. Returns how many.
    fn hand_out(
        &self,
        out: &mut SourceGuard<'_, Out>,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        let mut handed = 0;
        while handed < demand {
            // What an earlier pull's `stop` held back goes first.
            let frame = match out.held.pop_front() {
                Some(frame) => frame,
                None => match out.ready.poll() {
                    Some(frame) => frame,
                    None => break,
                },
            };
            // The lattice's direct pulls stop before ordered frames (they go through its routing,
            // which keeps their order): leave it, and everything after it, for a later hand-out.
            if stop(&frame) {
                out.held.push_front(frame);
                break;
            }
            // The frame leaves the source here: it is off `pending` before the consumer sees it, so a
            // consumer that unwinds leaves it exact.
            self.pending.fetch_sub(1, Ordering::AcqRel);
            handed += 1;
            consumer(frame);
        }
        handed
    }
}

impl LatticeSource for Completions {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    /// Hands up to `demand` ready continuations to `consumer`, unless another thread holds the
    /// hand-out: then it returns 0 at once. It pushes nothing, not even as it lets go (a request that arrived meanwhile
    /// stays banked for the next `request`, or for the next `pull` to hand out what is ready), and it hands out no
    /// poll frame. It queries no operation: that is the poll frame's work (see [`reap`](Self::reap)), which a
    /// `request` pushes to the downstream, if there is one, while operations wait.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 {
            return 0;
        }
        // Declared before the entry, so it runs after the entry is let go, also when `consumer`
        // unwinds: the requests and sweeps refused meanwhile are still served.
        let mut after = AfterRelease {
            source: self,
            armed: false,
            serves: false,
        };
        let Some(mut out) = self.out.try_enter() else {
            return 0;
        };
        after.armed = true;
        let handed = self.hand_out(&mut out, consumer, stop, demand);
        out.release_seq_cst();
        handed
    }

    /// Banks `demand`, pushes the ready continuations to the downstream up to the total, and pushes the
    /// poll frame while operations wait (the frame is not part of the demand). If another thread holds the hand-out the request returns at
    /// once, and the holder pushes when it lets go if it is a `request` or a poll frame; a holder that is a `pull` pushes
    /// nothing, and the next `request` serves it.
    fn request(&self, demand: u64) {
        if demand == 0
            || self.complete.load(Ordering::SeqCst)
            || self.downstream.receiver().is_none()
        {
            return;
        }
        // Java's `accumulate`: saturating.
        let _ = self
            .demand
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |current| {
                Some(current.saturating_add(demand))
            });
        self.request_pending.store(true, Ordering::SeqCst);
        self.serve_requests();
        self.push_poll();
    }

    /// Marks the source complete, offers one `Closed` marker to the incoming queue, and notifies the
    /// downstream receiver once. Subsequent calls are no-ops.
    ///
    /// A completed source ignores `request` and pushes no poll frame. Entries already pending ahead of
    /// the `Closed` marker stay pending until polled by hand (`reap` and `pull`) or canceled when the
    /// last reference to the source drops (their frames are given up: sent to the source's dead-letter queue
    /// while alive, else dropped plainly, with no lifecycle method run; unreached markers and unarrived
    /// retirement cells are leaked, and a `Pending` is dropped). Entries behind the `Closed` marker
    /// (registrations that raced `complete`) end the same way by the next poll (`reap`), a sweep, or the
    /// last drop. Registering *after*
    /// `complete` is visible is refused: the registration method returns the frame and its inputs in a
    /// [`CompletionRefused`].
    ///
    /// # Why every registration ends exactly one way, whatever races this
    ///
    /// A registration is a frame (or a [`Pending`], which has none) and has three possible lives:
    /// refused on the spot (returned to the caller, or cancelled by `add` when `complete` won the race), emitted by a
    /// poll, or cancelled behind the marker.
    ///
    /// 1. A registration method reads the flag before it takes the registration: if it reads `true`, it returns the
    ///    registration to the caller. `add` reads the flag once more, before it queues anything. If it reads `true`,
    ///    the frame is cancelled there and never reaches the queue. If `false`, it is queued, exactly once
    ///    (`offer` on the unbounded queue cannot fail; if it did, the frame is cancelled there and
    ///    was not queued). So no frame is both refused and queued.
    /// 2. The first `complete` (the `swap` that reads `false`) sets the flag and *then* appends one
    ///    `Slot::Closed`. Registrations queued by threads that read `false` are ordered against that
    ///    marker by the queue itself: its multi-producer `offer` claims its slot with an `AcqRel`
    ///    compare-exchange on one tail counter, so slots have one total order, and the single consumer
    ///    drains in that order. No memory-ordering argument is needed for the split: a queued frame is
    ///    either ahead of the marker or behind it, by position.
    /// 3. The one consumer (holding the `poll` claim) takes each slot exactly once. A frame drained
    ///    ahead of the marker goes to `waiting` and leaves it only by emission, once. A frame drained
    ///    behind the marker (`closed` is set) goes to `late`, and its `cancel` runs once, outside
    ///    the lock. A frame is in exactly one of those lists, so it ends exactly once: emitted
    ///    (the executor then runs or skips it and calls its `do_finally`) or cancelled.
    ///
    /// The flag's orderings matter only for promptness. `Acquire` on the load and `AcqRel` on the swap
    /// make a `complete` that happened before an `add` (by any synchronisation) visible to it, so the
    /// sequential misuse is refused on the spot. A load that misses
    /// the flag costs nothing in correctness: the frame is queued and handled by position, never
    /// stranded in a state with no owner.
    ///
    /// What the queue cannot give is a poll. A frame behind the marker is cancelled by the next poll
    /// ([`reap`](Completions::reap): the poll frame's work; `request` and `pull` cancel nothing), by a late `add`'s own
    /// `sweep`, and if no poll ever comes, when the last `Arc` drops (`Drop`): no frame is left without an end. Slots a producer has
    /// claimed but not yet published are invisible to a drain; they are drained by a later poll,
    /// and (`Drop` has `&mut self`) a producer cannot still be inside `offer` then.
    fn complete(&self) {
        if !self.complete.swap(true, Ordering::SeqCst) {
            // Exactly one marker. A registration that did not see the flag is queued behind it
            // or ahead of it, and the queue's order says which (see `add`). No poll state is
            // touched: the next poll, a sweep or the last drop cancels what is behind the marker.
            let _ = self.incoming.offer(Slot::Closed);
            self.downstream.complete();
        }
    }

    fn is_complete(&self) -> bool {
        self.complete.load(Ordering::Acquire)
    }
}

#[cfg(test)]
// The tests' own threads register, complete and poll, as lattice workers would.
#[allow(clippy::disallowed_methods, clippy::disallowed_types)]
mod tests {
    use std::cell::RefCell;
    use std::sync::atomic::AtomicU64;
    use std::sync::{Mutex, OnceLock, PoisonError};
    use std::thread::{self, ThreadId};
    use std::time::Duration;

    use euhedral_core::frames::FrameHeader;
    use euhedral_core::generics::AbstractExecutor;
    use euhedral_core::impls::DefaultExecutor;
    use euhedral_core::ingest::{IngestSink, QueueIngestSink};

    use super::*;
    use crate::{DeviceQueue, LaneId, QueueId};

    /// A lane whose completed value a test sets by hand.
    #[derive(Debug)]
    struct HandLane {
        id: QueueId,
        completed: AtomicU64,
    }

    impl Default for HandLane {
        fn default() -> Self {
            Self {
                id: QueueId::next(),
                completed: AtomicU64::new(0),
            }
        }
    }

    impl DeviceQueue for HandLane {
        fn id(&self) -> QueueId {
            self.id
        }

        fn completed(&self) -> u64 {
            self.completed.load(Ordering::Acquire)
        }

        fn name(&self) -> &str {
            "hand"
        }
    }

    /// A token a test completes by hand, counting how often it was queried.
    #[derive(Clone, Default)]
    struct Token {
        done: Arc<AtomicBool>,
        queries: Arc<AtomicUsize>,
    }

    impl Ready for Token {
        fn is_ready(&mut self) -> bool {
            self.queries.fetch_add(1, Ordering::Relaxed);
            self.done.load(Ordering::Acquire)
        }
    }

    struct Tagged;

    impl Frame for Tagged {}

    fn tagged(id: u64) -> FrameBox {
        FrameBox::new(FrameHeader::new(id), Tagged)
    }

    fn setup() -> (Arc<Completions>, Rig) {
        let lane = Arc::new(HandLane::default());
        let pool = Arc::new(LanePool::new(vec![lane.clone() as Arc<dyn DeviceQueue>]));
        (Completions::new(&pool), Rig { lane, _pool: pool })
    }

    /// What a test keeps of a set-up: the lane (through `Deref`) and the pool the source only holds weakly.
    struct Rig {
        lane: Arc<HandLane>,
        _pool: Arc<LanePool>,
    }

    impl std::ops::Deref for Rig {
        type Target = HandLane;

        fn deref(&self) -> &HandLane {
            &self.lane
        }
    }

    thread_local! {
        /// The frames `poll` took out, held until the test's thread ends: a frame emitted is not a frame ended.
        static EMITTED: RefCell<Vec<FrameBox>> = const { RefCell::new(Vec::new()) };
    }

    /// One poll by hand: what the poll frame does, then a pull of what it found.
    fn poll(completions: &Completions) -> Vec<u64> {
        completions.reap();
        let mut out = Vec::new();
        completions.pull(
            &mut |frame| {
                out.push(frame.header().id_hash());
                EMITTED.with_borrow_mut(|kept| kept.push(frame));
            },
            &mut |_| false,
            u64::MAX,
        );
        out
    }

    #[test]
    fn a_continuation_is_emitted_only_once_its_token_completed() {
        let (completions, _rig) = setup();
        let token = Token::default();
        completions
            .after(Box::new(token.clone()), tagged(1))
            .unwrap();
        assert_eq!(completions.pending(), 1);
        assert!(poll(&completions).is_empty(), "nothing is done at once");
        token.done.store(true, Ordering::Release);
        assert_eq!(poll(&completions), [1]);
        assert_eq!(completions.pending(), 0);
        assert!(poll(&completions).is_empty(), "emitted once");
    }

    /// A condition its owner keeps and registers again after each emission.
    #[derive(Default)]
    struct Flag {
        set: AtomicBool,
        queries: AtomicUsize,
    }

    impl Wake for Flag {
        fn is_ready(&self) -> bool {
            self.queries.fetch_add(1, Ordering::Relaxed);
            self.set.load(Ordering::Acquire)
        }
    }

    #[test]
    fn a_kept_wake_is_emitted_when_it_holds_and_can_be_registered_again() {
        let (completions, _rig) = setup();
        let flag = Arc::new(Flag::default());
        for round in 1..=3u64 {
            completions.after_wake(flag.clone(), tagged(round)).unwrap();
            assert_eq!(completions.pending(), 1);
            assert!(poll(&completions).is_empty(), "round {round}: not yet");
            assert_eq!(flag.queries.load(Ordering::Relaxed), 1, "queried once");
            flag.queries.store(0, Ordering::Relaxed);
            flag.set.store(true, Ordering::Release);
            assert_eq!(poll(&completions), [round]);
            assert_eq!(completions.pending(), 0);
            assert_eq!(
                Arc::strong_count(&flag),
                1,
                "the source let go of it when it emitted"
            );
            flag.set.store(false, Ordering::Release);
            flag.queries.store(0, Ordering::Relaxed);
        }
        assert!(poll(&completions).is_empty(), "emitted once each");
    }

    #[test]
    fn each_poll_queries_each_pending_token_once() {
        let (completions, _rig) = setup();
        let tokens: Vec<Token> = (0..5).map(|_| Token::default()).collect();
        for (i, token) in tokens.iter().enumerate() {
            completions
                .after(Box::new(token.clone()), tagged(i as u64))
                .unwrap();
        }
        for _ in 0..3 {
            poll(&completions);
        }
        assert!(
            tokens
                .iter()
                .all(|t| t.queries.load(Ordering::Relaxed) == 3)
        );
    }

    #[test]
    fn completed_operations_are_emitted_in_registration_order() {
        let (completions, lane) = setup();
        let late = Token::default();
        completions
            .after_marker(Marker::new(lane.id, LaneId(0), 2), tagged(10))
            .unwrap();
        completions
            .after(Box::new(late.clone()), tagged(11))
            .unwrap();
        completions
            .after_marker(Marker::new(lane.id, LaneId(0), 1), tagged(12))
            .unwrap();
        completions.at(Instant::now(), tagged(13)).unwrap();
        assert_eq!(poll(&completions), [13]);
        lane.completed.store(2, Ordering::Release);
        late.done.store(true, Ordering::Release);
        assert_eq!(poll(&completions), [10, 11, 12]);
    }

    /// A continuation of one ordered chain (the routing hash `chain`), told apart by its `tag`: it adds the tag to
    /// `ran` when it is dropped, which is how the order it was handed out in shows.
    struct Linked {
        tag: u64,
        ran: Arc<Mutex<Vec<u64>>>,
    }

    impl Frame for Linked {}

    impl Drop for Linked {
        fn drop(&mut self) {
            self.ran
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(self.tag);
        }
    }

    fn linked(chain: u64, tag: u64, ran: &Arc<Mutex<Vec<u64>>>) -> FrameBox {
        FrameBox::new(
            FrameHeader::new(chain),
            Linked {
                tag,
                ran: ran.clone(),
            },
        )
    }

    fn linked_killable(
        chain: u64,
        tag: u64,
        ran: &Arc<Mutex<Vec<u64>>>,
        kill: &Arc<AtomicBool>,
    ) -> FrameBox {
        FrameBox::new(
            FrameHeader::with_kill_switch(chain, Some(kill.clone())),
            Linked {
                tag,
                ran: ran.clone(),
            },
        )
    }

    fn linked_unordered(tag: u64, ran: &Arc<Mutex<Vec<u64>>>, kill: &Arc<AtomicBool>) -> FrameBox {
        let mut header = FrameHeader::with_kill_switch(0, Some(kill.clone()));
        header.randomize_hash(tag);
        FrameBox::new(
            header,
            Linked {
                tag,
                ran: ran.clone(),
            },
        )
    }

    /// One poll by hand, ending each continuation that comes out.
    fn poll_ending(completions: &Completions) {
        completions.reap();
        completions.pull(
            &mut |frame| DefaultExecutor::new().run(frame),
            &mut |_| false,
            u64::MAX,
        );
    }

    /// A lane that moves on between two reads of it: the first read says nothing is done, every later one says
    /// all is (a device that finished work while the poller was away).
    #[derive(Debug)]
    struct AdvancingLane {
        id: QueueId,
        reads: AtomicUsize,
    }

    impl DeviceQueue for AdvancingLane {
        fn id(&self) -> QueueId {
            self.id
        }

        fn completed(&self) -> u64 {
            if self.reads.fetch_add(1, Ordering::SeqCst) == 0 {
                0
            } else {
                u64::MAX
            }
        }

        fn name(&self) -> &str {
            "advancing"
        }
    }

    #[test]
    fn two_markers_of_one_ordered_chain_never_swap_when_the_lane_advances_between_their_queries() {
        let lane = Arc::new(AdvancingLane {
            id: QueueId::next(),
            reads: AtomicUsize::new(0),
        });
        let pool = Arc::new(LanePool::new(vec![lane.clone() as Arc<dyn DeviceQueue>]));
        let completions = Completions::new(&pool);
        let ran = Arc::new(Mutex::new(Vec::new()));
        completions
            .after_marker(Marker::new(lane.id, LaneId(0), 1), linked(7, 1, &ran))
            .unwrap();
        completions
            .after_marker(Marker::new(lane.id, LaneId(0), 2), linked(7, 2, &ran))
            .unwrap();
        // The first query found marker 1 not done; marker 2, behind it in its chain, waits for it.
        poll_ending(&completions);
        assert!(
            ran.lock().unwrap().is_empty(),
            "nothing leaves ahead of marker 1"
        );
        poll_ending(&completions);
        assert_eq!(*ran.lock().unwrap(), [1, 2], "registration order");
    }

    #[test]
    fn a_completed_operation_waits_for_an_earlier_one_of_its_chain_whatever_kind_it_waits_on() {
        let (completions, _rig) = setup();
        let ran = Arc::new(Mutex::new(Vec::new()));
        let (first, second, other) = (Token::default(), Token::default(), Token::default());
        second.done.store(true, Ordering::Release);
        other.done.store(true, Ordering::Release);
        completions
            .after(Box::new(first.clone()), linked(7, 1, &ran))
            .unwrap();
        completions
            .after(Box::new(second.clone()), linked(7, 2, &ran))
            .unwrap();
        // Another chain is not held back by it.
        completions
            .after(Box::new(other.clone()), linked(8, 3, &ran))
            .unwrap();
        poll_ending(&completions);
        assert_eq!(*ran.lock().unwrap(), [3]);
        assert_eq!(
            second.queries.load(Ordering::Relaxed),
            0,
            "an operation held back behind its chain is not queried"
        );
        first.done.store(true, Ordering::Release);
        poll_ending(&completions);
        assert_eq!(
            *ran.lock().unwrap(),
            [3, 1, 2],
            "registration order within the chain"
        );
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn a_timer_is_not_part_of_a_chain_and_goes_out_at_its_own_deadline() {
        let (completions, _rig) = setup();
        let ran = Arc::new(Mutex::new(Vec::new()));
        let now = Instant::now();
        completions
            .at(now + Duration::from_secs(3600), linked(7, 1, &ran))
            .unwrap();
        completions.at(now, linked(7, 2, &ran)).unwrap();
        poll_ending(&completions);
        assert_eq!(
            *ran.lock().unwrap(),
            [2],
            "a due timer is not held behind a long one"
        );
        assert_eq!(completions.pending(), 1);
    }

    #[test]
    fn an_entry_held_behind_its_chains_head_costs_no_polling() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let ran = Arc::new(Mutex::new(Vec::new()));
        let cell = Arc::new(RetireCell::new());
        // The head waits for a bell; the entry behind it could only be polled blind, and is not looked at.
        completions
            .after_retired(cell.clone(), linked(7, 1, &ran))
            .unwrap();
        completions
            .after(Box::new(Token::default()), linked(7, 2, &ran))
            .unwrap();
        completions.request(8);
        assert_eq!(hands.run(), 1, "one look, from the registration");
        for visit in 0..20_000 {
            if visit % 2 == 0 {
                completions.pull(&mut |_| panic!("nothing is ready"), &mut |_| false, 8);
            } else {
                completions.request(8);
            }
            assert_eq!(hands.kept(), 0, "a held entry asks for no polls");
        }
    }

    #[test]
    fn an_operation_that_has_no_frame_yet_is_outside_the_chains() {
        struct Yields(Arc<Mutex<Vec<u64>>>, bool);
        impl Pending for Yields {
            fn poll(&mut self) -> Option<FrameBox> {
                std::mem::replace(&mut self.1, true).then(|| linked(7, 9, &self.0))
            }
        }
        let (completions, _rig) = setup();
        let ran = Arc::new(Mutex::new(Vec::new()));
        completions
            .after(Box::new(Token::default()), linked(7, 1, &ran))
            .unwrap();
        completions
            .register(Box::new(Yields(ran.clone(), false)))
            .unwrap();
        poll_ending(&completions);
        assert!(ran.lock().unwrap().is_empty());
        poll_ending(&completions);
        assert_eq!(
            *ran.lock().unwrap(),
            [9],
            "the frame of a pending operation goes out when it is yielded, ahead of an earlier chain entry still waiting"
        );
    }

    #[test]
    fn a_head_that_panics_in_its_query_promotes_the_next_of_its_chain_in_the_same_scan() {
        struct Panics;
        impl Ready for Panics {
            fn is_ready(&mut self) -> bool {
                panic!("a query that panics")
            }
        }
        let (completions, _rig) = setup();
        let ran = Arc::new(Mutex::new(Vec::new()));
        let done = Token::default();
        done.done.store(true, Ordering::Release);
        completions
            .after(Box::new(Panics), linked(7, 1, &ran))
            .unwrap();
        completions
            .after(Box::new(done), linked(7, 2, &ran))
            .unwrap();
        poll_ending(&completions);
        assert_eq!(
            *ran.lock().unwrap(),
            [1, 2],
            "the panicked entry ends, then the next goes out"
        );
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn a_chain_is_looked_at_up_to_its_first_operation_not_done() {
        let (completions, _rig) = setup();
        let ran = Arc::new(Mutex::new(Vec::new()));
        let tokens: Vec<Token> = (0..4).map(|_| Token::default()).collect();
        for (tag, token) in tokens.iter().enumerate() {
            completions
                .after(Box::new(token.clone()), linked(7, tag as u64, &ran))
                .unwrap();
        }
        tokens[0].done.store(true, Ordering::Release);
        tokens[1].done.store(true, Ordering::Release);
        poll_ending(&completions);
        assert_eq!(*ran.lock().unwrap(), [0, 1]);
        let queries: Vec<usize> = tokens
            .iter()
            .map(|t| t.queries.load(Ordering::Relaxed))
            .collect();
        assert_eq!(
            queries,
            [1, 1, 1, 0],
            "up to the first one not done, and no further"
        );
    }

    #[test]
    fn a_cancelled_head_that_can_never_complete_ends_and_the_next_of_its_chain_goes_out() {
        let (completions, rig) = setup();
        let ran = Arc::new(Mutex::new(Vec::new()));
        let kill = Arc::new(AtomicBool::new(false));
        let done = Token::default();
        done.done.store(true, Ordering::Release);
        // A marker no lane will reach, and an operation behind it that is done.
        completions
            .after_marker(
                Marker::new(rig.id, LaneId(0), 99),
                linked_killable(7, 1, &ran, &kill),
            )
            .unwrap();
        completions
            .after(Box::new(done), linked(7, 2, &ran))
            .unwrap();
        poll_ending(&completions);
        assert!(
            ran.lock().unwrap().is_empty(),
            "a head that never completes holds its chain: nothing times it out"
        );
        kill.store(true, Ordering::Release);
        poll_ending(&completions);
        assert_eq!(
            *ran.lock().unwrap(),
            [1, 2],
            "the cancelled head ends (its frame is handed out dead) and the next goes out in the same scan"
        );
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn a_killed_unordered_entry_and_a_killed_timer_end_at_the_next_reap_though_their_conditions_never_come()
     {
        let (completions, rig) = setup();
        let ran = Arc::new(Mutex::new(Vec::new()));
        let (kill_ready, kill_timer, kill_marker, kill_kept) = (
            Arc::new(AtomicBool::new(false)),
            Arc::new(AtomicBool::new(false)),
            Arc::new(AtomicBool::new(false)),
            Arc::new(AtomicBool::new(false)),
        );
        // None is in a chain: one never ready, one an hour out, one on a marker never reached, one never killed.
        completions
            .after(
                Box::new(Token::default()),
                linked_unordered(1, &ran, &kill_ready),
            )
            .unwrap();
        completions
            .at(
                Instant::now() + Duration::from_secs(3600),
                linked_unordered(2, &ran, &kill_timer),
            )
            .unwrap();
        completions
            .after_marker(
                Marker::new(rig.id, LaneId(0), 99),
                linked_unordered(3, &ran, &kill_marker),
            )
            .unwrap();
        completions
            .after(
                Box::new(Token::default()),
                linked_unordered(4, &ran, &kill_kept),
            )
            .unwrap();
        poll_ending(&completions);
        assert!(ran.lock().unwrap().is_empty());
        assert_eq!(completions.pending(), 4);
        for kill in [&kill_ready, &kill_timer] {
            kill.store(true, Ordering::Release);
        }
        poll_ending(&completions);
        assert_eq!(
            *ran.lock().unwrap(),
            [1, 2],
            "the killed ones end as dead continuations at the next reap, the others keep waiting"
        );
        assert_eq!(completions.pending(), 2);
        kill_marker.store(true, Ordering::Release);
        poll_ending(&completions);
        assert_eq!(*ran.lock().unwrap(), [1, 2, 3]);
        assert_eq!(completions.pending(), 1);
        // The last one is left to the source's drop.
    }

    #[test]
    fn a_timer_fires_at_or_after_its_deadline_and_its_lateness_is_measured() {
        let (completions, _rig) = setup();
        completions
            .at(Instant::now() + Duration::from_secs(3600), tagged(1))
            .unwrap();
        completions
            .at(Instant::now() - Duration::from_millis(5), tagged(2))
            .unwrap();
        assert_eq!(poll(&completions), [2]);
        assert_eq!(completions.pending(), 1);
        let (p50, _, max) = completions.lateness_us();
        // The maximum is exact. A percentile is interpolated within its bucket (a quarter of the
        // value wide), and never above the maximum.
        assert!(max >= 5_000, "a timer 5 ms overdue is at least 5 ms late");
        assert!(
            p50 >= 5_000 * 3 / 4 && p50 <= max,
            "the median is within a bucket of the one sample: {p50} of {max}"
        );
    }

    /// Registers `what` as if it had been registered `age` ago, so a test sets the wait's length without waiting.
    fn register_aged(completions: &Completions, what: Waits, age: Duration) {
        completions.pending.fetch_add(1, Ordering::AcqRel);
        completions.waiting.fetch_add(1, Ordering::AcqRel);
        let last_seen = Instant::now()
            .checked_sub(age)
            .expect("an old enough clock");
        let queued = completions
            .incoming
            .offer(Slot::Waiting(Waiting { what, last_seen }));
        assert!(queued.is_ok());
        completions.events.fetch_add(1, Ordering::Release);
    }

    const LONG_WAIT: Duration = Duration::from_secs(10);

    #[test]
    fn lateness_of_a_timer_counts_from_its_deadline_not_its_registration() {
        let completions = bare();
        let before = Instant::now();
        let deadline = before + Duration::from_millis(5);
        register_aged(
            &completions,
            Waits::At {
                deadline,
                frame: tagged(1),
                timer_id: completions.next_timer_id.fetch_add(1, Ordering::Relaxed),
                state: Arc::new(AtomicU8::new(TIMER_ARMED)),
            },
            LONG_WAIT,
        );
        std::thread::sleep(Duration::from_millis(25));
        assert_eq!(poll(&completions), [1]);
        let after = Instant::now();
        let (_, _, max) = completions.lateness_us();
        assert!(max >= 20_000, "found 20 ms after its deadline: {max}");
        assert!(
            max <= (after - before).as_micros() as u64 + 1,
            "not the wait: {max}"
        );
    }

    #[test]
    fn lateness_of_a_bell_gated_wait_counts_from_the_ring_not_its_registration() {
        let completions = bare();
        let cell = Arc::new(RetireCell::new());
        assert!(cell.ring(&completions.events));
        register_aged(
            &completions,
            Waits::Retired(cell.clone(), tagged(2)),
            LONG_WAIT,
        );
        let before = Instant::now();
        cell.arrive(0);
        std::thread::sleep(Duration::from_millis(20));
        assert_eq!(poll(&completions), [2]);
        let after = Instant::now();
        let (_, _, max) = completions.lateness_us();
        assert!(max >= 20_000, "found 20 ms after the ring: {max}");
        assert!(
            max <= (after - before).as_micros() as u64 + 1,
            "not the wait: {max}"
        );
    }

    #[test]
    fn lateness_of_a_retirement_polled_blind_counts_from_its_arrival_too() {
        let completions = bare();
        let cell = Arc::new(RetireCell::new());
        register_aged(
            &completions,
            Waits::Retired(cell.clone(), tagged(3)),
            LONG_WAIT,
        );
        let before = Instant::now();
        cell.arrive(0);
        std::thread::sleep(Duration::from_millis(20));
        assert_eq!(poll(&completions), [3]);
        let after = Instant::now();
        let (_, _, max) = completions.lateness_us();
        assert!(max >= 20_000, "found 20 ms after the arrival: {max}");
        assert!(
            max <= (after - before).as_micros() as u64 + 1,
            "not the wait: {max}"
        );
    }

    #[test]
    fn lateness_of_a_polled_condition_counts_from_the_last_look() {
        let completions = bare();
        let token = Token::default();
        register_aged(
            &completions,
            Waits::Ready(Box::new(token.clone()), tagged(4)),
            LONG_WAIT,
        );
        token.done.store(true, Ordering::Release);
        assert_eq!(poll(&completions), [4]);
        let (_, _, max) = completions.lateness_us();
        assert!(
            max >= LONG_WAIT.as_micros() as u64,
            "an upper bound from the registration, the last look: {max}"
        );
    }

    #[test]
    fn a_pending_operation_yields_its_own_continuation() {
        struct CountDown(u32);
        impl Pending for CountDown {
            fn poll(&mut self) -> Option<FrameBox> {
                self.0 = self.0.saturating_sub(1);
                (self.0 == 0).then(|| tagged(7))
            }
        }
        let (completions, _rig) = setup();
        completions.register(Box::new(CountDown(3))).unwrap();
        assert!(poll(&completions).is_empty());
        assert!(poll(&completions).is_empty());
        assert_eq!(poll(&completions), [7]);
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn a_poll_emits_no_more_than_its_demand() {
        let (completions, _rig) = setup();
        for i in 0..5 {
            completions.at(Instant::now(), tagged(i)).unwrap();
        }
        completions.reap();
        let mut out = Vec::new();
        assert_eq!(
            completions.pull(&mut |f| out.push(f.header().id_hash()), &mut |_| false, 2),
            2
        );
        assert_eq!(out, [0, 1]);
        assert_eq!(poll(&completions), [2, 3, 4]);
    }

    /// The lattice's direct pulls stop before ordered frames: a held-back continuation keeps its
    /// place, and what was registered after it waits behind it.
    #[test]
    fn a_pull_stops_before_the_continuation_its_stop_matches_and_keeps_the_order() {
        let (completions, _rig) = setup();
        let token = Token::default();
        token.done.store(true, Ordering::Release);
        completions
            .after(Box::new(token.clone()), tagged(1))
            .unwrap();
        completions.at(Instant::now(), tagged(2)).unwrap();
        completions.reap();
        let mut out = Vec::new();
        let pulled = completions.pull(
            &mut |f| out.push(f.header().id_hash()),
            &mut |f| f.header().id_hash() == 1,
            9,
        );
        assert_eq!(
            (pulled, out.len()),
            (0, 0),
            "nothing passes the held-back continuation"
        );
        assert_eq!(completions.pending(), 2);
        assert_eq!(
            poll(&completions),
            [1, 2],
            "a later poll hands both on, in registration order"
        );
        assert_eq!(
            token.queries.load(Ordering::Relaxed),
            1,
            "a completed operation is not queried again"
        );
    }

    #[test]
    fn a_dead_continuation_is_still_emitted_so_its_holdings_end() {
        let (completions, _rig) = setup();
        let kill = Arc::new(AtomicBool::new(true));
        completions
            .at(
                Instant::now(),
                FrameBox::new(FrameHeader::with_kill_switch(5, Some(kill)), Tagged),
            )
            .unwrap();
        assert_eq!(poll(&completions), [5]);
    }

    /// A receiver that runs what it is pushed, recording the ids.
    #[derive(Default)]
    struct Recorder {
        ids: Mutex<Vec<u64>>,
        completed: AtomicBool,
    }

    impl euhedral_core::generics::LatticeTerminal for Recorder {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for Recorder {
        fn push(&self, frame: FrameBox) {
            self.ids.lock().unwrap().push(frame.header().id_hash());
        }

        fn on_complete(&self) {
            self.completed.store(true, Ordering::Release);
        }

        fn on_error(&self, _: euhedral_core::frames::Failure) {}
    }

    #[test]
    fn requests_push_up_to_the_accumulated_demand_and_complete_tells_the_downstream() {
        let (completions, _rig) = setup();
        let key_id = completions.key_id();
        let recorder = Arc::new(Recorder::default());
        completions.clone().add_downstream(recorder.clone());
        for i in 0..3 {
            completions.at(Instant::now(), tagged(i)).unwrap();
        }
        // Nothing is found yet (a request polls nothing), so each continuation waits: the poll frame is what the
        // request pushes, and it is not part of the demand.
        completions.request(1);
        assert_eq!(*recorder.ids.lock().unwrap(), [key_id]);
        // What the poll finds goes out within the demand already banked (1), and the rest with the next requests.
        completions.reap();
        assert_eq!(*recorder.ids.lock().unwrap(), [key_id, 0]);
        completions.request(1);
        assert_eq!(
            *recorder.ids.lock().unwrap(),
            [key_id, 0, 1],
            "the demand banked by the requests, up to the total"
        );
        completions.request(5);
        assert_eq!(*recorder.ids.lock().unwrap(), [key_id, 0, 1, 2]);
        completions.at(Instant::now(), tagged(3)).unwrap();
        completions.request(0);
        assert_eq!(
            recorder.ids.lock().unwrap().len(),
            4,
            "demand left over from earlier requests is not a request"
        );
        completions.complete();
        assert!(completions.is_complete() && recorder.completed.load(Ordering::Acquire));
    }

    fn bare() -> Arc<Completions> {
        Completions::without_lanes()
    }

    #[test]
    fn due_timers_without_lanes_are_emitted_in_registration_order_and_none_before_its_deadline() {
        let completions = bare();
        let now = Instant::now();
        completions
            .at(now + Duration::from_secs(3600), tagged(4))
            .unwrap();
        completions
            .at(now - Duration::from_millis(10), tagged(1))
            .unwrap();
        completions
            .at(now - Duration::from_millis(30), tagged(2))
            .unwrap();
        completions
            .at(now - Duration::from_millis(20), tagged(3))
            .unwrap();
        assert_eq!(completions.pending(), 4);
        assert_eq!(poll(&completions), [1, 2, 3], "not sorted by deadline");
        assert_eq!(completions.pending(), 1);
        assert!(poll(&completions).is_empty());
        let (_, _, max) = completions.lateness_us();
        assert!(max >= 10_000, "lateness is recorded as with lanes");
    }

    #[test]
    fn a_pending_operation_registered_without_lanes_is_polled_and_completes() {
        struct CountDown(u32);
        impl Pending for CountDown {
            fn poll(&mut self) -> Option<FrameBox> {
                self.0 = self.0.saturating_sub(1);
                (self.0 == 0).then(|| tagged(7))
            }
        }
        let completions = bare();
        completions.register(Box::new(CountDown(2))).unwrap();
        assert!(poll(&completions).is_empty());
        assert_eq!(poll(&completions), [7]);
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn a_ready_token_registered_without_lanes_completes() {
        let completions = bare();
        let token = Token::default();
        completions
            .after(Box::new(token.clone()), tagged(5))
            .unwrap();
        assert!(poll(&completions).is_empty());
        token.done.store(true, Ordering::Release);
        assert_eq!(poll(&completions), [5]);
    }

    /// What a refused registration must leave alone: the frame is neither run, finished nor dropped.
    #[derive(Default)]
    struct Probe {
        executed: AtomicUsize,
        finalized: AtomicUsize,
        dropped: AtomicUsize,
        polled: AtomicUsize,
    }

    impl Probe {
        /// A frame whose lifecycle calls and drop are counted here, and its address.
        fn frame(self: &Arc<Self>) -> (FrameBox, *const FrameHeader) {
            let frame = FrameBox::new(
                FrameHeader::new(7),
                Probed {
                    probe: self.clone(),
                },
            );
            let address = frame.header() as *const FrameHeader;
            (frame, address)
        }

        fn untouched(&self) -> bool {
            [&self.executed, &self.finalized, &self.dropped, &self.polled]
                .iter()
                .all(|count| count.load(Ordering::Acquire) == 0)
        }
    }

    struct Probed {
        probe: Arc<Probe>,
    }

    impl Frame for Probed {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.probe.executed.fetch_add(1, Ordering::AcqRel);
            Ok(())
        }

        fn do_finally(frame: TypedFrame<Self>) {
            frame.probe.finalized.fetch_add(1, Ordering::AcqRel);
        }
    }

    impl Drop for Probed {
        fn drop(&mut self) {
            self.probe.dropped.fetch_add(1, Ordering::AcqRel);
        }
    }

    /// A `Ready` or `Pending` that counts its polls and its drop in the probe.
    struct Waiter {
        probe: Arc<Probe>,
    }

    impl Ready for Waiter {
        fn is_ready(&mut self) -> bool {
            self.probe.polled.fetch_add(1, Ordering::AcqRel);
            false
        }
    }

    impl Pending for Waiter {
        fn poll(&mut self) -> Option<FrameBox> {
            self.probe.polled.fetch_add(1, Ordering::AcqRel);
            None
        }
    }

    impl Drop for Waiter {
        fn drop(&mut self) {
            self.probe.dropped.fetch_add(1, Ordering::AcqRel);
        }
    }

    /// The refused frame is the one passed (same address), and nothing ran, finished or dropped.
    fn assert_frame_returned(probe: &Probe, frame: &FrameBox, address: *const FrameHeader) {
        assert!(
            std::ptr::eq(frame.header(), address),
            "the refusal returns the caller's frame"
        );
        assert_eq!(probe.executed.load(Ordering::Acquire), 0, "it was not run");
        assert_eq!(
            probe.finalized.load(Ordering::Acquire),
            0,
            "no lifecycle method ran"
        );
        assert_eq!(
            probe.dropped.load(Ordering::Acquire),
            0,
            "it was not dropped"
        );
    }

    /// A completed source with the registration counters at zero.
    fn completed() -> (Arc<Completions>, Rig) {
        let (completions, rig) = setup();
        completions.complete();
        (completions, rig)
    }

    fn assert_nothing_registered(completions: &Completions) {
        assert_eq!(completions.pending(), 0);
        assert_eq!(completions.leaked_unreached().load(Ordering::Acquire), 0);
        assert!(poll(completions).is_empty());
    }

    #[test]
    fn after_on_a_complete_source_refuses_the_ready_and_the_frame_untouched() {
        let (completions, _rig) = completed();
        let probe = Arc::new(Probe::default());
        let (frame, address) = probe.frame();
        let refused = completions
            .after(
                Box::new(Waiter {
                    probe: probe.clone(),
                }),
                frame,
            )
            .unwrap_err();
        assert_eq!(refused.reason(), CompletionRefusal::Complete);
        let (ready, frame) = refused.into_inner();
        assert_frame_returned(&probe, &frame, address);
        assert_eq!(
            probe.polled.load(Ordering::Acquire),
            0,
            "the Ready was not polled"
        );
        assert_eq!(
            probe.dropped.load(Ordering::Acquire),
            0,
            "the Ready came back whole"
        );
        drop(ready);
        assert_nothing_registered(&completions);
    }

    #[test]
    fn after_marker_on_a_complete_source_refuses_the_marker_and_the_frame_untouched() {
        let (completions, rig) = completed();
        let probe = Arc::new(Probe::default());
        let (frame, address) = probe.frame();
        let marker = Marker::new(rig.id, LaneId(0), 9);
        let refused = completions.after_marker(marker, frame).unwrap_err();
        assert_eq!(refused.reason(), CompletionRefusal::Complete);
        let (returned, frame) = refused.into_inner();
        assert_eq!(returned, marker);
        assert_frame_returned(&probe, &frame, address);
        assert_nothing_registered(&completions);
    }

    #[test]
    fn after_marker_without_lanes_refuses_the_marker_and_the_frame_untouched() {
        let completions = bare();
        let probe = Arc::new(Probe::default());
        let (frame, address) = probe.frame();
        let marker = Marker::new(QueueId::next(), LaneId(0), 1);
        let refused = completions.after_marker(marker, frame).unwrap_err();
        assert_eq!(refused.reason(), CompletionRefusal::NoLanes);
        let (returned, frame) = refused.into_inner();
        assert_eq!(returned, marker);
        assert_frame_returned(&probe, &frame, address);
        assert_nothing_registered(&completions);
    }

    #[test]
    fn after_retired_on_a_complete_source_refuses_the_cell_and_the_frame_untouched() {
        let (completions, _rig) = completed();
        let probe = Arc::new(Probe::default());
        let (frame, address) = probe.frame();
        let cell = Arc::new(RetireCell::new());
        let refused = completions.after_retired(cell.clone(), frame).unwrap_err();
        assert_eq!(refused.reason(), CompletionRefusal::Complete);
        let (returned, frame) = refused.into_inner();
        assert!(Arc::ptr_eq(&returned, &cell));
        assert_eq!(
            Arc::strong_count(&cell),
            2,
            "the cell holds no claim of the source"
        );
        assert!(!cell.rings(&completions.events), "the cell was not rung");
        assert_frame_returned(&probe, &frame, address);
        assert_nothing_registered(&completions);
    }

    #[test]
    fn after_wake_on_a_complete_source_refuses_the_wake_and_the_frame_untouched() {
        let (completions, _rig) = completed();
        let probe = Arc::new(Probe::default());
        let (frame, address) = probe.frame();
        let flag = Arc::new(Flag::default());
        let refused = completions.after_wake(flag.clone(), frame).unwrap_err();
        assert_eq!(refused.reason(), CompletionRefusal::Complete);
        let (returned, frame) = refused.into_inner();
        assert!(std::ptr::addr_eq(
            Arc::as_ptr(&returned),
            Arc::as_ptr(&flag)
        ));
        assert_eq!(
            flag.queries.load(Ordering::Relaxed),
            0,
            "the wake was not queried"
        );
        assert_frame_returned(&probe, &frame, address);
        assert_nothing_registered(&completions);
    }

    #[test]
    fn a_registration_that_raced_complete_into_add_is_given_up_not_queued() {
        let (completions, _rig) = completed();
        let probe = Arc::new(Probe::default());
        let (frame, _) = probe.frame();
        // `add` is what a registration that read the flag before `complete` reaches after it.
        completions.add(Waits::At {
            deadline: Instant::now(),
            frame,
            timer_id: 0,
            state: Arc::new(AtomicU8::new(TIMER_ARMED)),
        });
        assert_eq!(
            probe.dropped.load(Ordering::Acquire),
            1,
            "its frame was dropped plainly"
        );
        assert_eq!(
            probe.finalized.load(Ordering::Acquire),
            0,
            "with no lifecycle method"
        );
        assert_nothing_registered(&completions);
    }

    #[test]
    fn at_on_a_complete_source_refuses_the_frame_untouched() {
        let (completions, _rig) = completed();
        let probe = Arc::new(Probe::default());
        let (frame, address) = probe.frame();
        let refused = completions.at(Instant::now(), frame).unwrap_err();
        assert_eq!(refused.reason(), CompletionRefusal::Complete);
        let frame = refused.into_inner();
        assert_frame_returned(&probe, &frame, address);
        assert_nothing_registered(&completions);
    }

    #[test]
    fn register_on_a_complete_source_refuses_the_pending_untouched() {
        let (completions, _rig) = completed();
        let probe = Arc::new(Probe::default());
        let refused = completions
            .register(Box::new(Waiter {
                probe: probe.clone(),
            }))
            .unwrap_err();
        assert_eq!(refused.reason(), CompletionRefusal::Complete);
        assert!(
            probe.untouched(),
            "the Pending was neither polled nor dropped"
        );
        drop(refused.into_inner());
        assert_eq!(probe.dropped.load(Ordering::Acquire), 1);
        assert_nothing_registered(&completions);
    }

    #[test]
    fn a_retirement_cell_registered_without_lanes_completes_when_it_arrives() {
        let completions = bare();
        let cell = Arc::new(RetireCell::new());
        completions.after_retired(cell.clone(), tagged(6)).unwrap();
        assert!(poll(&completions).is_empty());
        cell.arrive(0);
        assert_eq!(poll(&completions), [6]);
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn pending_and_reap_report_without_lanes() {
        let completions = bare();
        assert_eq!(completions.pending(), 0);
        assert_eq!(completions.reap(), 0);
        completions
            .at(Instant::now() + Duration::from_secs(3600), tagged(1))
            .unwrap();
        completions
            .at(Instant::now() - Duration::from_millis(1), tagged(2))
            .unwrap();
        assert_eq!(completions.pending(), 2);
        assert_eq!(completions.reap(), 1, "reap counts what it found completed");
        assert_eq!(completions.pending(), 2, "found is not yet handed out");
        assert_eq!(poll(&completions), [2]);
        assert_eq!(completions.pending(), 1);
    }

    /// A lane that records where it was destroyed: the count of its drops and the thread of the first.
    #[derive(Debug)]
    struct ProbeLane {
        id: QueueId,
        completed: AtomicU64,
        drops: Arc<AtomicUsize>,
        dropped_on: Arc<OnceLock<ThreadId>>,
    }

    impl DeviceQueue for ProbeLane {
        fn id(&self) -> QueueId {
            self.id
        }

        fn completed(&self) -> u64 {
            self.completed.load(Ordering::Acquire)
        }

        fn name(&self) -> &str {
            "probe"
        }
    }

    impl Drop for ProbeLane {
        fn drop(&mut self) {
            let _ = self.dropped_on.set(thread::current().id());
            self.drops.fetch_add(1, Ordering::AcqRel);
        }
    }

    /// A source on a pool of one probe lane. The pool is returned to the caller, its owner: the source holds it
    /// weakly. The lane's id, its drop count and the thread it was dropped on come with it.
    #[allow(clippy::type_complexity)]
    fn probed() -> (
        Arc<Completions>,
        Arc<LanePool>,
        QueueId,
        Arc<AtomicUsize>,
        Arc<OnceLock<ThreadId>>,
    ) {
        let drops = Arc::new(AtomicUsize::new(0));
        let dropped_on = Arc::new(OnceLock::new());
        let id = QueueId::next();
        let lane = Arc::new(ProbeLane {
            id,
            completed: AtomicU64::new(0),
            drops: drops.clone(),
            dropped_on: dropped_on.clone(),
        });
        let pool = Arc::new(LanePool::new(vec![lane as Arc<dyn DeviceQueue>]));
        (Completions::new(&pool), pool, id, drops, dropped_on)
    }

    #[test]
    fn the_owner_dropping_the_pool_destroys_the_lanes_there_while_a_source_is_alive() {
        let (completions, pool, id, drops, dropped_on) = probed();
        // Something pending on the lane: the source is in use when the owner lets go.
        completions
            .after_marker(Marker::new(id, LaneId(0), 3), tagged(1))
            .unwrap();
        assert_eq!(drops.load(Ordering::Acquire), 0);
        drop(pool);
        assert_eq!(
            drops.load(Ordering::Acquire),
            1,
            "the lane is destroyed at the owner's drop, not held by the source"
        );
        assert!(dropped_on.get().is_some());
        drop(completions);
        assert_eq!(
            drops.load(Ordering::Acquire),
            1,
            "the source's drop touches no lane"
        );
    }

    #[test]
    fn the_lanes_are_destroyed_on_the_owners_thread_not_the_one_that_drops_the_source() {
        let (completions, pool, id, drops, dropped_on) = probed();
        completions
            .after_marker(Marker::new(id, LaneId(0), 3), tagged(1))
            .unwrap();
        let owner = thread::current().id();
        // The owner drops the pool here; the source's last reference is dropped on another thread, as a worker's
        // release is. The scope joins it, so the order is fixed.
        drop(pool);
        thread::scope(|scope| {
            scope.spawn(move || drop(completions));
        });
        assert_eq!(drops.load(Ordering::Acquire), 1);
        assert_eq!(
            dropped_on.get(),
            Some(&owner),
            "destroyed where the owner dropped the pool"
        );
    }

    #[test]
    fn a_scan_with_no_marker_never_holds_the_pool_across_application_code() {
        struct DropsPool {
            pool: Option<Arc<LanePool>>,
            drops: Arc<AtomicUsize>,
            seen: Arc<AtomicUsize>,
        }
        impl Pending for DropsPool {
            fn poll(&mut self) -> Option<FrameBox> {
                // The owner's last drop, made while the scan is inside this poll.
                drop(self.pool.take());
                self.seen
                    .store(self.drops.load(Ordering::Acquire) + 100, Ordering::Release);
                Some(tagged(1))
            }
        }
        let (completions, pool, _, drops, _) = probed();
        let seen = Arc::new(AtomicUsize::new(0));
        completions
            .register(Box::new(DropsPool {
                pool: Some(pool),
                drops: drops.clone(),
                seen: seen.clone(),
            }))
            .unwrap();
        completions.reap();
        assert_eq!(
            seen.load(Ordering::Acquire),
            101,
            "the owner's drop destroyed the lane inside the poll: the scan held no pool"
        );
        assert_eq!(drops.load(Ordering::Acquire), 1);
    }

    #[test]
    fn a_completed_source_still_held_elsewhere_does_not_keep_the_lanes() {
        let (completions, pool, _, drops, _) = probed();
        // The lattice's let-go is a later release of its own reference: model it with a clone.
        let held_by_the_lattice = completions.clone();
        LatticeSource::complete(&*completions);
        drop(pool);
        assert_eq!(
            drops.load(Ordering::Acquire),
            1,
            "destroyed at the owner's drop"
        );
        drop(completions);
        assert_eq!(drops.load(Ordering::Acquire), 1);
        drop(held_by_the_lattice);
        assert_eq!(
            drops.load(Ordering::Acquire),
            1,
            "the last reference to the source destroys nothing of the device"
        );
    }

    #[test]
    fn markers_pending_when_the_pool_goes_are_leaked_and_counted_never_emitted() {
        let (completions, pool, id, drops, _) = probed();
        let leaks = completions.leaked_unreached();
        let (unreached, unreached_ends) = counted(1);
        let (reached, reached_ends) = counted(2);
        let token = Token::default();
        let (waits, waits_ends) = counted(3);
        completions
            .after_marker(Marker::new(id, LaneId(0), 9), unreached)
            .unwrap();
        // Not reached by a lane that is gone is not known reached, whatever the lane said before.
        completions
            .after_marker(Marker::new(id, LaneId(0), 0), reached)
            .unwrap();
        completions.after(Box::new(token.clone()), waits).unwrap();
        assert_eq!(completions.pending(), 3);
        drop(pool);
        assert_eq!(drops.load(Ordering::Acquire), 1);
        assert!(poll(&completions).is_empty(), "no marker is emitted");
        assert_eq!(
            leaks.load(Ordering::Acquire),
            2,
            "both markers leaked and counted"
        );
        assert_eq!(completions.pending(), 1, "only the token still waits");
        // A marker registered after the pool went ends the same way, at the next poll.
        let (late, late_ends) = counted(4);
        completions
            .after_marker(Marker::new(id, LaneId(0), 0), late)
            .unwrap();
        assert!(poll(&completions).is_empty());
        assert_eq!(leaks.load(Ordering::Acquire), 3);
        // The token is not a marker: it completes as ever.
        token.done.store(true, Ordering::Release);
        assert_eq!(poll(&completions), [3]);
        drop(completions);
        for (name, ends) in [
            ("unreached", unreached_ends),
            ("reached", reached_ends),
            ("late", late_ends),
        ] {
            assert_eq!(
                ends.load(Ordering::Acquire),
                0,
                "the {name} frame never ran or finished"
            );
        }
        assert_eq!(
            waits_ends.load(Ordering::Acquire),
            0,
            "emitted, not finished by the source"
        );
        assert_eq!(leaks.load(Ordering::Acquire), 3);
    }

    #[test]
    fn markers_pending_at_the_source_drop_after_the_pool_went_are_leaked_and_counted() {
        let (completions, pool, id, _, _) = probed();
        let leaks = completions.leaked_unreached();
        let (frame, ends) = counted(1);
        completions
            .after_marker(Marker::new(id, LaneId(0), 0), frame)
            .unwrap();
        drop(pool);
        drop(completions);
        assert_eq!(ends.load(Ordering::Acquire), 0);
        assert_eq!(leaks.load(Ordering::Acquire), 1);
    }

    #[test]
    fn timers_and_pending_operations_keep_working_after_the_pool_is_gone() {
        struct CountDown(u32);
        impl Pending for CountDown {
            fn poll(&mut self) -> Option<FrameBox> {
                self.0 = self.0.saturating_sub(1);
                (self.0 == 0).then(|| tagged(7))
            }
        }
        let (completions, pool, _, _, _) = probed();
        drop(pool);
        let leaks = completions.leaked_unreached();
        completions
            .at(Instant::now() - Duration::from_millis(1), tagged(1))
            .unwrap();
        completions.register(Box::new(CountDown(2))).unwrap();
        assert_eq!(poll(&completions), [1]);
        assert_eq!(poll(&completions), [7]);
        assert_eq!(completions.pending(), 0);
        assert_eq!(leaks.load(Ordering::Acquire), 0);
    }

    /// A frame whose ends are counted (its drop), and who got it: a test's `ends`
    /// must come to exactly one per frame, whichever of emitted or cancelled it was.
    struct Counted {
        ends: Arc<AtomicUsize>,
    }

    impl Frame for Counted {}

    impl Drop for Counted {
        fn drop(&mut self) {
            self.ends.fetch_add(1, Ordering::AcqRel);
        }
    }

    fn counted(id: u64) -> (FrameBox, Arc<AtomicUsize>) {
        let ends = Arc::new(AtomicUsize::new(0));
        let frame = FrameBox::new(FrameHeader::new(id), Counted { ends: ends.clone() });
        (frame, ends)
    }

    /// Runs `body` on its own thread and fails if it does not finish in `limit`: a hung test must
    /// not hang the suite.
    fn within<R: Send + 'static>(limit: Duration, body: impl FnOnce() -> R + Send + 'static) -> R {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = tx.send(body());
        });
        rx.recv_timeout(limit)
            .expect("the test did not finish in time")
    }

    /// A pull as the executor would see it: the continuations are run to their end.
    fn pull_and_end(completions: &Completions) -> usize {
        completions.reap();
        let mut emitted = 0;
        completions.pull(
            &mut |frame| {
                emitted += 1;
                DefaultExecutor::new().run(frame);
            },
            &mut |_| false,
            u64::MAX,
        );
        emitted
    }

    /// Behind the marker, by position: queued as a registration that missed the flag would be.
    fn queue_behind_the_marker(completions: &Completions, frame: FrameBox) {
        completions.pending.fetch_add(1, Ordering::AcqRel);
        completions.waiting.fetch_add(1, Ordering::AcqRel);
        let queued = completions.incoming.offer(Slot::Waiting(Waiting {
            what: Waits::At {
                deadline: completions.now(),
                frame,
                timer_id: completions.next_timer_id.fetch_add(1, Ordering::Relaxed),
                state: Arc::new(AtomicU8::new(TIMER_ARMED)),
            },
            last_seen: completions.now(),
        }));
        assert!(queued.is_ok());
    }

    #[test]
    fn a_registration_ahead_of_the_marker_is_emitted_and_one_behind_it_is_cancelled() {
        let (completions, _rig) = setup();
        let (ahead, ahead_ends) = counted(1);
        completions.at(Instant::now(), ahead).unwrap();
        completions.complete();
        let (behind, behind_ends) = counted(2);
        queue_behind_the_marker(&completions, behind);
        assert_eq!(completions.pending(), 2);
        completions.reap();
        let mut seen = Vec::new();
        completions.pull(
            &mut |frame| {
                seen.push(frame.header().id_hash());
                DefaultExecutor::new().run(frame);
            },
            &mut |_| false,
            u64::MAX,
        );
        assert_eq!(
            seen,
            [1],
            "only the one registered before complete is emitted"
        );
        assert_eq!(
            (
                ahead_ends.load(Ordering::Acquire),
                behind_ends.load(Ordering::Acquire)
            ),
            (1, 1),
            "each ended once: the first by its emission, the second by its cancellation"
        );
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn a_reap_of_a_completed_source_cancels_what_landed_behind_the_marker_and_a_request_does_not() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        completions.complete();
        let (behind, ends) = counted(3);
        queue_behind_the_marker(&completions, behind);
        // A request runs no application code, and a completed source pushes no poll frame.
        completions.request(1);
        assert_eq!(hands.kept(), 0);
        assert_eq!(ends.load(Ordering::Acquire), 0, "a request cancels nothing");
        completions.reap();
        assert_eq!(ends.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn with_no_poll_the_last_drop_cancels_what_landed_behind_the_marker() {
        let (completions, _rig) = setup();
        completions.complete();
        let (behind, ends) = counted(4);
        queue_behind_the_marker(&completions, behind);
        assert_eq!(ends.load(Ordering::Acquire), 0, "nobody polled yet");
        drop(completions);
        assert_eq!(
            ends.load(Ordering::Acquire),
            1,
            "no registration is left without an end"
        );
    }

    /// A registration racing `complete` ends exactly once: emitted or cancelled, never both and
    /// never neither. One thread registers while another completes at an arbitrary point and the
    /// test thread polls; the frames that end up behind the marker are cancelled by a poll, and any
    /// left at the end by the drop.
    #[test]
    fn a_registration_racing_complete_runs_exactly_one_lifecycle_end() {
        const ROUNDS: usize = 1500;
        const PER_ROUND: usize = 64;
        within(Duration::from_secs(120), || {
            let mut refused_or_late = 0usize;
            for round in 0..ROUNDS {
                let (completions, _rig) = setup();
                let ends: Vec<Arc<AtomicUsize>> = (0..PER_ROUND).map(|_| Arc::default()).collect();
                let go = Arc::new(std::sync::Barrier::new(3));
                let registrar = {
                    let (completions, go) = (completions.clone(), go.clone());
                    let frames: Vec<FrameBox> = ends
                        .iter()
                        .enumerate()
                        .map(|(i, ends)| {
                            FrameBox::new(
                                FrameHeader::new(i as u64),
                                Counted { ends: ends.clone() },
                            )
                        })
                        .collect();
                    std::thread::spawn(move || {
                        go.wait();
                        for frame in frames {
                            // A registration that sees the flag is refused, and its frame comes back
                            // here and is dropped.
                            let _ = completions.at(Instant::now(), frame);
                        }
                    })
                };
                let completer = {
                    let (completions, go) = (completions.clone(), go.clone());
                    // Different offsets across rounds put the marker at different places.
                    let spin = (round * 37) % 400;
                    std::thread::spawn(move || {
                        go.wait();
                        for _ in 0..spin {
                            std::hint::spin_loop();
                        }
                        completions.complete();
                    })
                };
                go.wait();
                let mut emitted = 0;
                while !registrar.is_finished() || !completer.is_finished() {
                    emitted += pull_and_end(&completions);
                }
                registrar.join().unwrap();
                completer.join().unwrap();
                emitted += pull_and_end(&completions);
                // A last poll cancels what the registrar queued behind the marker.
                drop(completions);
                for (i, ends) in ends.iter().enumerate() {
                    assert_eq!(
                        ends.load(Ordering::Acquire),
                        1,
                        "round {round}: frame {i} must end exactly once"
                    );
                }
                refused_or_late += PER_ROUND - emitted;
            }
            // The marker falls inside the registrations in some rounds (a cancelled frame exists).
            assert!(
                refused_or_late > 0,
                "no round had a registration after complete"
            );
        });
    }

    /// 8 threads register 10 000 continuations each while the test thread polls by hand: every
    /// continuation is emitted exactly once, and each thread's keep the order it registered them.
    #[test]
    fn eight_threads_register_ten_thousand_each_and_each_is_emitted_once_in_thread_order() {
        const THREADS: u64 = 8;
        const EACH: u64 = 10_000;
        within(Duration::from_secs(120), || {
            let (completions, _rig) = setup();
            let registrars: Vec<_> = (0..THREADS)
                .map(|t| {
                    let completions = completions.clone();
                    std::thread::spawn(move || {
                        for i in 0..EACH {
                            completions.at(Instant::now(), tagged(t << 32 | i)).unwrap();
                        }
                    })
                })
                .collect();
            let mut next = [0u64; THREADS as usize];
            let mut total = 0u64;
            let deadline = Instant::now() + Duration::from_secs(100);
            while total < THREADS * EACH {
                assert!(
                    Instant::now() < deadline,
                    "the continuations did not all arrive"
                );
                completions.reap();
                completions.pull(
                    &mut |frame| {
                        let id = frame.header().id_hash();
                        let (t, i) = ((id >> 32) as usize, id & u64::from(u32::MAX));
                        assert_eq!(i, next[t], "thread {t}'s continuations keep their order");
                        next[t] += 1;
                        total += 1;
                    },
                    &mut |_| false,
                    u64::MAX,
                );
            }
            for registrar in registrars {
                registrar.join().unwrap();
            }
            assert_eq!(next, [EACH; THREADS as usize]);
            assert!(poll(&completions).is_empty(), "nothing is emitted twice");
            assert_eq!(completions.pending(), 0);
        });
    }

    /// A receiver that runs each frame it is pushed and ends it, as an executor does.
    struct Finisher;

    impl euhedral_core::generics::LatticeTerminal for Finisher {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for Finisher {
        fn push(&self, frame: FrameBox) {
            DefaultExecutor::new().run(frame);
        }

        fn on_complete(&self) {}

        fn on_error(&self, _: euhedral_core::frames::Failure) {}
    }

    /// 4 threads register while a fifth completes the source and the test thread drives only
    /// `request`: each continuation ends exactly once, emitted ahead of the marker or cancelled
    /// behind it.
    #[test]
    fn registrations_racing_complete_are_each_cancelled_or_emitted_once() {
        const THREADS: usize = 4;
        const PER_THREAD: usize = if cfg!(miri) { 4 } else { 50 };
        const ROUNDS: usize = if cfg!(miri) { 2 } else { 300 };
        within(Duration::from_secs(300), || {
            for round in 0..ROUNDS {
                let (completions, lane) = setup();
                completions.clone().add_downstream(Arc::new(Finisher));
                let ends: Vec<Arc<AtomicUsize>> =
                    (0..THREADS * PER_THREAD).map(|_| Arc::default()).collect();
                let go = Arc::new(std::sync::Barrier::new(THREADS + 2));
                let mut handles = Vec::new();
                for thread in 0..THREADS {
                    let (completions, go) = (completions.clone(), go.clone());
                    let frames: Vec<FrameBox> = (0..PER_THREAD)
                        .map(|i| {
                            let id = thread * PER_THREAD + i;
                            FrameBox::new(
                                FrameHeader::new(id as u64),
                                Counted {
                                    ends: ends[id].clone(),
                                },
                            )
                        })
                        .collect();
                    let marker = Marker::new(lane.id, LaneId(0), 0);
                    handles.push(std::thread::spawn(move || {
                        go.wait();
                        for frame in frames {
                            // A registration that sees the flag is refused: its frame comes back and is
                            // dropped here.
                            let _ = completions.after_marker(marker, frame);
                        }
                    }));
                }
                let completer = {
                    let (completions, go) = (completions.clone(), go.clone());
                    let spin = (round * 29) % 300;
                    std::thread::spawn(move || {
                        go.wait();
                        for _ in 0..spin {
                            std::hint::spin_loop();
                        }
                        completions.complete();
                    })
                };
                go.wait();
                while !handles.iter().all(|h| h.is_finished()) || !completer.is_finished() {
                    completions.request(8);
                }
                for handle in handles {
                    handle.join().unwrap();
                }
                completer.join().unwrap();
                // After `complete` only a pull emits (what was registered ahead of the marker), and
                // it cancels what is behind the marker.
                pull_and_end(&completions);
                drop(completions);
                for (i, ends) in ends.iter().enumerate() {
                    assert_eq!(
                        ends.load(Ordering::Acquire),
                        1,
                        "round {round}: frame {i} must end exactly once"
                    );
                }
            }
        });
    }

    #[test]
    fn a_request_while_another_thread_hands_out_returns_at_once() {
        let (completions, _rig) = setup();
        let recorder = Arc::new(Recorder::default());
        completions.clone().add_downstream(recorder.clone());
        completions.at(Instant::now(), tagged(1)).unwrap();
        completions.at(Instant::now(), tagged(2)).unwrap();
        completions.reap();
        let inside = std::sync::Barrier::new(2);
        let release = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let puller = scope.spawn(|| {
                completions.pull(
                    &mut |_frame| {
                        inside.wait();
                        release.wait();
                    },
                    &mut |_| false,
                    1,
                )
            });
            inside.wait();
            completions.request(1);
            assert!(
                recorder.ids.lock().unwrap().is_empty(),
                "the request did not wait for the poll, and pushed nothing yet"
            );
            assert_eq!(
                completions.demand.load(Ordering::Acquire),
                1,
                "it banked its demand"
            );
            release.wait();
            assert_eq!(puller.join().unwrap(), 1);
        });
        assert!(
            recorder.ids.lock().unwrap().is_empty(),
            "the pull pushed nothing as it let go: a pull never pushes"
        );
        assert_eq!(
            completions.pending(),
            1,
            "the continuation waits in the hand-out"
        );
        // The next request serves it, within the demand banked (1, and this request's 1).
        completions.request(1);
        assert_eq!(*recorder.ids.lock().unwrap(), [2]);
        assert_eq!(completions.demand.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 0);
    }

    /// A pending operation whose poll waits for the test, inside the poll.
    struct HeldPoll {
        inside: Arc<std::sync::Barrier>,
        release: Arc<std::sync::Barrier>,
    }

    impl Pending for HeldPoll {
        fn poll(&mut self) -> Option<FrameBox> {
            self.inside.wait();
            self.release.wait();
            Some(tagged(1))
        }
    }

    #[test]
    fn a_sweep_that_finds_the_poll_held_is_run_by_the_holder_when_it_lets_go() {
        let (completions, _rig) = setup();
        let (inside, release) = (
            Arc::new(std::sync::Barrier::new(2)),
            Arc::new(std::sync::Barrier::new(2)),
        );
        completions
            .register(Box::new(HeldPoll {
                inside: inside.clone(),
                release: release.clone(),
            }))
            .unwrap();
        let (behind, ends) = counted(9);
        std::thread::scope(|scope| {
            let poller = scope.spawn(|| completions.reap());
            inside.wait();
            completions.complete();
            queue_behind_the_marker(&completions, behind);
            // A late registration's sweep; the holder has the claim.
            completions.sweep();
            assert_eq!(
                ends.load(Ordering::Acquire),
                0,
                "the sweep left it to the holder"
            );
            release.wait();
            assert_eq!(poller.join().unwrap(), 1);
        });
        assert_eq!(
            ends.load(Ordering::Acquire),
            1,
            "the holder swept as it let go"
        );
        assert_eq!(
            completions.pending(),
            1,
            "the continuation waits for a hand-out"
        );
        assert_eq!(poll(&completions), [1]);
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn a_marker_registration_racing_complete_on_an_unreached_lane_is_not_emitted() {
        for _ in 0..if cfg!(miri) { 4 } else { 200 } {
            let (completions, lane) = setup();
            let (frame, ends) = counted(1);
            let marker = Marker::new(lane.id, LaneId(0), 5);
            std::thread::scope(|scope| {
                scope.spawn(|| {
                    // A registration that sees the flag is refused: its frame comes back and is
                    // dropped here.
                    let _ = completions.after_marker(marker, frame);
                });
                scope.spawn(|| completions.complete());
            });
            // Registered ahead of the marker or cancelled behind it; never emitted while the lane
            // has not reached it.
            let emitted = pull_and_end(&completions);
            assert_eq!(
                emitted, 0,
                "an unreached lane emits nothing, also after complete"
            );
            let leaks = completions.leaked_unreached();
            drop(completions);
            // Cancelled behind the marker (ended), or registered ahead of it and still waiting on an
            // unreached lane at drop (leaked and counted): one or the other, exactly once.
            assert_eq!(
                ends.load(Ordering::Acquire) + leaks.load(Ordering::Acquire),
                1,
                "the frame ends once or is leaked once"
            );
        }
    }

    #[test]
    fn dropping_the_source_cancels_what_it_absorbed_and_never_emitted() {
        let (completions, _rig) = setup();
        let token = Token::default();
        let (frame, ends) = counted(1);
        completions.after(Box::new(token), frame).unwrap();
        assert!(poll(&completions).is_empty(), "absorbed, in flight");
        assert_eq!(ends.load(Ordering::Acquire), 0);
        drop(completions);
        assert_eq!(
            ends.load(Ordering::Acquire),
            1,
            "ended by the drop, not lost"
        );
    }

    /// Runs each frame pushed to it through the default executor on the calling thread.
    struct RunInline;

    impl euhedral_core::generics::LatticeTerminal for RunInline {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for RunInline {
        fn push(&self, frame: FrameBox) {
            DefaultExecutor::new().run(frame);
        }

        fn on_complete(&self) {}

        fn on_error(&self, _: euhedral_core::frames::Failure) {}
    }

    /// What became of the probe frames of a test: the four lifecycle methods and `Drop` counted apart.
    #[derive(Default)]
    struct Ends {
        lifecycle: AtomicUsize,
        dropped: AtomicUsize,
    }

    struct Lifecycle {
        ends: Arc<Ends>,
    }

    impl Frame for Lifecycle {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.ends.lifecycle.fetch_add(1, Ordering::SeqCst);
            Ok(())
        }

        fn do_finally(frame: TypedFrame<Self>) {
            frame.ends.lifecycle.fetch_add(1, Ordering::SeqCst);
        }

        fn do_finally_with_error(frame: TypedFrame<Self>, _error: FrameError) {
            frame.ends.lifecycle.fetch_add(1, Ordering::SeqCst);
        }

        fn recycle(frame: TypedFrame<Self>) {
            frame.ends.lifecycle.fetch_add(1, Ordering::SeqCst);
        }
    }

    impl Drop for Lifecycle {
        fn drop(&mut self) {
            self.ends.dropped.fetch_add(1, Ordering::SeqCst);
        }
    }

    /// Drops a source that absorbed one `Lifecycle` frame (killed before the drop when `killed`) and had a dead-letter queue.
    /// Returns what the frame went through and how many frames the queue's handler received.
    fn drop_a_source_holding_a_probe(killed: bool) -> (Arc<Ends>, usize) {
        let received = Arc::new(AtomicUsize::new(0));
        let handled = received.clone();
        let queue = Arc::new(QueueIngestSink::new());
        let handle = DeadLetterHandle::new(queue.clone(), move |_frame, reason| {
            assert_eq!(reason, DeadLetterReason::SourceDropped);
            handled.fetch_add(1, Ordering::SeqCst);
        });
        queue.delegate().add_downstream(Arc::new(RunInline));
        let lane = Arc::new(HandLane::default());
        let pool = Arc::new(LanePool::new(vec![lane as Arc<dyn DeviceQueue>]));
        let completions = Completions::with_dead_letters(Some(&pool), handle);
        let ends = Arc::new(Ends::default());
        let switch = Arc::new(AtomicBool::new(false));
        let frame = FrameBox::new(
            FrameHeader::with_kill_switch(1, Some(switch.clone())),
            Lifecycle { ends: ends.clone() },
        );
        completions
            .after(Box::new(Token::default()), frame)
            .unwrap();
        assert!(poll(&completions).is_empty(), "absorbed, in flight");
        switch.store(killed, Ordering::Release);
        drop(completions);
        queue.delegate().request(u64::MAX);
        (ends, received.load(Ordering::SeqCst))
    }

    #[test]
    fn dropping_the_source_sends_an_alive_absorbed_frame_to_the_dead_letters_unfinalized() {
        let (ends, received) = drop_a_source_holding_a_probe(false);
        assert_eq!(received, 1, "the handler owned the frame once");
        assert_eq!(ends.dropped.load(Ordering::SeqCst), 1);
        assert_eq!(
            ends.lifecycle.load(Ordering::SeqCst),
            0,
            "no lifecycle method ran"
        );
    }

    #[test]
    fn dropping_the_source_drops_a_dead_absorbed_frame_plainly_and_sends_nothing() {
        let (ends, received) = drop_a_source_holding_a_probe(true);
        assert_eq!(received, 0, "a dead frame is not a dead letter");
        assert_eq!(ends.dropped.load(Ordering::SeqCst), 1);
        assert_eq!(
            ends.lifecycle.load(Ordering::SeqCst),
            0,
            "no lifecycle method ran"
        );
    }

    #[test]
    fn a_consumer_that_panics_leaves_a_request_refused_meanwhile_to_the_next_request() {
        let (completions, _rig) = setup();
        let recorder = Arc::new(Recorder::default());
        completions.clone().add_downstream(recorder.clone());
        completions.at(Instant::now(), tagged(1)).unwrap();
        completions.at(Instant::now(), tagged(2)).unwrap();
        completions.reap();
        let inside = std::sync::Barrier::new(2);
        let release = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let puller = scope.spawn(|| {
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    completions.pull(
                        &mut |_frame| {
                            inside.wait();
                            release.wait();
                            panic!("consumer failed");
                        },
                        &mut |_| false,
                        1,
                    )
                }))
            });
            inside.wait();
            completions.request(1);
            release.wait();
            assert!(puller.join().unwrap().is_err());
        });
        assert!(
            recorder.ids.lock().unwrap().is_empty(),
            "the unwinding pull pushed nothing"
        );
        completions.request(1);
        assert_eq!(
            *recorder.ids.lock().unwrap(),
            [2],
            "the next request served it: the banked demand was not lost"
        );
    }

    #[test]
    fn a_panicking_consumer_leaves_pending_exact() {
        let (completions, _rig) = setup();
        completions.at(Instant::now(), tagged(1)).unwrap();
        assert_eq!(completions.pending(), 1);
        completions.reap();
        let pulled = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            completions.pull(&mut |_| panic!("consumer failed"), &mut |_| false, 1)
        }));
        assert!(pulled.is_err());
        assert_eq!(
            completions.pending(),
            0,
            "the frame left the source when it was handed over"
        );
    }

    /// Takes frames until told otherwise; the first push waits for the test and then panics.
    struct PanicOncePush {
        inside: std::sync::Barrier,
        release: std::sync::Barrier,
        first: AtomicBool,
        ids: Mutex<Vec<u64>>,
    }

    impl euhedral_core::generics::LatticeTerminal for PanicOncePush {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for PanicOncePush {
        fn push(&self, frame: FrameBox) {
            if self.first.swap(false, Ordering::SeqCst) {
                self.inside.wait();
                self.release.wait();
                panic!("push failed");
            }
            self.ids.lock().unwrap().push(frame.header().id_hash());
        }

        fn on_complete(&self) {}

        fn on_error(&self, _: euhedral_core::frames::Failure) {}
    }

    #[test]
    fn a_panicking_push_keeps_demand_exact_and_serves_the_request_refused_meanwhile() {
        let (completions, _rig) = setup();
        let receiver = Arc::new(PanicOncePush {
            inside: std::sync::Barrier::new(2),
            release: std::sync::Barrier::new(2),
            first: AtomicBool::new(true),
            ids: Mutex::default(),
        });
        completions.clone().add_downstream(receiver.clone());
        completions.at(Instant::now(), tagged(1)).unwrap();
        completions.at(Instant::now(), tagged(2)).unwrap();
        completions.reap();
        std::thread::scope(|scope| {
            let requester = scope.spawn(|| {
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| completions.request(1)))
            });
            receiver.inside.wait();
            completions.request(1);
            receiver.release.wait();
            assert!(requester.join().unwrap().is_err());
        });
        assert_eq!(
            *receiver.ids.lock().unwrap(),
            [2],
            "the unwinding request served the one refused meanwhile"
        );
        assert_eq!(
            completions.demand.load(Ordering::SeqCst),
            0,
            "each frame handed over was taken off the demand, also the one whose push panicked"
        );
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn dropping_with_an_unreached_marker_leaks_the_frame_and_counts_it() {
        let (completions, lane) = setup();
        let leaks = completions.leaked_unreached();
        let (unreached, unreached_ends) = counted(1);
        let (reached, reached_ends) = counted(2);
        completions
            .after_marker(Marker::new(lane.id, LaneId(0), 9), unreached)
            .unwrap();
        completions
            .after_marker(Marker::new(lane.id, LaneId(0), 1), reached)
            .unwrap();
        lane.completed.store(1, Ordering::Release);
        drop(completions);
        assert_eq!(
            unreached_ends.load(Ordering::Acquire),
            0,
            "a frame whose device work may still run is not finished"
        );
        assert_eq!(leaks.load(Ordering::Acquire), 1, "and it is counted");
        assert_eq!(
            reached_ends.load(Ordering::Acquire),
            1,
            "one whose marker was reached is finished"
        );
    }

    #[test]
    fn a_late_registration_on_an_unreached_marker_is_leaked_and_counted() {
        let (completions, lane) = setup();
        let leaks = completions.leaked_unreached();
        completions.complete();
        let late_marker = |seq: u64, id: u64| {
            let (frame, ends) = counted(id);
            completions.pending.fetch_add(1, Ordering::AcqRel);
            completions.waiting.fetch_add(1, Ordering::AcqRel);
            let queued = completions.incoming.offer(Slot::Waiting(Waiting {
                what: Waits::Marker(Marker::new(lane.id, LaneId(0), seq), frame),
                last_seen: Instant::now(),
            }));
            assert!(queued.is_ok());
            ends
        };
        let unreached = late_marker(9, 1);
        let reached = late_marker(0, 2);
        // A poll of a completed source sweeps what landed behind the marker.
        completions.reap();
        assert_eq!(
            unreached.load(Ordering::Acquire),
            0,
            "the device may still use its frame"
        );
        assert_eq!(
            reached.load(Ordering::Acquire),
            1,
            "a reached marker is cancelled"
        );
        assert_eq!(leaks.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 0);
        // A registration refused on the spot comes back to the caller, and nothing is leaked for it.
        let (frame, refused) = counted(3);
        let marker = Marker::new(lane.id, LaneId(0), 9);
        let returned = completions.after_marker(marker, frame).unwrap_err();
        assert_eq!(refused.load(Ordering::Acquire), 0);
        assert_eq!(leaks.load(Ordering::Acquire), 1);
        drop(returned);
    }

    thread_local! {
        /// This thread is executing a frame: what a lattice worker is doing when it runs one.
        static IN_FRAME: Cell<bool> = const { Cell::new(false) };
    }

    /// A receiver that keeps what the source pushes, to be run by the test as a worker would.
    #[derive(Default)]
    struct Hands {
        frames: Mutex<Vec<FrameBox>>,
    }

    impl Hands {
        fn kept(&self) -> usize {
            self.frames.lock().unwrap().len()
        }

        /// The ids of what is kept, the poll frame's apart.
        fn ids(&self) -> Vec<u64> {
            self.frames
                .lock()
                .unwrap()
                .iter()
                .map(|f| f.header().id_hash())
                .collect()
        }

        /// Runs every frame kept, as a worker's executor does, and returns how many.
        fn run(&self) -> usize {
            let frames = std::mem::take(&mut *self.frames.lock().unwrap());
            let n = frames.len();
            for frame in frames {
                IN_FRAME.set(true);
                DefaultExecutor::new().run(frame);
                IN_FRAME.set(false);
            }
            n
        }
    }

    impl euhedral_core::generics::LatticeTerminal for Hands {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for Hands {
        fn push(&self, frame: FrameBox) {
            self.frames.lock().unwrap().push(frame);
        }

        fn on_complete(&self) {}

        fn on_error(&self, _: euhedral_core::frames::Failure) {}
    }

    /// A pending operation whose poll must run inside a frame's execution.
    struct PollsInAFrame(Arc<AtomicUsize>);

    impl Pending for PollsInAFrame {
        fn poll(&mut self) -> Option<FrameBox> {
            assert!(
                IN_FRAME.get(),
                "an operation was polled outside a frame's execution (in a request or a pull)"
            );
            self.0.fetch_add(1, Ordering::AcqRel);
            Some(tagged(2))
        }
    }

    #[test]
    fn request_and_pull_query_nothing_and_the_poll_frame_does() {
        let (completions, _rig) = setup();
        let key_id = completions.key_id();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let token = Token::default();
        completions
            .after(Box::new(token.clone()), tagged(1))
            .unwrap();
        let polls = Arc::new(AtomicUsize::new(0));
        completions
            .register(Box::new(PollsInAFrame(polls.clone())))
            .unwrap();

        // Neither call looks at an operation, and nothing is ready to hand out. A pull hands out and pushes no poll
        // frame (it is long); a request pushes it.
        assert_eq!(
            completions.pull(&mut |_| panic!("nothing is ready"), &mut |_| false, 9),
            0
        );
        assert_eq!(
            token.queries.load(Ordering::Relaxed),
            0,
            "no query in a pull"
        );
        assert_eq!(hands.kept(), 0, "a pull pushes nothing");
        completions.request(4);
        assert_eq!(hands.ids(), [key_id], "a request pushes the poll frame");
        completions.request(4);
        assert_eq!(
            token.queries.load(Ordering::Relaxed),
            0,
            "no query in a request"
        );
        assert_eq!(polls.load(Ordering::Relaxed), 0, "no poll in a request");
        assert_eq!(hands.kept(), 1, "one poll frame at a time");

        // The worker that runs it queries each operation once; what it found goes out within the demand banked
        // (8 requested; the poll frame is not part of it).
        assert_eq!(hands.run(), 1);
        assert_eq!(token.queries.load(Ordering::Relaxed), 1);
        assert_eq!(polls.load(Ordering::Relaxed), 1);
        assert_eq!(hands.ids(), [2], "the pending operation's continuation");
        hands.run();

        // The token completes: the next request pushes the poll frame again (it came home), and its
        // continuation follows.
        token.done.store(true, Ordering::Release);
        completions.request(1);
        assert_eq!(hands.ids(), [key_id]);
        hands.run();
        assert_eq!(hands.ids(), [1]);
        hands.run();
        assert_eq!(completions.pending(), 0);
        assert_eq!(token.queries.load(Ordering::Relaxed), 2);
        completions.request(1);
        assert_eq!(hands.kept(), 0, "nothing waits: nothing is pushed");
    }

    #[test]
    fn a_pull_hands_out_what_a_reap_found_without_querying_again() {
        let (completions, _rig) = setup();
        let token = Token::default();
        token.done.store(true, Ordering::Release);
        completions
            .after(Box::new(token.clone()), tagged(1))
            .unwrap();
        completions.at(Instant::now(), tagged(2)).unwrap();
        assert_eq!(completions.reap(), 2);
        assert_eq!(completions.pending(), 2, "found, not yet handed out");
        let mut out = Vec::new();
        let queries = token.queries.load(Ordering::Relaxed);
        for _ in 0..3 {
            completions.pull(&mut |f| out.push(f.header().id_hash()), &mut |_| false, 1);
        }
        assert_eq!(out, [1, 2]);
        assert_eq!(token.queries.load(Ordering::Relaxed), queries);
        assert_eq!(completions.pending(), 0);
    }

    /// Drops what it is pushed, unrun: a lattice that discarded the frame.
    #[derive(Default)]
    struct Discard {
        pushed: AtomicUsize,
    }

    impl euhedral_core::generics::LatticeTerminal for Discard {
        fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for Discard {
        fn push(&self, _frame: FrameBox) {
            self.pushed.fetch_add(1, Ordering::AcqRel);
        }

        fn on_complete(&self) {}

        fn on_error(&self, _: euhedral_core::frames::Failure) {}
    }

    #[test]
    fn a_poll_frame_that_was_dropped_unrun_is_replaced_so_the_polling_is_not_stranded() {
        let (completions, _rig) = setup();
        let discard = Arc::new(Discard::default());
        completions.clone().add_downstream(discard.clone());
        completions
            .at(Instant::now() + Duration::from_secs(3600), tagged(1))
            .unwrap();
        completions.request(1);
        assert_eq!(discard.pushed.load(Ordering::Relaxed), 1);
        // The frame was dropped without running: a new one is at home, and the next request pushes it.
        completions.request(1);
        assert_eq!(discard.pushed.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn a_poll_frame_whose_source_is_gone_does_nothing() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        completions
            .at(Instant::now() + Duration::from_secs(3600), tagged(1))
            .unwrap();
        completions.request(1);
        assert_eq!(hands.kept(), 1);
        drop(completions);
        // The frame holds the source weakly: it runs and ends without one.
        assert_eq!(hands.run(), 1);
    }

    #[test]
    fn the_poll_frame_is_not_part_of_the_demand_and_a_pull_neither_pushes_nor_hands_it_out() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        completions
            .at(Instant::now() + Duration::from_secs(3600), tagged(1))
            .unwrap();
        completions.request(1);
        assert_eq!(hands.kept(), 1);
        assert_eq!(
            completions.demand.load(Ordering::SeqCst),
            1,
            "the demand is untouched"
        );
        hands.run();
        // A timer an hour away needs no polling.
        completions.pull(&mut |_| panic!("nothing is ready"), &mut |_| false, 1);
        completions.request(1);
        assert_eq!(hands.kept(), 0);
        // A new registration is something new to look at, and the poll is wanted. A pull neither pushes the frame nor
        // hands it to its consumer: it is long (it queries every operation, with the application's code), and a frame a
        // worker runs from its pull keeps the worker in the handle meanwhile. A request pushes it.
        completions
            .at(Instant::now() + Duration::from_secs(3600), tagged(2))
            .unwrap();
        assert_eq!(
            completions.pull(
                &mut |_| panic!("a key is not handed out by a pull"),
                &mut |_| false,
                8
            ),
            0
        );
        assert_eq!(hands.kept(), 0, "a pull pushes nothing");
        completions.request(1);
        assert_eq!(hands.kept(), 1);
        // One at a time, whichever way it was asked for.
        completions.pull(
            &mut |_| panic!("a key is not handed out by a pull"),
            &mut |_| false,
            8,
        );
        completions.request(1);
        assert_eq!(hands.kept(), 1);
    }

    /// A pending operation that never ends, counting its polls.
    struct NeverReady(Arc<AtomicUsize>);

    impl Pending for NeverReady {
        fn poll(&mut self) -> Option<FrameBox> {
            self.0.fetch_add(1, Ordering::AcqRel);
            None
        }
    }

    #[test]
    fn a_registration_that_never_completes_is_polled_ever_less_often_and_the_source_reads_unproductive_between()
     {
        // A worker that finds nothing to do parks only if the handle it visits reads unproductive: a visit that
        // pushes a frame does not. So between polls, a visit must push nothing. The polls of a blind wait are
        // spaced by a window of time that doubles from 16 us to 100 us, whatever the visit rate.
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let polls = Arc::new(AtomicUsize::new(0));
        completions
            .register(Box::new(NeverReady(polls.clone())))
            .unwrap();
        let started = Instant::now();
        let mut visits = 0_u32;
        let mut pushes = 0;
        while started.elapsed() < Duration::from_millis(30) {
            if visits.is_multiple_of(2) {
                completions.pull(&mut |_| panic!("nothing is ready"), &mut |_| false, 8);
            } else {
                completions.request(8);
            }
            visits += 1;
            pushes += hands.run();
        }
        let elapsed = started.elapsed().as_micros() as usize;
        let polled = polls.load(Ordering::Relaxed);
        assert_eq!(
            polled, pushes,
            "one poll per poll frame, and nothing else polls"
        );
        assert!(polled >= 4, "it is still polled ({polled})");
        // After the first polls (the window starts at 16 us and reaches 100 us at the fourth) no two polls are less
        // than 100 us apart, so there are at most one per 100 us of the run, and a few more at the start.
        assert!(
            polled <= 6 + elapsed / 100,
            "{polled} polls in {elapsed} us and {visits} visits: the back-off did not grow"
        );
        // A new registration is polled at the next visit, however far the window had grown, and finding something
        // ends the back-off.
        completions.at(Instant::now(), tagged(9)).unwrap();
        completions.request(8);
        assert_eq!(hands.run(), 1, "a registration asks for a poll at once");
        assert_eq!(polls.load(Ordering::Relaxed), polled + 1);
        assert_eq!(hands.ids(), [9], "and what it found goes out");
        hands.run();
        completions.request(8);
        assert_eq!(hands.kept(), 1, "it found something: no window");
    }

    #[test]
    fn a_timer_needs_no_polling_before_its_deadline_and_is_polled_at_the_first_visit_after_it() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let deadline = Instant::now() + Duration::from_millis(3);
        completions.at(deadline, tagged(5)).unwrap();
        // The registration is something new: one poll, which finds nothing and learns the deadline.
        completions.request(8);
        assert_eq!(hands.run(), 1);
        // No visit pushes anything while the deadline is ahead (a visit that ended before it read the clock before it).
        let mut visits = 0_u32;
        loop {
            if visits.is_multiple_of(2) {
                completions.pull(&mut |_| panic!("nothing is ready"), &mut |_| false, 8);
            } else {
                completions.request(8);
            }
            visits += 1;
            if Instant::now() >= deadline {
                break;
            }
            assert_eq!(hands.kept(), 0, "polled before the deadline");
        }
        // The first request after the deadline pushes the poll frame, which finds the timer. (A pull pushes nothing.)
        while Instant::now() < deadline {}
        if hands.kept() == 0 {
            completions.pull(&mut |_| panic!("nothing is ready"), &mut |_| false, 8);
            assert_eq!(hands.kept(), 0, "a pull pushes nothing");
            completions.request(8);
        }
        assert_eq!(
            hands.run(),
            1,
            "polled at the first visit after the deadline"
        );
        // What it found went out within the demand the requests banked.
        assert_eq!(hands.ids(), [5]);
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn a_timer_registered_earlier_than_the_one_waiting_is_polled_at_its_own_deadline() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        completions
            .at(Instant::now() + Duration::from_secs(3600), tagged(1))
            .unwrap();
        completions.request(8);
        hands.run();
        completions.request(8);
        assert_eq!(hands.kept(), 0, "an hour away: nothing to look at");
        let soon = Instant::now() + Duration::from_millis(1);
        completions.at(soon, tagged(2)).unwrap();
        completions.request(8);
        assert_eq!(hands.run(), 1, "the new timer is something new to look at");
        while Instant::now() < soon {}
        completions.request(8);
        assert_eq!(
            hands.run(),
            1,
            "and it is polled at its deadline, not the hour's"
        );
    }

    #[test]
    fn a_wait_that_rings_a_bell_is_not_polled_until_it_rings() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let cell = Arc::new(RetireCell::new());
        completions.after_retired(cell.clone(), tagged(8)).unwrap();
        completions.request(8);
        assert_eq!(hands.run(), 1, "one look, from the registration");
        for visit in 0..20_000 {
            if visit % 2 == 0 {
                completions.pull(&mut |_| panic!("nothing is ready"), &mut |_| false, 8);
            } else {
                completions.request(8);
            }
            assert_eq!(
                hands.kept(),
                0,
                "a wait with a bell costs nothing while it waits"
            );
        }
        // The callback fills the cell and rings the bell: the next visit looks.
        cell.arrive(0);
        completions.request(8);
        assert_eq!(hands.run(), 1);
        assert_eq!(hands.ids(), [8], "and what it found goes out");
    }

    #[test]
    fn a_callback_that_arrived_before_the_registration_is_found_by_the_look_it_asks_for() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let cell = Arc::new(RetireCell::new());
        cell.arrive(0);
        completions.after_retired(cell.clone(), tagged(4)).unwrap();
        // The callback rang nothing (nobody had claimed the cell), and the wait is not blind: the registration is the
        // event that makes the key look, and the look finds the cell filled.
        completions.request(8);
        assert_eq!(hands.run(), 1);
        completions.request(8);
        assert_eq!(hands.ids(), [4]);
    }

    #[test]
    fn a_cell_another_source_claimed_is_polled_blind() {
        let (first, _rig_first) = setup();
        let (second, _rig_second) = setup();
        let hands = Arc::new(Hands::default());
        second.clone().add_downstream(hands.clone());
        let cell = Arc::new(RetireCell::new());
        first.after_retired(cell.clone(), tagged(1)).unwrap();
        // The cell rings the first source's bell, not this one's: this one cannot wait for a ring.
        second.after_retired(cell.clone(), tagged(2)).unwrap();
        second.request(8);
        hands.run();
        cell.arrive(0);
        let deadline = Instant::now() + Duration::from_secs(5);
        while !hands.ids().contains(&2) {
            assert!(Instant::now() < deadline, "the cell was never seen");
            second.request(8);
            hands.run();
        }
    }

    #[test]
    fn a_registration_that_races_a_poll_is_not_lost_to_its_back_off() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let polls = Arc::new(AtomicUsize::new(0));
        completions
            .register(Box::new(NeverReady(polls.clone())))
            .unwrap();
        completions.request(8);
        hands.run();
        // The key starts a poll; a registration arrives while it runs; the poll ends empty.
        completions
            .pacing
            .polling(completions.events.load(Ordering::Acquire));
        completions
            .register(Box::new(NeverReady(polls.clone())))
            .unwrap();
        completions
            .pacing
            .empty(completions.events.load(Ordering::Acquire));
        completions.request(8);
        assert_eq!(
            hands.kept(),
            1,
            "the new registration is polled at the next visit"
        );
    }

    /// A pending operation whose poll panics.
    struct PanicsOnPoll;

    impl Pending for PanicsOnPoll {
        fn poll(&mut self) -> Option<FrameBox> {
            panic!("a poll failed");
        }
    }

    /// A completion whose query panics.
    struct PanicsOnQuery;

    impl Ready for PanicsOnQuery {
        fn is_ready(&mut self) -> bool {
            panic!("a query failed");
        }
    }

    #[test]
    fn a_query_that_panics_loses_its_entry_and_not_the_others() {
        let (completions, _rig) = setup();
        let (before, before_ends) = counted(1);
        let (panicking, panicking_ends) = counted(2);
        completions.at(Instant::now(), tagged(0)).unwrap();
        completions
            .after(Box::new(PanicsOnQuery), panicking)
            .unwrap();
        completions.register(Box::new(PanicsOnPoll)).unwrap();
        completions.at(Instant::now(), tagged(3)).unwrap();
        completions.at(Instant::now(), before).unwrap();
        // The reap does not unwind, and goes on to the entries behind the one that panicked.
        assert_eq!(completions.reap(), 3);
        assert_eq!(poll(&completions), [0, 3, 1]);
        assert_eq!(completions.pending(), 0, "the lost entries left `pending`");
        assert_eq!(
            panicking_ends.load(Ordering::Acquire),
            1,
            "the frame of the entry that panicked was finished, not run"
        );
        assert_eq!(before_ends.load(Ordering::Acquire), 0);
        assert_eq!(completions.waiting.load(Ordering::Acquire), 0);
        // And nothing loops: the entries are gone.
        assert_eq!(completions.reap(), 0);
    }

    #[test]
    fn the_poll_frame_is_pushed_by_a_request_never_by_a_pull_and_a_key_out_is_never_out_twice() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let polls = Arc::new(AtomicUsize::new(0));
        completions
            .register(Box::new(NeverReady(polls.clone())))
            .unwrap();
        // The poll is wanted (a registration) and the frame is home, and every pull, with whatever demand, hands out and
        // pushes nothing: only a request sends the poll frame.
        for demand in [1, 8, u64::MAX] {
            assert_eq!(
                completions.pull(
                    &mut |_| panic!("a key is not handed out by a pull"),
                    &mut |_| true,
                    demand
                ),
                0
            );
            assert_eq!(
                completions.pull(
                    &mut |_| panic!("a key is not handed out by a pull"),
                    &mut |_| false,
                    demand
                ),
                0
            );
        }
        assert_eq!(hands.kept(), 0, "no pull pushed it");
        assert_eq!(polls.load(Ordering::Relaxed), 0, "and none polled");
        completions.request(1);
        assert_eq!(hands.kept(), 1, "a request pushes it");
        // It is out: neither another request nor a pull sends a second.
        completions.request(1);
        completions.pull(
            &mut |_| panic!("a key is not handed out by a pull"),
            &mut |_| false,
            8,
        );
        assert_eq!(hands.kept(), 1);
        assert_eq!(hands.run(), 1);
        assert_eq!(polls.load(Ordering::Relaxed), 1, "it polled once");
    }

    #[test]
    fn a_poll_frame_that_runs_while_a_pull_holds_the_hand_out_leaves_the_pushing_to_a_request() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let done = |tag: u64| {
            let token = Token::default();
            token.done.store(true, Ordering::Release);
            completions.after(Box::new(token), tagged(tag)).unwrap();
        };
        for tag in [1, 2, 3] {
            done(tag);
        }
        assert_eq!(completions.reap(), 3);
        let mut handed = Vec::new();
        completions.pull(
            &mut |frame| {
                handed.push(frame.header().id_hash());
                if handed.len() > 1 {
                    return;
                }
                // The worker that ran the poll frame while this pull holds the hand-out: a request banks demand, and a
                // reap finds one more. Neither can enter the hand-out, so what they leave is the next call's.
                completions.request(8);
                done(4);
                assert_eq!(completions.reap(), 1);
            },
            &mut |_| false,
            1,
        );
        assert_eq!(handed, [1]);
        assert_eq!(
            hands.kept(),
            0,
            "the pull's release pushed nothing: a pull never pushes"
        );
        // The next request serves what waited, within the demand it banked.
        completions.request(1);
        assert_eq!(hands.ids(), [2, 3, 4]);
        assert_eq!(completions.pending(), 0);
    }

    /// A frame that notes the pool's strong count when it ends.
    struct CountsPool {
        pool: Weak<LanePool>,
        seen: Arc<AtomicUsize>,
    }

    impl Frame for CountsPool {
        fn do_finally(frame: TypedFrame<Self>) {
            frame
                .seen
                .store(frame.pool.strong_count(), Ordering::Release);
        }
    }

    /// An operation whose query reports that it was reached, then waits (up to a deadline) for the test to let it go.
    struct Blocks {
        reached: std::sync::mpsc::Sender<()>,
        go: std::sync::mpsc::Receiver<()>,
    }

    impl Ready for Blocks {
        fn is_ready(&mut self) -> bool {
            let _ = self.reached.send(());
            self.go.recv_timeout(Duration::from_secs(10)).is_ok()
        }
    }

    /// A scan emits a frame while it goes on querying later entries (application code), and another worker may run
    /// that frame meanwhile: the scan holds no upgrade of the lane pool at that point.
    #[test]
    fn a_scan_holds_no_lane_pool_while_a_later_entrys_application_code_runs() {
        const UNSEEN: usize = usize::MAX;
        let (completions, rig) = setup();
        let seen = Arc::new(AtomicUsize::new(UNSEEN));
        rig.lane.completed.store(1, Ordering::Release);
        completions
            .after_marker(
                Marker::new(rig.lane.id, LaneId(0), 1),
                FrameBox::new(
                    FrameHeader::new(1),
                    CountsPool {
                        pool: Arc::downgrade(&rig._pool),
                        seen: seen.clone(),
                    },
                ),
            )
            .unwrap();
        let (reached_tx, reached_rx) = std::sync::mpsc::channel();
        let (go_tx, go_rx) = std::sync::mpsc::channel();
        completions
            .after(
                Box::new(Blocks {
                    reached: reached_tx,
                    go: go_rx,
                }),
                tagged(2),
            )
            .unwrap();
        thread::scope(|scope| {
            let scan = scope.spawn(|| completions.reap());
            reached_rx
                .recv_timeout(Duration::from_secs(10))
                .expect("the scan reached the blocking entry");
            // The scan is inside the second entry's query: the first entry's frame was emitted before it.
            completions.pull(
                &mut |frame| DefaultExecutor::new().run(frame),
                &mut |_| false,
                1,
            );
            let ran_with = seen.load(Ordering::Acquire);
            // Moved into this closure, so a failed assertion above drops it and the scan's wait ends at once.
            drop(go_tx);
            scan.join().unwrap();
            assert_ne!(ran_with, UNSEEN, "the emitted frame ran during the scan");
            assert_eq!(ran_with, 1, "only the owner holds the pool");
        });
    }

    /// A panic payload whose `Drop` panics, proving that dropping a caught panic payload is also
    /// guarded.
    struct PanicOnDropPayload {
        drops: Arc<AtomicUsize>,
    }

    impl Drop for PanicOnDropPayload {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::AcqRel);
            panic!("panic payload drop panicked");
        }
    }

    enum FinalizerPanic {
        None,
        Message,
        PayloadDrop(Arc<AtomicUsize>),
    }

    /// A frame that records `execute` and drop order, optionally panicking in its drop.
    struct DropProbeFrame {
        tag: u64,
        executed: Arc<AtomicUsize>,
        finalized: Arc<Mutex<Vec<u64>>>,
        panic_kind: FinalizerPanic,
    }

    impl Frame for DropProbeFrame {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.executed.fetch_add(1, Ordering::AcqRel);
            Ok(())
        }
    }

    impl Drop for DropProbeFrame {
        fn drop(&mut self) {
            self.finalized
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(self.tag);
            match &self.panic_kind {
                FinalizerPanic::None => {}
                FinalizerPanic::Message => panic!("finalizer {} panicked", self.tag),
                FinalizerPanic::PayloadDrop(drops) => {
                    panic::panic_any(PanicOnDropPayload {
                        drops: drops.clone(),
                    });
                }
            }
        }
    }

    fn drop_probe_frame(
        tag: u64,
        executed: &Arc<AtomicUsize>,
        finalized: &Arc<Mutex<Vec<u64>>>,
        panic_kind: FinalizerPanic,
    ) -> FrameBox {
        let mut header = FrameHeader::new(tag);
        header.randomize_hash(tag);
        FrameBox::new(
            header,
            DropProbeFrame {
                tag,
                executed: executed.clone(),
                finalized: finalized.clone(),
                panic_kind,
            },
        )
    }

    /// A `Ready` condition whose `Drop` panics.
    struct PanicsOnReadyDrop {
        ready: bool,
        drops: Arc<AtomicUsize>,
    }

    impl Ready for PanicsOnReadyDrop {
        fn is_ready(&mut self) -> bool {
            self.ready
        }
    }

    impl Drop for PanicsOnReadyDrop {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::AcqRel);
            panic!("ready drop panicked");
        }
    }

    /// A `Wake` condition whose `Drop` panics.
    struct PanicsOnWakeDrop {
        drops: Arc<AtomicUsize>,
    }

    impl Wake for PanicsOnWakeDrop {
        fn is_ready(&self) -> bool {
            true
        }
    }

    impl Drop for PanicsOnWakeDrop {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::AcqRel);
            panic!("wake drop panicked");
        }
    }

    /// A `Pending` operation whose `Drop` panics after yielding its frame.
    struct PanicsOnPendingDrop {
        frame: Option<FrameBox>,
        drops: Arc<AtomicUsize>,
    }

    impl Pending for PanicsOnPendingDrop {
        fn poll(&mut self) -> Option<FrameBox> {
            self.frame.take()
        }
    }

    impl Drop for PanicsOnPendingDrop {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::AcqRel);
            panic!("pending drop panicked");
        }
    }

    /// A panic payload whose `Drop` panics with another panicking-drop payload.
    struct NestedPanicOnDropPayload {
        drops: Arc<AtomicUsize>,
        inner_drops: Arc<AtomicUsize>,
    }

    impl Drop for NestedPanicOnDropPayload {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::AcqRel);
            panic::panic_any(PanicOnDropPayload {
                drops: self.inner_drops.clone(),
            });
        }
    }

    #[test]
    fn dropping_with_panicking_finalizers_still_finalizes_remaining_frames_in_order() {
        let (completions, _rig) = setup();
        let executed = Arc::new(AtomicUsize::new(0));
        let finalized = Arc::new(Mutex::new(Vec::new()));
        let payload_drops = Arc::new(AtomicUsize::new(0));
        let ready_drops = Arc::new(AtomicUsize::new(0));
        let now = Instant::now();

        // Absorbed waiting entries (stay in `poll.lists` after the reap below).
        completions
            .at(
                now + Duration::from_secs(3600),
                drop_probe_frame(
                    1,
                    &executed,
                    &finalized,
                    FinalizerPanic::PayloadDrop(payload_drops.clone()),
                ),
            )
            .unwrap();
        completions
            .after(
                Box::new(PanicsOnReadyDrop {
                    ready: false,
                    drops: ready_drops.clone(),
                }),
                drop_probe_frame(2, &executed, &finalized, FinalizerPanic::None),
            )
            .unwrap();
        completions
            .at(
                now + Duration::from_secs(3600),
                drop_probe_frame(3, &executed, &finalized, FinalizerPanic::Message),
            )
            .unwrap();
        completions
            .at(
                now + Duration::from_secs(3600),
                drop_probe_frame(4, &executed, &finalized, FinalizerPanic::None),
            )
            .unwrap();

        // Ready entries: 10 lands in `out.held`, 11..=13 stay in `out.ready`.
        completions
            .at(
                now - Duration::from_secs(1),
                drop_probe_frame(10, &executed, &finalized, FinalizerPanic::Message),
            )
            .unwrap();
        completions
            .at(
                now - Duration::from_secs(1),
                drop_probe_frame(11, &executed, &finalized, FinalizerPanic::None),
            )
            .unwrap();
        completions
            .at(
                now - Duration::from_secs(1),
                drop_probe_frame(
                    12,
                    &executed,
                    &finalized,
                    FinalizerPanic::PayloadDrop(payload_drops.clone()),
                ),
            )
            .unwrap();
        completions
            .at(
                now - Duration::from_secs(1),
                drop_probe_frame(13, &executed, &finalized, FinalizerPanic::None),
            )
            .unwrap();
        assert_eq!(completions.reap(), 4);
        assert_eq!(
            completions.pull(&mut |_| unreachable!(), &mut |_| true, 1),
            0
        );

        // Unabsorbed entries sitting in `incoming`.
        completions
            .at(
                now + Duration::from_secs(3600),
                drop_probe_frame(5, &executed, &finalized, FinalizerPanic::Message),
            )
            .unwrap();
        completions
            .at(
                now + Duration::from_secs(3600),
                drop_probe_frame(6, &executed, &finalized, FinalizerPanic::None),
            )
            .unwrap();

        drop(completions);

        assert_eq!(executed.load(Ordering::Acquire), 0);
        assert_eq!(
            *finalized.lock().unwrap(),
            [1, 2, 3, 4, 5, 6, 10, 11, 12, 13],
            "every remaining frame finalized in order despite earlier panics"
        );
        assert_eq!(ready_drops.load(Ordering::Acquire), 1);
        assert_eq!(payload_drops.load(Ordering::Acquire), 2);
    }

    #[test]
    fn dropping_during_an_outer_unwind_finalizes_all_frames_without_aborting() {
        let executed = Arc::new(AtomicUsize::new(0));
        let finalized = Arc::new(Mutex::new(Vec::new()));
        let payload_drops = Arc::new(AtomicUsize::new(0));
        let outer = panic::catch_unwind(AssertUnwindSafe(|| {
            let (completions, _rig) = setup();
            let now = Instant::now();

            // Ready entries: 10 in `out.held`, 11 and 12 in `out.ready`.
            completions
                .at(
                    now - Duration::from_secs(1),
                    drop_probe_frame(
                        10,
                        &executed,
                        &finalized,
                        FinalizerPanic::PayloadDrop(payload_drops.clone()),
                    ),
                )
                .unwrap();
            completions
                .at(
                    now - Duration::from_secs(1),
                    drop_probe_frame(11, &executed, &finalized, FinalizerPanic::Message),
                )
                .unwrap();
            completions
                .at(
                    now - Duration::from_secs(1),
                    drop_probe_frame(12, &executed, &finalized, FinalizerPanic::None),
                )
                .unwrap();
            assert_eq!(completions.reap(), 3);
            assert_eq!(
                completions.pull(&mut |_| unreachable!(), &mut |_| true, 1),
                0
            );

            // Waiting entries in `ends`.
            completions
                .at(
                    now + Duration::from_secs(3600),
                    drop_probe_frame(
                        1,
                        &executed,
                        &finalized,
                        FinalizerPanic::PayloadDrop(payload_drops.clone()),
                    ),
                )
                .unwrap();
            completions
                .at(
                    now + Duration::from_secs(3600),
                    drop_probe_frame(2, &executed, &finalized, FinalizerPanic::Message),
                )
                .unwrap();
            completions
                .at(
                    now + Duration::from_secs(3600),
                    drop_probe_frame(3, &executed, &finalized, FinalizerPanic::None),
                )
                .unwrap();

            panic!("outer unwind");
        }));

        let err = outer.expect_err("outer panic should propagate");
        assert_eq!(err.downcast_ref::<&str>(), Some(&"outer unwind"));
        assert_eq!(executed.load(Ordering::Acquire), 0);
        assert_eq!(
            *finalized.lock().unwrap(),
            [1, 2, 3, 10, 11, 12],
            "all frames finalized during unwind without aborting"
        );
        assert_eq!(payload_drops.load(Ordering::Acquire), 2);
    }

    #[test]
    fn a_panicking_late_finalizer_still_cancels_remaining_late_entries_and_clears_pending() {
        let (completions, _rig) = setup();
        let executed = Arc::new(AtomicUsize::new(0));
        let finalized = Arc::new(Mutex::new(Vec::new()));
        let payload_drops = Arc::new(AtomicUsize::new(0));

        completions.complete();
        queue_behind_the_marker(
            &completions,
            drop_probe_frame(
                1,
                &executed,
                &finalized,
                FinalizerPanic::PayloadDrop(payload_drops.clone()),
            ),
        );
        queue_behind_the_marker(
            &completions,
            drop_probe_frame(2, &executed, &finalized, FinalizerPanic::Message),
        );
        queue_behind_the_marker(
            &completions,
            drop_probe_frame(3, &executed, &finalized, FinalizerPanic::None),
        );
        assert_eq!(completions.pending(), 3);

        assert_eq!(completions.reap(), 0);
        assert_eq!(executed.load(Ordering::Acquire), 0);
        assert_eq!(*finalized.lock().unwrap(), [1, 2, 3]);
        assert_eq!(payload_drops.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 0);
        assert_eq!(completions.waiting.load(Ordering::Acquire), 0);
    }

    #[test]
    fn complete_with_pending_and_late_entries_cancels_via_do_finally_without_execute() {
        let (completions, _rig) = setup();
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());
        let executed = Arc::new(AtomicUsize::new(0));
        let finalized = Arc::new(Mutex::new(Vec::new()));
        let now = Instant::now();

        // Entry 1: ready and reaped into `out.ready`.
        completions
            .at(
                now - Duration::from_secs(1),
                drop_probe_frame(1, &executed, &finalized, FinalizerPanic::None),
            )
            .unwrap();
        // Entry 2: condition never arrives; absorbed into `poll.lists`.
        completions
            .after(
                Box::new(Token::default()),
                drop_probe_frame(2, &executed, &finalized, FinalizerPanic::None),
            )
            .unwrap();
        assert_eq!(completions.reap(), 1);
        // Entry 3: still in `incoming` ahead of the `Closed` marker.
        completions
            .at(
                now + Duration::from_secs(3600),
                drop_probe_frame(3, &executed, &finalized, FinalizerPanic::None),
            )
            .unwrap();
        assert_eq!(completions.pending(), 3);

        completions.complete();
        assert!(completions.is_complete());
        // A completed source pushes no poll frame and cancels nothing on `request`.
        completions.request(8);
        assert_eq!(hands.kept(), 0);
        assert!(finalized.lock().unwrap().is_empty());
        assert_eq!(completions.pending(), 3);

        // Entry 4 behind the `Closed` marker: canceled by `reap` and given up without a lifecycle method.
        queue_behind_the_marker(
            &completions,
            drop_probe_frame(4, &executed, &finalized, FinalizerPanic::None),
        );
        assert_eq!(completions.reap(), 0);
        assert_eq!(*finalized.lock().unwrap(), [4]);
        assert_eq!(completions.pending(), 3);

        // Entry 5 behind the `Closed` marker with no further poll, plus entries 1..=3 still pending:
        // dropping the last reference gives them all up without a lifecycle method.
        queue_behind_the_marker(
            &completions,
            drop_probe_frame(5, &executed, &finalized, FinalizerPanic::None),
        );
        drop(completions);

        assert_eq!(executed.load(Ordering::Acquire), 0);
        assert_eq!(*finalized.lock().unwrap(), [4, 5, 2, 3, 1]);
    }

    #[test]
    fn a_panicking_ready_or_pending_drop_in_reap_still_emits_frame_and_clears_waiting() {
        let (completions, _rig) = setup();
        let ready_drops = Arc::new(AtomicUsize::new(0));
        let wake_drops = Arc::new(AtomicUsize::new(0));
        let pending_drops = Arc::new(AtomicUsize::new(0));
        let now = Instant::now();
        let future = now + Duration::from_secs(3600);

        // Completed `Ready` whose `Drop` panics.
        completions
            .after(
                Box::new(PanicsOnReadyDrop {
                    ready: true,
                    drops: ready_drops.clone(),
                }),
                tagged(1),
            )
            .unwrap();
        // Kill-switch-canceled `Ready` whose `Drop` panics.
        let kill = Arc::new(AtomicBool::new(true));
        completions
            .after(
                Box::new(PanicsOnReadyDrop {
                    ready: false,
                    drops: ready_drops.clone(),
                }),
                FrameBox::new(FrameHeader::with_kill_switch(2, Some(kill)), Tagged),
            )
            .unwrap();
        // Completed `Wake` whose `Drop` panics.
        completions
            .after_wake(
                Arc::new(PanicsOnWakeDrop {
                    drops: wake_drops.clone(),
                }),
                tagged(3),
            )
            .unwrap();
        // Completed `Pending` whose `Drop` panics after yielding its continuation frame.
        completions
            .register(Box::new(PanicsOnPendingDrop {
                frame: Some(tagged(4)),
                drops: pending_drops.clone(),
            }))
            .unwrap();
        // Trailing due timer and future timer prove the scan finished and refreshed `next_at`/`blind`.
        completions
            .at(now - Duration::from_secs(1), tagged(5))
            .unwrap();
        completions.at(future, tagged(6)).unwrap();

        assert_eq!(completions.reap(), 5);
        assert_eq!(ready_drops.load(Ordering::Acquire), 2);
        assert_eq!(wake_drops.load(Ordering::Acquire), 1);
        assert_eq!(pending_drops.load(Ordering::Acquire), 1);
        assert_eq!(completions.waiting.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 6);
        assert!(!completions.blind.load(Ordering::Relaxed));
        assert_eq!(
            completions.next_at.load(Ordering::Relaxed),
            completions.nanos(future)
        );

        let mut emitted = Vec::new();
        let mut alive = Vec::new();
        completions.pull(
            &mut |frame| {
                emitted.push(frame.header().id_hash());
                alive.push(frame.header().is_alive());
                DefaultExecutor::new().run(frame);
            },
            &mut |_| false,
            u64::MAX,
        );
        assert_eq!(emitted, [1, 2, 3, 4, 5]);
        assert_eq!(alive, [true, false, true, true, true]);
        assert_eq!(completions.pending(), 1);
    }

    #[test]
    fn a_panicking_secondary_payload_drop_is_contained_without_unwinding() {
        let drops = Arc::new(AtomicUsize::new(0));
        let inner_drops = Arc::new(AtomicUsize::new(0));
        log_and_drop_panic(
            "secondary payload test",
            Box::new(NestedPanicOnDropPayload {
                drops: drops.clone(),
                inner_drops: inner_drops.clone(),
            }),
        );
        assert_eq!(drops.load(Ordering::Acquire), 1);
        assert_eq!(inner_drops.load(Ordering::Acquire), 0);
    }

    #[test]
    fn two_completions_sources_spread_poll_frame_routing_hashes() {
        const PUSHES: usize = 8;
        let a = Completions::without_lanes();
        let b = Completions::without_lanes();
        let mut key_a = PollFrame::new(Arc::downgrade(&a));
        let mut key_b = PollFrame::new(Arc::downgrade(&b));

        assert_ne!(
            key_a.header().id_hash(),
            key_b.header().id_hash(),
            "distinct Completions sources must not share a key-frame id hash"
        );
        let (mut seq_a, mut seq_b) = (Vec::with_capacity(PUSHES), Vec::with_capacity(PUSHES));
        for _ in 0..PUSHES {
            PollFrame::arm(&mut key_a);
            PollFrame::arm(&mut key_b);
            seq_a.push(key_a.header().routing_hash());
            seq_b.push(key_b.header().routing_hash());
        }
        assert!(!key_a.header().is_ordered(), "poll frame must be unordered");
        assert!(!key_b.header().is_ordered(), "poll frame must be unordered");
        for k in 0..PUSHES {
            assert_ne!(
                seq_a[k], seq_b[k],
                "two Completions sources collided on push {k}"
            );
        }
        for k in 1..PUSHES {
            assert_ne!(seq_a[k - 1], seq_a[k], "source A must advance routing hash");
            assert_ne!(seq_b[k - 1], seq_b[k], "source B must advance routing hash");
        }
        let first_xor = seq_a[0] ^ seq_b[0];
        assert!(
            (1..PUSHES).any(|k| (seq_a[k] ^ seq_b[k]) != first_xor),
            "routing hashes across sources must not differ only by a constant XOR"
        );
    }

    fn reset_reap_counters(completions: &Completions) {
        completions.reap_polled_visits.store(0, Ordering::Relaxed);
        completions.reap_timer_peeks.store(0, Ordering::Relaxed);
        completions.reap_timer_pops.store(0, Ordering::Relaxed);
        completions.reap_retired_checks.store(0, Ordering::Relaxed);
        completions.reap_killable_visits.store(0, Ordering::Relaxed);
    }

    #[test]
    fn completing_many_unchained_entries_in_one_reap_visits_each_entry_once_in_order() {
        const PAIRS: usize = 256;
        let completions = bare();
        let mut unready = Vec::with_capacity(PAIRS);
        for i in 0..PAIRS {
            let hold = Token::default();
            let ready = Token::default();
            ready.done.store(true, Ordering::Release);
            completions
                .after(Box::new(hold.clone()), tagged((i * 2) as u64))
                .unwrap();
            completions
                .after(Box::new(ready), tagged((i * 2 + 1) as u64))
                .unwrap();
            unready.push(hold);
        }

        reset_reap_counters(&completions);
        let first_wave = poll(&completions);
        let expected_first: Vec<u64> = (0..PAIRS).map(|i| (i * 2 + 1) as u64).collect();
        assert_eq!(first_wave, expected_first);
        assert_eq!(
            completions.reap_polled_visits.load(Ordering::Relaxed),
            PAIRS * 2,
            "one visit per active polled entry with O(1) intrusive unlinks"
        );
        assert_eq!(completions.pending(), PAIRS);

        for token in &unready {
            token.done.store(true, Ordering::Release);
        }
        reset_reap_counters(&completions);
        let second_wave = poll(&completions);
        let expected_second: Vec<u64> = (0..PAIRS).map(|i| (i * 2) as u64).collect();
        assert_eq!(second_wave, expected_second);
        assert_eq!(
            completions.reap_polled_visits.load(Ordering::Relaxed),
            PAIRS
        );
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn reap_pops_only_due_timers_without_examining_future_plain_timers() {
        const FUTURE: usize = 1_000;
        let completions = bare();
        let now = Instant::now();
        let earliest_future = now + Duration::from_secs(3600);
        // Register 1,000 future plain timers in reverse deadline order.
        for i in (0..FUTURE).rev() {
            completions
                .at(
                    earliest_future + Duration::from_millis(i as u64),
                    tagged(1_000 + i as u64),
                )
                .unwrap();
        }

        // First reap absorbs all 1,000 timers and stops on the single earliest peek.
        reset_reap_counters(&completions);
        assert_eq!(completions.reap(), 0);
        assert_eq!(completions.reap_timer_peeks.load(Ordering::Relaxed), 1);
        assert_eq!(completions.reap_timer_pops.load(Ordering::Relaxed), 0);
        assert_eq!(completions.reap_killable_visits.load(Ordering::Relaxed), 0);
        assert_eq!(completions.reap_polled_visits.load(Ordering::Relaxed), 0);
        assert_eq!(
            completions.next_at.load(Ordering::Relaxed),
            completions.nanos(earliest_future)
        );
        assert!(!completions.blind.load(Ordering::Relaxed));

        // Add one due timer and reap: only the 1 due timer pops; the 1,000 future timers are
        // untouched (2 peeks total: 1 due + 1 stop at earliest future timer).
        completions
            .at(now - Duration::from_millis(1), tagged(42))
            .unwrap();
        reset_reap_counters(&completions);
        assert_eq!(poll(&completions), [42]);
        assert_eq!(completions.reap_timer_pops.load(Ordering::Relaxed), 1);
        assert_eq!(completions.reap_timer_peeks.load(Ordering::Relaxed), 2);
        assert_eq!(completions.reap_killable_visits.load(Ordering::Relaxed), 0);
        assert_eq!(completions.reap_polled_visits.load(Ordering::Relaxed), 0);
        assert_eq!(completions.pending(), FUTURE);
        assert_eq!(
            completions.next_at.load(Ordering::Relaxed),
            completions.nanos(earliest_future)
        );
    }

    #[test]
    fn reap_settles_arrived_claimed_retirement_in_constant_work_without_scanning_unarrived() {
        const TOTAL: usize = 1_000;
        let completions = bare();
        let cells: Vec<Arc<RetireCell>> = (0..TOTAL).map(|_| Arc::new(RetireCell::new())).collect();
        for (i, cell) in cells.iter().enumerate() {
            completions
                .after_retired(cell.clone(), tagged(i as u64))
                .unwrap();
        }

        // Absorb all 1,000 unarrived cells: zero polled visits, zero killable visits, not blind.
        reset_reap_counters(&completions);
        assert_eq!(completions.reap(), 0);
        assert_eq!(completions.reap_retired_checks.load(Ordering::Relaxed), 0);
        assert_eq!(completions.reap_polled_visits.load(Ordering::Relaxed), 0);
        assert_eq!(completions.reap_killable_visits.load(Ordering::Relaxed), 0);
        assert!(!completions.blind.load(Ordering::Relaxed));

        // Arrive one cell in the middle: reap checks and settles only that 1 cell.
        cells[500].arrive(0);
        reset_reap_counters(&completions);
        assert_eq!(poll(&completions), [500]);
        assert_eq!(completions.reap_retired_checks.load(Ordering::Relaxed), 1);
        assert_eq!(completions.reap_polled_visits.load(Ordering::Relaxed), 0);
        assert_eq!(completions.reap_killable_visits.load(Ordering::Relaxed), 0);
        assert_eq!(completions.pending(), TOTAL - 1);

        // Arrive all remaining cells before drop so none leak.
        for (i, cell) in cells.iter().enumerate() {
            if i != 500 {
                cell.arrive(0);
            }
        }
        assert_eq!(completions.reap(), TOTAL - 1);
    }

    #[test]
    fn a_killed_watched_retirement_ends_at_the_next_reap_and_releases_its_chain() {
        let completions = bare();
        let ran = Arc::new(Mutex::new(Vec::new()));
        let kill = Arc::new(AtomicBool::new(false));
        let cell_head = Arc::new(RetireCell::new());
        let cell_tail = Arc::new(RetireCell::new());
        cell_tail.arrive(0);

        completions
            .after_retired(cell_head.clone(), linked_killable(7, 1, &ran, &kill))
            .unwrap();
        completions
            .after_retired(cell_tail.clone(), linked(7, 2, &ran))
            .unwrap();
        poll_ending(&completions);
        assert!(ran.lock().unwrap().is_empty());

        kill.store(true, Ordering::Release);
        poll_ending(&completions);
        assert_eq!(
            *ran.lock().unwrap(),
            [1, 2],
            "killed watched retirement ends and promotes already-arrived chain successor in one scan"
        );
        assert_eq!(completions.pending(), 0);

        // Reusing `cell_head` after cancellation works because `unwatch` cleared its slot.
        completions
            .after_retired(cell_head.clone(), tagged(99))
            .unwrap();
        assert_eq!(completions.reap(), 0);
        cell_head.arrive(0);
        assert_eq!(poll(&completions), [99]);
    }

    #[test]
    fn reap_preserves_cross_kind_registration_order_across_timers_retirements_and_polled() {
        let completions = bare();
        let now = Instant::now();
        let r2 = Token::default();
        let r5 = Token::default();
        let c3 = Arc::new(RetireCell::new());
        let c6 = Arc::new(RetireCell::new());

        completions
            .at(now - Duration::from_millis(5), tagged(1))
            .unwrap();
        completions.after(Box::new(r2.clone()), tagged(2)).unwrap();
        completions.after_retired(c3.clone(), tagged(3)).unwrap();
        // Earlier deadline than timer 1, but registered after 1..=3.
        completions
            .at(now - Duration::from_millis(50), tagged(4))
            .unwrap();
        completions.after(Box::new(r5.clone()), tagged(5)).unwrap();
        completions.after_retired(c6.clone(), tagged(6)).unwrap();

        r2.done.store(true, Ordering::Release);
        r5.done.store(true, Ordering::Release);
        c3.arrive(0);
        c6.arrive(0);
        assert_eq!(poll(&completions), [1, 2, 3, 4, 5, 6]);
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn duplicate_retirement_cell_on_same_source_emits_both_frames_in_order() {
        let completions = bare();
        let cell = Arc::new(RetireCell::new());
        completions.after_retired(cell.clone(), tagged(1)).unwrap();
        completions.after_retired(cell.clone(), tagged(2)).unwrap();
        assert_eq!(completions.reap(), 0);
        cell.arrive(0);
        assert_eq!(poll(&completions), [1, 2]);
        assert_eq!(completions.pending(), 0);
    }

    /// Frame that records exact `execute` and `do_finally` call counts for timer lifecycle tests.
    struct TimerProbe {
        executes: Arc<AtomicUsize>,
        finals: Arc<AtomicUsize>,
    }

    impl TimerProbe {
        fn pair(id: u64) -> (FrameBox, Arc<AtomicUsize>, Arc<AtomicUsize>) {
            let executes = Arc::new(AtomicUsize::new(0));
            let finals = Arc::new(AtomicUsize::new(0));
            let frame = FrameBox::new(
                FrameHeader::new(id),
                Self {
                    executes: executes.clone(),
                    finals: finals.clone(),
                },
            );
            (frame, executes, finals)
        }
    }

    impl Frame for TimerProbe {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.executes.fetch_add(1, Ordering::AcqRel);
            Ok(())
        }
    }

    impl Drop for TimerProbe {
        fn drop(&mut self) {
            self.finals.fetch_add(1, Ordering::AcqRel);
        }
    }

    /// Reaps once, pulls all ready frames, and runs each through an executor.
    fn reap_and_run(completions: &Completions) -> Vec<u64> {
        completions.reap();
        let mut ids = Vec::new();
        completions.pull(
            &mut |frame| {
                ids.push(frame.header().id_hash());
                DefaultExecutor::new().run(frame);
            },
            &mut |_| false,
            u64::MAX,
        );
        ids
    }

    #[cfg(feature = "testing")]
    #[test]
    fn step_clock_drives_timers_deterministically_and_measures_lateness() {
        let clock = StepClock::new();
        let completions = Completions::with_step_clock(None, clock.clone());
        let t0 = completions.now();

        let (f1, exec1, fin1) = TimerProbe::pair(1);
        let (f2, exec2, fin2) = TimerProbe::pair(2);
        let (f3, exec3, fin3) = TimerProbe::pair(3);

        // Register out of deadline order: 10ms, 30ms, 20ms.
        completions.at(t0 + Duration::from_millis(10), f1).unwrap();
        completions.at(t0 + Duration::from_millis(30), f2).unwrap();
        completions.at(t0 + Duration::from_millis(20), f3).unwrap();

        // Absorb into timer_heap; nothing fires at t0.
        assert!(reap_and_run(&completions).is_empty());
        assert_eq!(completions.pending(), 3);
        completions
            .pacing
            .polling(completions.events.load(Ordering::Acquire));
        assert!(!completions.poll_due(), "no timer due at t0");

        // Advance to 9ms: still before first deadline.
        clock.advance_by(Duration::from_millis(9));
        assert!(!completions.poll_due(), "no timer due at 9ms");
        assert!(reap_and_run(&completions).is_empty());
        assert_eq!(exec1.load(Ordering::Acquire), 0);

        // Advance to 10ms: first timer fires with 0 us lateness.
        clock.advance_by(Duration::from_millis(1));
        assert!(completions.poll_due(), "10ms timer is now due");
        assert_eq!(reap_and_run(&completions), [1]);
        assert_eq!(exec1.load(Ordering::Acquire), 1);
        assert_eq!(fin1.load(Ordering::Acquire), 1);
        assert_eq!(completions.lateness_us().2, 0);
        assert_eq!(completions.pending(), 2);

        // Advance to 22ms (2ms overshoot past 20ms): timer 3 fires with 2_000 us lateness.
        clock.advance_to(22_000_000);
        assert!(completions.poll_due(), "20ms timer is now due");
        assert_eq!(reap_and_run(&completions), [3]);
        assert_eq!(exec3.load(Ordering::Acquire), 1);
        assert_eq!(fin3.load(Ordering::Acquire), 1);
        assert_eq!(completions.lateness_us().2, 2_000);
        assert_eq!(completions.pending(), 1);

        // Advance to 30ms: timer 2 fires.
        clock.advance_to(30_000_000);
        assert!(completions.poll_due(), "30ms timer is now due");
        assert_eq!(reap_and_run(&completions), [2]);
        assert_eq!(exec2.load(Ordering::Acquire), 1);
        assert_eq!(fin2.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 0);
    }

    #[cfg(feature = "testing")]
    #[test]
    fn step_clock_canceling_timer_updates_next_at_and_prevents_fire() {
        let clock = StepClock::new();
        let completions = Completions::with_step_clock(None, clock.clone());
        let t0 = completions.now();

        let (f1, exec1, fin1) = TimerProbe::pair(1);
        let (f2, exec2, fin2) = TimerProbe::pair(2);

        let h1 = completions.at(t0 + Duration::from_millis(10), f1).unwrap();
        let _h2 = completions.at(t0 + Duration::from_millis(50), f2).unwrap();

        // Absorb into timer_heap.
        assert_eq!(completions.reap(), 0);
        completions
            .pacing
            .polling(completions.events.load(Ordering::Acquire));

        // Cancel the earlier timer; next reap removes it and advances next_at to 50ms.
        assert!(h1.cancel());
        assert!(!h1.cancel(), "second cancel must return false");
        assert!(completions.poll_due(), "cancel bumps events so poll wakes");
        assert_eq!(completions.reap(), 0);
        assert_eq!(exec1.load(Ordering::Acquire), 0);
        assert_eq!(fin1.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 1);

        completions
            .pacing
            .polling(completions.events.load(Ordering::Acquire));
        clock.advance_to(10_000_000);
        assert!(
            !completions.poll_due(),
            "canceled 10ms timer must not wake poll"
        );
        assert!(reap_and_run(&completions).is_empty());

        clock.advance_to(50_000_000);
        assert!(completions.poll_due(), "remaining 50ms timer is due");
        assert_eq!(reap_and_run(&completions), [2]);
        assert_eq!(exec2.load(Ordering::Acquire), 1);
        assert_eq!(fin2.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 0);
    }

    #[cfg(feature = "testing")]
    #[test]
    fn step_clock_cancel_after_fire_returns_false() {
        let clock = StepClock::new();
        let completions = Completions::with_step_clock(None, clock.clone());
        let t0 = completions.now();

        let (frame, executes, finals) = TimerProbe::pair(11);
        let handle = completions
            .at(t0 + Duration::from_millis(10), frame)
            .unwrap();

        clock.advance_by(Duration::from_millis(10));
        assert_eq!(reap_and_run(&completions), [11]);
        assert_eq!(executes.load(Ordering::Acquire), 1);
        assert_eq!(finals.load(Ordering::Acquire), 1);
        assert!(!handle.cancel(), "canceling a fired timer returns false");
        assert_eq!(executes.load(Ordering::Acquire), 1);
        assert_eq!(finals.load(Ordering::Acquire), 1);
    }

    #[cfg(feature = "testing")]
    #[test]
    fn step_clock_drives_poll_frame_backoff_and_wakeup() {
        let clock = StepClock::new();
        let completions = Completions::with_step_clock(None, clock.clone());
        let hands = Arc::new(Hands::default());
        completions.clone().add_downstream(hands.clone());

        // Move the stepped clock far ahead of wall time so a wall-clock backoff
        // would immediately look expired against `completions.now()`.
        clock.advance_by(Duration::from_secs(3600));

        let polls = Arc::new(AtomicUsize::new(0));
        completions
            .register(Box::new(NeverReady(polls.clone())))
            .unwrap();

        completions.request(8);
        assert_eq!(hands.run(), 1, "initial registration schedules poll frame");
        assert_eq!(polls.load(Ordering::Acquire), 1);
        assert!(
            !completions.poll_due(),
            "empty PollFrame must back off against StepClock, not wall clock"
        );
        completions.request(8);
        assert_eq!(
            hands.kept(),
            0,
            "no poll frame is pushed while inside the backoff window"
        );

        // Just before BASE_WINDOW: still backed off.
        clock.advance_by(KeyPacing::BASE_WINDOW - Duration::from_nanos(1));
        assert!(
            !completions.poll_due(),
            "poll stays backed off 1 ns before BASE_WINDOW"
        );

        // Reaching BASE_WINDOW wakes the poll.
        clock.advance_by(Duration::from_nanos(1));
        assert!(
            completions.poll_due(),
            "poll becomes due once StepClock reaches BASE_WINDOW"
        );
        completions.request(8);
        assert_eq!(hands.run(), 1, "poll frame runs once backoff expires");
        assert_eq!(polls.load(Ordering::Acquire), 2);
        assert!(
            !completions.poll_due(),
            "second empty PollFrame opens the next backoff window"
        );

        // Second consecutive empty poll doubles the window to 2 * BASE_WINDOW.
        clock.advance_by(KeyPacing::BASE_WINDOW);
        assert!(
            !completions.poll_due(),
            "second empty poll stays backed off at BASE_WINDOW"
        );
        clock.advance_by(KeyPacing::BASE_WINDOW);
        assert!(
            completions.poll_due(),
            "second empty poll wakes once StepClock reaches 2 * BASE_WINDOW"
        );
    }

    #[test]
    fn timer_handle_cancel_before_deadline_removes_from_heap_and_finalizes_once() {
        let completions = bare();
        let (frame, executes, finals) = TimerProbe::pair(1);
        let handle = completions
            .at(completions.now() + Duration::from_secs(3600), frame)
            .unwrap();

        // Absorb into timer_heap first.
        assert_eq!(completions.reap(), 0);
        assert_eq!(completions.pending(), 1);
        completions
            .pacing
            .polling(completions.events.load(Ordering::Acquire));

        assert!(handle.cancel());
        assert!(!handle.cancel(), "second cancel must return false");
        assert!(completions.poll_due(), "cancel bumps events");

        // Next reap removes the 1-hour timer immediately and runs do_finally once.
        assert_eq!(completions.reap(), 0);
        assert_eq!(executes.load(Ordering::Acquire), 0);
        assert_eq!(finals.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 0);
        assert_eq!(completions.waiting.load(Ordering::Acquire), 0);
        assert_eq!(completions.next_at.load(Ordering::Relaxed), u64::MAX);
    }

    #[test]
    fn timer_handle_cancel_while_in_incoming_finalizes_once() {
        let completions = bare();
        let (frame, executes, finals) = TimerProbe::pair(2);
        let handle = completions
            .at(completions.now() + Duration::from_secs(3600), frame)
            .unwrap();

        // Cancel before any reap drains `incoming`.
        assert!(handle.cancel());
        assert!(!handle.cancel());

        assert_eq!(completions.reap(), 0);
        assert_eq!(executes.load(Ordering::Acquire), 0);
        assert_eq!(finals.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 0);
        assert_eq!(completions.waiting.load(Ordering::Acquire), 0);
    }

    #[test]
    fn dropping_timer_handle_leaves_timer_armed() {
        let completions = bare();
        let (frame, executes, finals) = TimerProbe::pair(3);
        let handle = completions.at(completions.now(), frame).unwrap();
        drop(handle);

        assert_eq!(reap_and_run(&completions), [3]);
        assert_eq!(executes.load(Ordering::Acquire), 1);
        assert_eq!(finals.load(Ordering::Acquire), 1);
        assert_eq!(completions.pending(), 0);
    }

    #[test]
    fn timer_handle_cancel_after_complete_or_drop_returns_false() {
        let completions = bare();
        let (frame, executes, finals) = TimerProbe::pair(4);
        let handle = completions
            .at(completions.now() + Duration::from_secs(3600), frame)
            .unwrap();

        completions.complete();
        assert!(
            !handle.cancel(),
            "cancel after complete() must return false with no side effects"
        );
        assert_eq!(finals.load(Ordering::Acquire), 0);

        drop(completions);
        assert_eq!(executes.load(Ordering::Acquire), 0);
        assert_eq!(finals.load(Ordering::Acquire), 1);
        assert!(
            !handle.cancel(),
            "cancel after Completions drop must return false"
        );
        assert_eq!(finals.load(Ordering::Acquire), 1);
    }

    #[test]
    fn timer_handle_cancel_racing_complete_and_reap_finalizes_exactly_once() {
        const ROUNDS: usize = 32;
        const TIMERS_PER_ROUND: usize = 64;

        for round in 0..ROUNDS {
            let completions = bare();
            let now = completions.now();
            let mut handles = Vec::with_capacity(TIMERS_PER_ROUND);
            let mut probes = Vec::with_capacity(TIMERS_PER_ROUND);

            for i in 0..TIMERS_PER_ROUND {
                let (frame, executes, finals) = TimerProbe::pair(i as u64);
                let deadline = if (i + round) % 2 == 0 {
                    now
                } else {
                    now + Duration::from_secs(3600)
                };
                handles.push(completions.at(deadline, frame).unwrap());
                probes.push((executes, finals));
            }

            let canceled = Arc::new(
                (0..TIMERS_PER_ROUND)
                    .map(|_| AtomicBool::new(false))
                    .collect::<Vec<_>>(),
            );
            let go = AtomicBool::new(false);
            let stop = AtomicBool::new(false);
            let deadline_guard = Instant::now() + Duration::from_secs(10);

            struct StopOnDrop<'a>(&'a AtomicBool);
            impl Drop for StopOnDrop<'_> {
                fn drop(&mut self) {
                    self.0.store(true, Ordering::Release);
                }
            }

            thread::scope(|scope| {
                let _stop_guard = StopOnDrop(&stop);

                let canceler = scope.spawn(|| {
                    while !go.load(Ordering::Acquire) {
                        assert!(Instant::now() < deadline_guard, "canceler gate timed out");
                        thread::yield_now();
                    }
                    for (i, handle) in handles.iter().enumerate() {
                        if handle.cancel() {
                            canceled[i].store(true, Ordering::Release);
                        }
                    }
                });

                let reaper = scope.spawn(|| {
                    while !go.load(Ordering::Acquire) {
                        assert!(Instant::now() < deadline_guard, "reaper gate timed out");
                        thread::yield_now();
                    }
                    for _ in 0..8 {
                        if stop.load(Ordering::Acquire) {
                            break;
                        }
                        let _ = reap_and_run(&completions);
                    }
                });

                let completer = scope.spawn(|| {
                    while !go.load(Ordering::Acquire) {
                        assert!(Instant::now() < deadline_guard, "completer gate timed out");
                        thread::yield_now();
                    }
                    if round % 2 == 1 {
                        completions.complete();
                    }
                });

                go.store(true, Ordering::Release);
                canceler.join().unwrap();
                reaper.join().unwrap();
                completer.join().unwrap();
            });

            // Drain any remaining ready frames, then drop to finalize any un-fired timers.
            let _ = reap_and_run(&completions);
            drop(completions);

            for (i, (executes, finals)) in probes.iter().enumerate() {
                let exec = executes.load(Ordering::Acquire);
                let fin = finals.load(Ordering::Acquire);
                assert_eq!(
                    fin, 1,
                    "round {round} timer {i}: do_finally must run exactly once"
                );
                assert!(
                    exec <= 1,
                    "round {round} timer {i}: execute must run at most once"
                );
                if canceled[i].load(Ordering::Acquire) {
                    assert_eq!(
                        exec, 0,
                        "round {round} timer {i}: canceled timer must never execute"
                    );
                }
            }
        }
    }
}
