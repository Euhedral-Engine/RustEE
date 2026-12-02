//! A dead-letter queue: a source that runs a handler, on a lattice worker, on alive frames a
//! component could not deliver.
//!
//! A component that holds frames it can no longer hand on (its owner dropped, or completed, with
//! frames still held) must not finalize them on the thread that happens to drop it. It sends them to
//! a [`DeadLetterHandle`] instead. The [`DeadLetterQueue`] behind the handle is a
//! [`LatticeSource`]: a worker's `request` or `pull` takes the sent frames, wraps each in a pooled
//! frame and hands it on, and the worker that runs the wrapper runs the handler on the inner frame.
//!
//! Who owns a dead-lettered frame:
//!
//! - after [`send`](DeadLetterHandle::send): the queue, until a worker takes it;
//! - inside a wrapper dispatched by the lattice: the wrapper, until its `execute` moves the frame
//!   into the handler;
//! - inside the handler: the handler, which re-offers the frame to a sink or drops it.
//!
//! The queue never calls `execute`, `do_finally`, `do_finally_with_error` or `recycle` on a
//! dead-lettered frame. Every path that does not reach the handler (a dead frame at `send`, a closed
//! queue, a queued frame at completion or drop, a wrapper dispatched dead, a panicking handler)
//! drops the frame plainly.

use crate::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use crate::generics::{DownstreamSlot, LatticeReceiver, LatticeSource, SourceCell, SourceGuard};
use crate::impls::{FrameFactory, FrameManager, Recycler};
use euhedral_data_structures::queues::queue_utils::MAX_SIZE;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use std::error::Error;
use std::fmt;
use std::sync::atomic::{AtomicBool, Ordering, fence};
use std::sync::{Arc, Weak};

type Handler = Arc<dyn Fn(FrameBox, DeadLetterReason) + Send + Sync>;

/// Why a frame was dead-lettered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DeadLetterReason {
    /// The component that held the frame was dropped.
    SourceDropped,
    /// The component that held the frame completed with the frame still held.
    SourceCompleted,
    /// A query the frame was waiting on panicked.
    QueryPanicked,
}

/// The settings of a [`DeadLetterQueue`].
///
/// The defaults suit a queue that sees few dead letters; raise the chunk size for a source whose
/// owners drop with many frames held, and the pool capacity for a handler that is slow enough for
/// many wrappers to be in flight at once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct DeadLetterSettings {
    /// Slots in each chunk of the unbounded queue senders offer to, rounded up to a power of two.
    /// From [`MIN_CHUNK_SIZE`](Self::MIN_CHUNK_SIZE) to [`MAX_CHUNK_SIZE`](Self::MAX_CHUNK_SIZE).
    pub chunk_size: usize,
    /// Wrappers the pool keeps for reuse, rounded up to a power of two; a wrapper returned to a full
    /// pool is dropped. From 1 to [`MAX_POOL_CAPACITY`](Self::MAX_POOL_CAPACITY).
    pub pool_capacity: usize,
}

impl DeadLetterSettings {
    /// The default of [`chunk_size`](Self::chunk_size).
    pub const DEFAULT_CHUNK_SIZE: usize = 1024;
    /// The default of [`pool_capacity`](Self::pool_capacity).
    pub const DEFAULT_POOL_CAPACITY: usize = 1024;
    /// The smallest [`chunk_size`](Self::chunk_size).
    pub const MIN_CHUNK_SIZE: usize = 2;
    /// The largest [`chunk_size`](Self::chunk_size): the largest ring a queue allocates.
    pub const MAX_CHUNK_SIZE: usize = MAX_SIZE as usize;
    /// The largest [`pool_capacity`](Self::pool_capacity): the largest value whose power-of-two ring
    /// a pool can hold.
    pub const MAX_POOL_CAPACITY: usize = (MAX_SIZE / 2) as usize;

    fn validate(&self) -> Result<(), DeadLetterSettingsError> {
        if !(Self::MIN_CHUNK_SIZE..=Self::MAX_CHUNK_SIZE).contains(&self.chunk_size) {
            return Err(DeadLetterSettingsError::ChunkSize(self.chunk_size));
        }
        Ok(())
    }
}

impl Default for DeadLetterSettings {
    fn default() -> Self {
        Self {
            chunk_size: Self::DEFAULT_CHUNK_SIZE,
            pool_capacity: Self::DEFAULT_POOL_CAPACITY,
        }
    }
}

/// A [`DeadLetterSettings`] value out of range; it carries the rejected value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DeadLetterSettingsError {
    /// The chunk size is outside [`MIN_CHUNK_SIZE`](DeadLetterSettings::MIN_CHUNK_SIZE) to
    /// [`MAX_CHUNK_SIZE`](DeadLetterSettings::MAX_CHUNK_SIZE).
    ChunkSize(usize),
    /// The pool capacity is outside 1 to [`MAX_POOL_CAPACITY`](DeadLetterSettings::MAX_POOL_CAPACITY).
    PoolCapacity(usize),
}

impl fmt::Display for DeadLetterSettingsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ChunkSize(value) => write!(
                f,
                "dead-letter chunk size {value} is outside {} to {}",
                DeadLetterSettings::MIN_CHUNK_SIZE,
                DeadLetterSettings::MAX_CHUNK_SIZE
            ),
            Self::PoolCapacity(value) => write!(
                f,
                "dead-letter pool capacity {value} is outside 1 to {}",
                DeadLetterSettings::MAX_POOL_CAPACITY
            ),
        }
    }
}

impl Error for DeadLetterSettingsError {}

/// A frame and why it was sent.
struct DeadLetter {
    frame: FrameBox,
    reason: DeadLetterReason,
}

/// The queue's shared state; handles hold it only weakly.
struct Inbox {
    producer: Producer<DeadLetter, Multi>,
    /// Set once the queue completes: handles then drop what they are sent.
    closed: AtomicBool,
    /// The consumer side, entered by workers (and by whoever finds the queue closed, to discard).
    intake: SourceCell<Intake>,
}

impl Inbox {
    #[inline]
    fn is_closed(&self) -> bool {
        self.closed.load(Ordering::SeqCst)
    }

    /// Drops every waiting letter plainly if the queue is closed and nobody is inside the intake. A
    /// holder that is inside does the same when it lets go (see [`leave`](Self::leave)).
    fn discard_if_closed(&self) {
        if self.is_closed()
            && let Some(intake) = self.intake.try_enter()
        {
            self.leave(intake);
        }
    }

    /// Lets go of the intake and, if the queue is closed, discards what a closer or sender could not
    /// reach because this holder was inside. After each release (a release and a fence, ordering it
    /// before the reads below) it stops when the queue is open, when another thread has entered (it
    /// takes over), or, after one discard, when nothing is queued: a sender that offered during the
    /// discard and failed to enter leaves a letter this loop then sees.
    fn leave(&self, intake: SourceGuard<'_, Intake>) {
        intake.release_seq_cst();
        let mut first = true;
        while self.is_closed() && (first || !self.producer.is_empty()) {
            let Some(mut intake) = self.intake.try_enter() else {
                return;
            };
            intake.discard();
            intake.release_seq_cst();
            first = false;
        }
    }
}

/// Sends frames to a [`DeadLetterQueue`]. Clone it freely: it is `Send + Sync`, and it holds the queue
/// only weakly, so it never keeps the queue alive.
#[derive(Clone)]
pub struct DeadLetterHandle {
    inbox: Weak<Inbox>,
}

impl DeadLetterHandle {
    /// Gives up `frame` to the queue, to be handed to the queue's handler on a worker.
    ///
    /// This is the last step for a frame nobody else can take any more, so it never refuses and never
    /// reports: a frame that is not alive, or that arrives after the queue completed or dropped, is
    /// dropped plainly. No lifecycle method of the frame is called. Never blocks, takes no lock and
    /// may be called from any thread, including from a `Drop`.
    pub fn send(&self, frame: FrameBox, reason: DeadLetterReason) {
        if !frame.is_alive() {
            return;
        }
        let Some(inbox) = self.inbox.upgrade() else {
            return;
        };
        if inbox.closed.load(Ordering::Acquire) {
            return;
        }
        // The queue is unbounded: a refusal cannot happen, and the item would be dropped plainly.
        let _ = inbox.producer.offer(DeadLetter { frame, reason });
        // A queue that closed since the check above may already have discarded: discard this letter.
        fence(Ordering::SeqCst);
        inbox.discard_if_closed();
    }
}

impl fmt::Debug for DeadLetterHandle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeadLetterHandle")
            .field("queue_alive", &(self.inbox.strong_count() > 0))
            .finish()
    }
}

/// The wrapper a worker runs: it holds the dead letter until `execute` moves the frame into the
/// handler.
struct DeadLetterFrame {
    letter: Option<DeadLetter>,
    handler: Handler,
    recycler: Recycler<DeadLetterFrame>,
}

impl Frame for DeadLetterFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(DeadLetter { frame, reason }) = self.letter.take() {
            // A frame killed since it was sent is dropped plainly, as `send` drops a dead frame.
            if frame.is_alive() {
                (self.handler)(frame, reason);
            }
        }
        Ok(())
    }

    /// Every way a wrapper ends (finished, dispatched dead, failed, panicked) comes here: a frame the
    /// handler did not take is dropped plainly, and the wrapper goes home.
    fn recycle(mut frame: TypedFrame<Self>) {
        frame.letter = None;
        Recycler::recycle_owned(frame, |wrapper| Some(&wrapper.recycler));
    }
}

/// The state only a worker inside the source touches.
struct Intake {
    consumer: Consumer<DeadLetter, Single>,
    wrappers: FrameManager<DeadLetter, DeadLetterFrame>,
    /// A wrapper a `pull`'s stop condition refused; the next visit takes it first.
    held: Option<TypedFrame<DeadLetterFrame>>,
}

impl Intake {
    /// Letters waiting, wrapped or not.
    fn pending(&self) -> u64 {
        self.consumer
            .size_long()
            .saturating_add(u64::from(self.held.is_some()))
    }

    /// The next wrapper: the held one, or the oldest letter in a pooled wrapper whose header is
    /// rebuilt from the frame's routing hash, origin and routing policy. The wrapper has a kill
    /// switch of its own, replaced here if it was set.
    fn next(&mut self) -> Option<TypedFrame<DeadLetterFrame>> {
        if let Some(wrapper) = self.held.take() {
            return Some(wrapper);
        }
        let letter = self.consumer.poll()?;
        let header = letter.frame.header();
        let routing_hash = header.routing_hash();
        let origin = header.origin();
        let policy = header.routing_policy();
        let mut wrapper = self.wrappers.get_or_create(letter);
        let old = wrapper.header();
        // A switch that was set stays set for whoever cloned it: the wrapper gets a fresh one.
        let switch = match old.kill_switch() {
            Some(switch) if !switch.load(Ordering::Acquire) => switch.clone(),
            _ => Arc::new(AtomicBool::new(false)),
        };
        let mut header = FrameHeader::with_kill_switch(old.id_hash(), Some(switch));
        header.set_routing_hash(routing_hash);
        header.set_origin(origin);
        header.set_routing_policy(policy);
        *wrapper.header_mut() = header;
        Some(wrapper)
    }

    /// Drops every waiting letter plainly.
    fn discard(&mut self) {
        self.held = None;
        self.consumer.clear();
    }
}

/// A [`LatticeSource`] that runs a handler on frames sent to its [`DeadLetterHandle`]s.
///
/// Attach it to a lattice like any source. A worker's `request` takes the waiting letters, wraps
/// each in a pooled frame that carries the inner frame's routing hash (so the handler runs near the
/// frame's data) and pushes it downstream; `pull` hands the wrappers to its consumer. The wrapper's
/// `execute` calls the handler with the inner frame and the reason.
///
/// Senders only offer to an unbounded MPSC queue and return; nothing waits and nothing wakes a
/// worker, so letters are handled at the lattice's next visit of the source.
///
/// **Completion.** [`complete`](LatticeSource::complete) closes the queue: later
/// [`send`](DeadLetterHandle::send) calls drop their frame plainly, and the letters still waiting
/// are dropped plainly, with no handler call. A letter that `complete` cannot reach because a worker
/// is inside the source (or a sender is offering at that moment) is dropped by that worker as it lets
/// go (or by that sender as it returns), so none outlives the call that raced `complete`. After
/// completion `pull` and `request` hand out nothing, so the handler does not start on a letter
/// taken after it; a wrapper already pushed still runs. Dropping the queue drops what is left; a
/// handle then finds the queue gone and drops what it is sent.
///
/// ```no_run
/// use euhedral_core::frames::FrameBox;
/// use euhedral_core::ingest::{DeadLetterQueue, DeadLetterReason, QueueIngestSink};
/// use std::sync::Arc;
///
/// let recovery = Arc::new(QueueIngestSink::new());
/// let (queue, handle) = DeadLetterQueue::new({
///     let recovery = recovery.clone();
///     move |frame: FrameBox, reason: DeadLetterReason| {
///         // Runs on a worker. Re-offer the frame, or drop it; never finish it here.
///         if reason == DeadLetterReason::SourceDropped {
///             let _ = recovery.offer(frame);
///         }
///     }
/// });
/// // lattice.add_upstream(queue) attaches the queue; components keep clones of `handle`.
/// # let _ = (queue, handle);
/// ```
pub struct DeadLetterQueue {
    inbox: Arc<Inbox>,
    downstream: DownstreamSlot,
}

impl DeadLetterQueue {
    /// A queue with the default [`DeadLetterSettings`], and the handle to send to it. `handler` runs
    /// on a worker, once per frame that reaches it, and owns the frame.
    pub fn new(
        handler: impl Fn(FrameBox, DeadLetterReason) + Send + Sync + 'static,
    ) -> (Arc<Self>, DeadLetterHandle) {
        Self::build(Arc::new(handler), DeadLetterSettings::default())
            .expect("the default dead-letter settings are valid")
    }

    /// A queue with `settings`, or the error naming the setting that is out of range.
    pub fn with_settings(
        handler: impl Fn(FrameBox, DeadLetterReason) + Send + Sync + 'static,
        settings: DeadLetterSettings,
    ) -> Result<(Arc<Self>, DeadLetterHandle), DeadLetterSettingsError> {
        settings.validate()?;
        Self::build(Arc::new(handler), settings)
    }

    /// `settings.chunk_size` must already be valid. The pool capacity is refused by
    /// [`FrameManager::with_capacity`] before any queue is allocated.
    fn build(
        handler: Handler,
        settings: DeadLetterSettings,
    ) -> Result<(Arc<Self>, DeadLetterHandle), DeadLetterSettingsError> {
        let mut wrappers = FrameManager::with_capacity(settings.pool_capacity)
            .map_err(|error| DeadLetterSettingsError::PoolCapacity(error.requested))?;
        let queue = MpscQueue::new(settings.chunk_size);
        let recycler = wrappers.recycler();
        let created = FrameFactory::new(
            move |id_hash, letter| {
                let own_switch = Arc::new(AtomicBool::new(false));
                TypedFrame::new(
                    FrameHeader::with_kill_switch(id_hash, Some(own_switch)),
                    DeadLetterFrame {
                        letter: Some(letter),
                        handler: handler.clone(),
                        recycler: recycler.clone(),
                    },
                )
            },
            |letter, wrapper: &mut TypedFrame<DeadLetterFrame>| wrapper.letter = Some(letter),
        );
        assert!(
            wrappers.set_factory(created).is_ok(),
            "a new pool has no factory"
        );
        let inbox = Arc::new(Inbox {
            producer: queue.producer(),
            closed: AtomicBool::new(false),
            intake: SourceCell::new(Intake {
                consumer: queue.consumer(),
                wrappers,
                held: None,
            }),
        });
        let handle = DeadLetterHandle {
            inbox: Arc::downgrade(&inbox),
        };
        let source = Arc::new(Self {
            inbox,
            downstream: DownstreamSlot::new(),
        });
        Ok((source, handle))
    }

    #[inline]
    fn is_closed(&self) -> bool {
        self.inbox.is_closed()
    }
}

impl fmt::Debug for DeadLetterQueue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeadLetterQueue")
            .field("closed", &self.is_closed())
            .finish_non_exhaustive()
    }
}

impl LatticeSource for DeadLetterQueue {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    /// Hands the wrappers waiting at entry to `consumer`, up to `demand`, stopping before the first
    /// one `stop` matches and keeping it for the next visit. Once the queue is closed it hands out
    /// nothing more and drops the waiting letters plainly.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if demand == 0 {
            return 0;
        }
        let Some(mut intake) = self.inbox.intake.try_enter() else {
            return 0;
        };
        let limit = demand.min(intake.pending());
        let mut taken = 0;
        while taken < limit && !self.is_closed() {
            let Some(wrapper) = intake.next() else {
                break;
            };
            if stop(wrapper.as_box()) {
                intake.held = Some(wrapper);
                break;
            }
            consumer(wrapper.into_box());
            taken += 1;
        }
        self.inbox.leave(intake);
        taken
    }

    /// Pushes up to `demand` of the wrappers waiting at entry downstream. With no live downstream, or
    /// while another thread is inside the source, it does nothing and the letters wait. Once the
    /// queue is closed it pushes nothing and drops the waiting letters plainly.
    fn request(&self, demand: u64) {
        if self.is_closed() {
            self.inbox.discard_if_closed();
            return;
        }
        if demand == 0 {
            return;
        }
        let Some(receiver) = self.downstream.fast_receiver() else {
            return;
        };
        let Some(mut intake) = self.inbox.intake.try_enter() else {
            return;
        };
        let mut left = demand.min(intake.pending());
        while left > 0 && !self.is_closed() {
            let Some(wrapper) = intake.next() else {
                break;
            };
            receiver.push(wrapper.into_box());
            left -= 1;
        }
        self.inbox.leave(intake);
    }

    /// Closes the queue and completes the downstream; waiting letters are dropped plainly.
    fn complete(&self) {
        self.inbox.closed.store(true, Ordering::SeqCst);
        self.downstream.complete();
        self.inbox.discard_if_closed();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }
}

#[cfg(test)]
mod tests;
