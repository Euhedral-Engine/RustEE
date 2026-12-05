//! Retirement into a work pool, and the channel that carries a retirement from the backend's callback to the
//! stream's owner.
//!
//! **No allocation, free or lock in the callback.** Each stream owns one unbounded, lock-free MPSC queue (`Queue<_,
//! Multi, Single>` of `euhedral-data-structures`, chunk-growing, with a small pool of chunks so that steady state
//! recycles them). The backend's callback pushes the retirement's status and nothing else ([`RetireSink::push`]). The
//! owner ([`Retirements`]) keeps what to do with each retirement, by number, in a `PlainQueue` of its own, drains the
//! queue when it polls, and dispatches. The listeners are made and dropped inside the owning source's calls only.
//!
//! **Device-error contract.** Every armed retirement delivers **exactly one** callback or completion—carrying `0` on
//! success, the backend's non-zero device error status on a stream or context fault, or [`POISONED_STATUS`] if the
//! device was already observed poisoned before the callback arrived—rather than hanging unanswered. Both the CUDA
//! backend (via `cuStreamAddCallback`) and the fake backend uphold this contract. A retirement blocked behind another
//! lane's fault may get no callback; the caller's health check declares the device dead and ends the wait.
//!
//! **The retirement number is not sent.** A stream's callbacks run in the order they were enqueued, and every armed
//! retirement enqueues exactly one, so the n-th status that arrives belongs to the n-th retirement armed. Carrying the
//! number would need a second word of user data per callback (the driver gives one pointer), that is, an allocation
//! per retirement. Where the order could break (a retirement the poisoned device never reports), the owner reports the
//! rest as [`POISONED_STATUS`] and drops what arrives later (see [`Retirements::poll`]).

#![cfg_attr(
    not(any(feature = "fake", feature = "cuda")),
    allow(dead_code, reason = "the retirement channel is used by the backends")
)]

use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::LatticeSource as _;
use euhedral_core::impls::FrameFactory;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_data_structures::queues::{Consumer, Multi, PlainQueue, Producer, Queue, Single};
use euhedral_graph::{
    Clock, Deferrable, LaneId, LanePool, QueueId, RetireSlot, Wait, WorkPool, WorkPoolSpec,
};

use std::sync::{Arc, Weak};
use std::time::Instant;

use crate::{GpuError, POISONED_STATUS, RetireListener, RetireTicket, Stream};

/// A frame that runs a closure once and owns whatever the closure moved in, such as a submitter (and a graph) it
/// carries from one frame to the next.
///
/// [`RunnableFrame`](euhedral_core::frames::RunnableFrame) runs a shared `Fn`, which cannot give away what it holds;
/// this runs an `FnOnce` through `&mut self`, so the closure may own a submitter and hand it on, with no lock or
/// atomic to take it out of. A frame dropped without running drops the closure, and what it owns, where it is
/// dropped.
pub struct OnceFrame {
    run: Option<Box<dyn FnOnce() + Send>>,
}

impl OnceFrame {
    /// An ordered frame of lane `id_hash` that runs `run` once.
    pub fn new(id_hash: u64, run: impl FnOnce() + Send + 'static) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(id_hash),
            Self {
                run: Some(Box::new(run)),
            },
        )
    }
}

impl std::fmt::Debug for OnceFrame {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OnceFrame")
            .field("pending", &self.run.is_some())
            .finish()
    }
}

impl Frame for OnceFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        if let Some(run) = self.run.take() {
            run();
        }
        Ok(())
    }
}

/// A stream (and the state that travelled with it) handed back with the error that stopped [`retire_into`] or
/// [`retire_into_with`] from arming the retirement.
#[derive(Debug)]
pub struct RetireError<S, T = ()> {
    pub stream: S,
    pub state: T,
    pub error: GpuError,
}

/// The work pool a retirement's continuation waits in.
///
/// A pool has one state class: `T` is the state every continuation in it carries (`()` for [`retire_into`]; a pool of
/// `T` for [`retire_into_with`]).
pub type RetirePool<S, T = ()> = WorkPool<Parcel<S, T>, Continuation<S, T>>;

type Then<S, T> = Box<dyn FnOnce(S, T, RetireTicket, &Arc<RetirePool<S, T>>) + Send>;

/// What a retirement carries: the stream, its state and the continuation. Opaque: [`retire_into_with`] makes it.
pub struct Parcel<S: Stream, T: Send + 'static> {
    stream: S,
    state: T,
    then: Then<S, T>,
    seq: u64,
    /// The lane's marker issued when the retirement was armed: the continuation waits behind it.
    issued: u64,
    slot: Arc<RetireSlot>,
    pool: Weak<RetirePool<S, T>>,
    dead_letters: Option<DeadLetterHandle>,
}

impl<S: Stream, T: Send + 'static> std::fmt::Debug for Parcel<S, T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Parcel")
            .field("seq", &self.seq)
            .finish_non_exhaustive()
    }
}

/// The frame of a retirement's continuation. It waits in its pool's heap for the retirement, and runs on a lattice
/// worker once the device's callback arrived, or the user's health check declared the device dead. Made by the pool
/// of [`retire_pool_spec`]; opaque.
pub struct Continuation<S: Stream, T: Send + 'static> {
    lanes: Arc<LanePool>,
    parcel: Option<Parcel<S, T>>,
}

impl<S: Stream, T: Send + 'static> Continuation<S, T> {
    fn frame(lanes: Arc<LanePool>, id_hash: u64, parcel: Parcel<S, T>) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(id_hash),
            Self {
                lanes,
                parcel: Some(parcel),
            },
        )
    }
}

impl<S: Stream, T: Send + 'static> Continuation<S, T> {
    /// Takes out what this continuation carries: the stream and the state `retire_into_with` was given (`()` for
    /// [`retire_into`]). It is for a dead-letter handler, which gets a continuation that will never run (its pool is
    /// gone) and would otherwise only drop it, destroying the stream on that worker.
    ///
    /// Returns `None`, and leaves the continuation as it was, when it was already emptied. After a take, dropping the
    /// continuation destroys nothing and sends nothing to a dead-letter queue; the closure that was to run is
    /// dropped with the take. Thread safe: it takes `&mut self`, so one thread holds the continuation at a time.
    ///
    /// The retirement may not have arrived (the pool dropped while device work was still queued): keep the state with
    /// the stream until the stream is dropped or a later retirement on it is confirmed, because the work may still be
    /// using what the state owns.
    pub fn take(&mut self) -> Option<(S, T)> {
        let parcel = self.parcel.take()?;
        Some((parcel.stream, parcel.state))
    }
}

impl<S: Stream, T: Send + 'static> std::fmt::Debug for Continuation<S, T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Continuation")
            .field("pending", &self.parcel.is_some())
            .finish()
    }
}

impl<S: Stream, T: Send + 'static> Frame for Continuation<S, T> {
    /// Runs the continuation with the ticket of the retirement. A pool that is gone runs nothing: the frame's drop
    /// gives the parcel up.
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(pool) = self
            .parcel
            .as_ref()
            .and_then(|parcel| parcel.pool.upgrade())
        else {
            return Ok(());
        };
        let Some(parcel) = self.parcel.take() else {
            return Ok(());
        };
        let status = parcel.slot.status().unwrap_or(POISONED_STATUS);
        let ticket =
            RetireTicket::new(parcel.stream.id(), parcel.stream.lane(), parcel.seq, status);
        (parcel.then)(parcel.stream, parcel.state, ticket, &pool);
        Ok(())
    }
}

impl<S: Stream, T: Send + 'static> Deferrable for Continuation<S, T> {
    fn wait(&self) -> Option<Wait> {
        self.parcel.as_ref().map(|parcel| Wait::Stream {
            stream: usize::from(parcel.stream.lane().0),
            marker: parcel.issued,
        })
    }

    fn is_ready(&self, _now: Instant) -> bool {
        self.parcel
            .as_ref()
            .is_none_or(|parcel| self.lanes.retired(&parcel.slot))
    }
}

impl<S: Stream, T: Send + 'static> Drop for Continuation<S, T> {
    /// A continuation that never ran (its pool was completed and its source dropped, or its pool was gone) goes to
    /// its dead-letter handle in a fresh frame that carries no handle: the handler runs on a lattice worker, and a
    /// handler that drops its letter drops the stream there and sends nothing again. A handle whose queue completed
    /// leaks the letter. Without a handle the parcel is dropped here.
    fn drop(&mut self) {
        let Some(mut parcel) = self.parcel.take() else {
            return;
        };
        let Some(handle) = parcel.dead_letters.take() else {
            return;
        };
        let letter = Self::frame(self.lanes.clone(), 0, parcel);
        if let Err(letter) = handle.try_send(letter.into_box(), DeadLetterReason::SourceCompleted) {
            std::mem::forget(letter);
        }
    }
}

/// The spec of a pool for continuations of streams of `lanes`, with `partitions` partitions. Every continuation reads
/// `lanes`' dead flag: the user's health check that calls [`LanePool::declare_dead`] releases them, as failed. Add
/// the health check with [`with_readiness`](WorkPoolSpec::with_readiness), and build the pool with
/// [`WorkPool::attached`]. Pass a typed pool's [`as_queues`](LanePool::as_queues). A stream of another pool is refused
/// by [`retire_into`].
pub fn retire_pool_spec<S: Stream, T: Send + 'static>(
    lanes: &Arc<LanePool>,
    partitions: usize,
) -> WorkPoolSpec<Parcel<S, T>, Continuation<S, T>> {
    let lanes = lanes.clone();
    let streams = lanes.len();
    // Continuations are not recycled: a frame that ran is dropped, so the frame pool keeps nothing.
    WorkPoolSpec::new(partitions, streams, Clock::wall(), move |_recycler| {
        let lanes = lanes.clone();
        FrameFactory::without_origin(
            move |id, parcel| Continuation::frame(lanes.clone(), id, parcel),
            |parcel, frame| frame.parts_mut().1.parcel = Some(parcel),
        )
    })
    .with_frame_capacity(0)
}

/// Arms a retirement on `stream` whose continuation waits in `pool` until the device's callback arrives.
///
/// The stream **travels with its continuation**: this takes the submitter by value, and `then(stream, ticket, pool)`
/// gets it back together with the ticket, on a lattice worker. A submitter has one owner, so the frame that continues
/// the work is the next owner, and nothing is shared or locked between the frames of a chain. `then` settles the
/// ticket with [`Stream::confirm_retired`], submits more, and arms the next retirement with the stream it was given and
/// the pool it was given; it returns nothing. The callback only marks the retirement arrived: it runs no user code and
/// hands nothing back.
///
/// Every refusal comes before anything is armed, and hands the stream back in the error: the stream's lane is not one
/// of the pool's lanes, the pool is complete, or the stream has a listener-free retirement outstanding
/// ([`Stream::outstanding_tickets`]). So does arming that fails. A `complete` on another thread that lands after these
/// checks does not refuse the call: it returns `Ok`, and the continuation goes the way of any other stranded one (see
/// below), so complete a pool only once its chains ended.
///
/// A continuation behind a fault of another lane never gets its callback: the user's health check finds the fault and
/// calls [`LanePool::declare_dead`], and the continuation runs with [`POISONED_STATUS`], which
/// [`Stream::confirm_retired`] reports as [`GpuError::DeclaredDead`]. A continuation that never runs because its pool
/// was completed (what is queued stays until the pool drops) or dropped goes to `dead_letters`, whose handler runs on
/// a lattice worker; without a handle it is dropped. **Dropping a submitter is a shutdown call** (it waits for the
/// device): it is never dropped in the driver's callback. If the dead-letter queue is completed before the work it
/// covers, the continuation is leaked. A device already poisoned when this is called continues with
/// [`POISONED_STATUS`] at once. Thread safe.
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

/// [`retire_into`] with state that travels with the stream: `state` is handed to `then` with the stream and the
/// ticket, and comes back with the stream if arming is refused, so nothing the chain owns is lost or dropped on the
/// lattice by an error.
pub fn retire_into_with<S: Stream, T: Send + 'static>(
    stream: S,
    state: T,
    pool: &Arc<RetirePool<S, T>>,
    dead_letters: Option<&DeadLetterHandle>,
    then: impl FnOnce(S, T, RetireTicket, &Arc<RetirePool<S, T>>) + Send + 'static,
) -> Result<(), RetireError<S, T>> {
    let slot = Arc::new(RetireSlot::new());
    let parcel = Parcel {
        stream,
        state,
        then: Box::new(then),
        seq: 0,
        issued: 0,
        slot: slot.clone(),
        pool: Arc::downgrade(pool),
        dead_letters: dead_letters.cloned(),
    };
    let mut frame = pool.take_frame(parcel);
    let (_, body) = frame.parts_mut();
    let Some(parcel) = body.parcel.as_mut() else {
        unreachable!("a new frame holds its parcel");
    };
    let lane = parcel.stream.lane();
    let lanes = &body.lanes;
    let partition = usize::from(lane.0) % pool.sources().len();
    let refusal =
        if usize::from(lane.0) >= lanes.len() || lanes.lane(lane).id() != parcel.stream.id() {
            Some("the stream's lane is not one of the continuation pool's lanes")
        } else if pool.sources()[partition].is_complete() {
            Some("the continuation pool has completed")
        } else if parcel.stream.outstanding_tickets() > 0 {
            Some("a listener-free retirement is already outstanding on this stream")
        } else {
            None
        };
    if let Some(reason) = refusal {
        return Err(refuse(frame, GpuError::Invalid(reason.into())));
    }
    parcel.seq = match parcel.stream.arm_retirement_into(&slot) {
        Ok(seq) => seq,
        Err(error) => return Err(refuse(frame, error)),
    };
    parcel.issued = lanes.lane(lane).issued();
    // A `complete` that raced this call after the check refuses the offer: the continuation is dropped, which gives it
    // up as a stranded one (to the dead-letter handle, or plainly), and the call is still `Ok`.
    drop(pool.offer(partition, frame).err());
    Ok(())
}

/// Takes the stream and state back out of a frame that was not offered, with the error that refused it.
fn refuse<S: Stream, T: Send + 'static>(
    mut frame: TypedFrame<Continuation<S, T>>,
    error: GpuError,
) -> RetireError<S, T> {
    let Some(parcel) = frame.parts_mut().1.parcel.take() else {
        unreachable!("a frame not run holds its parcel");
    };
    RetireError {
        stream: parcel.stream,
        state: parcel.state,
        error,
    }
}

/// The callback's end of a stream's retirement queue. It lives as long as callbacks can fire (the stream's shared
/// queue side owns it), and the backend passes a pointer to it as the callback's user data: no per-retirement box.
pub(crate) struct RetireSink {
    producer: Producer<i32, Multi>,
}

impl std::fmt::Debug for RetireSink {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RetireSink").finish_non_exhaustive()
    }
}

impl RetireSink {
    /// Hands one retirement's status to the owner. Lock-free; makes no driver call and frees nothing. It allocates
    /// nothing while fewer than [`UNPOLLED_RETIREMENTS`] statuses wait unpolled: the queue starts with [`POOLED_CHUNKS`]
    /// spare chunks, one is linked in per [`CHUNK`]` - 1` statuses, and the owner's polling returns them. (A chunk pool
    /// that is contended at that instant is skipped for a fresh allocation: `euhedral-data-structures`' `ChunkPool`
    /// guards its stack with a try-lock, which the separate lock audit tracks.)
    pub(crate) fn push(&self, status: i32) {
        // The queue is unbounded: an offer is never refused.
        let _ = self.producer.offer(status);
    }
}

/// What the owner does when a retirement arrives.
enum Armed {
    /// Tell this listener, inside the owner's poll.
    Listener(Box<dyn RetireListener>),
    /// Hand the ticket to the caller of [`Retirements::poll`].
    Pull,
}

/// The owner's end of a stream's retirement queue, and the retirements it has armed, in order.
pub(crate) struct Retirements {
    consumer: Consumer<i32, Single>,
    armed: PlainQueue<(u64, Armed)>,
    next: u64,
    id: QueueId,
    lane: LaneId,
    /// The device was poisoned and the outstanding retirements were reported as such: anything that arrives later no
    /// longer says which retirement it belongs to, and is dropped.
    abandoned: bool,
    /// Retirements armed without a listener whose tickets `poll` has not returned.
    tickets: usize,
    /// A status arrived with no armed retirement to belong to: the order the design relies on broke.
    desync: bool,
    /// Statuses taken off the queue, whatever became of them (dispatched, dropped as late, or unmatched). Compared
    /// with the retirements armed, it says whether a callback is still to come.
    arrived: u64,
}

impl std::fmt::Debug for Retirements {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Retirements")
            .field("outstanding", &self.armed.size_long())
            .field("next", &self.next)
            .finish()
    }
}

/// Slots of a queue chunk (one of them links to the next chunk, so a chunk holds `CHUNK - 1` statuses), and how many
/// retired chunks the queue keeps for reuse.
const CHUNK: usize = 64;
const POOLED_CHUNKS: usize = 4;
/// A stream's driver callback allocates nothing while fewer retirement statuses than this wait unpolled: the room left in the active chunk is
/// at least one slot, and each pooled chunk adds `CHUNK - 1`.
pub const UNPOLLED_RETIREMENTS: usize = POOLED_CHUNKS * (CHUNK - 1);

/// The queue, with its chunk pool seeded: filling and draining `POOLED_CHUNKS + 1` chunks retires `POOLED_CHUNKS` of
/// them into the pool, so the callback finds spare chunks from the first retirement on.
fn seeded_queue() -> Queue<i32, Multi, Single> {
    let queue = Queue::<i32, Multi, Single>::with_pool(CHUNK, POOLED_CHUNKS);
    let producer = queue.producer();
    for _ in 0..(POOLED_CHUNKS + 1) * (CHUNK - 1) {
        // An unbounded queue never refuses.
        let _ = producer.offer(0);
    }
    queue.consumer().clear();
    queue
}

impl Retirements {
    /// A retirement channel for the stream `id` on `lane`: the owner's end, and the callback's.
    pub(crate) fn new(id: QueueId, lane: LaneId) -> (Self, RetireSink) {
        let queue = seeded_queue();
        let sink = RetireSink {
            producer: queue.producer(),
        };
        let retirements = Self {
            consumer: queue.consumer(),
            armed: PlainQueue::new(16),
            next: 0,
            id,
            lane,
            abandoned: false,
            tickets: 0,
            desync: false,
            arrived: 0,
        };
        (retirements, sink)
    }

    /// Retirements armed without a listener whose tickets have not been returned.
    pub(crate) fn outstanding_tickets(&self) -> usize {
        self.tickets
    }

    #[cfg_attr(
        not(feature = "cuda"),
        allow(dead_code, reason = "used by the CUDA stream's drop")
    )]
    /// Whether a driver callback armed here may still be to come: drains whatever has arrived (dropping it, counted) and
    /// compares the retirements armed with the statuses seen. A stream that cannot wait for its callbacks keeps their
    /// destination alive while this is true.
    pub(crate) fn callbacks_pending(&mut self) -> bool {
        self.arrived += self.consumer.drain_all(drop);
        self.next > self.arrived
    }

    /// Whether a status arrived with no retirement to belong to (once; the flag is cleared).
    pub(crate) fn take_desync(&mut self) -> bool {
        std::mem::take(&mut self.desync)
    }

    /// Numbers a retirement whose callback hands its status to the caller's sink: it never reaches this queue, so it
    /// counts as arrived.
    pub(crate) fn handoff(&mut self) -> u64 {
        self.arrived += 1;
        self.next += 1;
        self.next - 1
    }

    /// The number the next retirement armed gets.
    pub(crate) fn next_seq(&self) -> u64 {
        self.next
    }

    /// Records that a retirement was armed (its callback is enqueued), with the listener to tell, if any. Called after
    /// the backend accepted the callback: whatever it pushes is read only by a later poll.
    pub(crate) fn register(&mut self, listener: Option<Box<dyn RetireListener>>) {
        self.tickets += usize::from(listener.is_none());
        let armed = listener.map_or(Armed::Pull, Armed::Listener);
        // An unbounded queue never refuses.
        let _ = self.armed.offer((self.next, armed));
        self.next += 1;
    }

    /// Drains the retirements that arrived: each listener is told, on this thread, in order; the first retirement armed
    /// without a listener returns its ticket (the rest stay queued for later polls).
    ///
    /// With `poisoned` set, the retirements still outstanding after what arrived are reported with
    /// [`POISONED_STATUS`] (a poisoned device may never report them), and what arrives afterwards is dropped.
    pub(crate) fn poll(&mut self, poisoned: bool) -> Option<RetireTicket> {
        if !self.abandoned {
            while let Some(status) = self.consumer.poll() {
                self.arrived += 1;
                // Callbacks run in the order they were enqueued, so this status belongs to the oldest armed one.
                let Some((seq, armed)) = self.armed.poll() else {
                    // A status nobody armed: never drop it quietly. The stream poisons its device with this.
                    self.desync = true;
                    continue;
                };
                if let Some(ticket) = self.dispatch(seq, armed, status) {
                    return Some(ticket);
                }
            }
        }
        if poisoned {
            self.abandoned = true;
            self.arrived += self.consumer.drain_all(drop);
            while let Some((seq, armed)) = self.armed.poll() {
                if let Some(ticket) = self.dispatch(seq, armed, POISONED_STATUS) {
                    return Some(ticket);
                }
            }
        }
        None
    }

    fn dispatch(&mut self, seq: u64, armed: Armed, status: i32) -> Option<RetireTicket> {
        let ticket = RetireTicket::new(self.id, self.lane, seq, status);
        match armed {
            Armed::Listener(listener) => {
                listener.retired(ticket);
                None
            }
            Armed::Pull => {
                self.tickets -= 1;
                Some(ticket)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, Mutex};

    use super::*;

    fn channel() -> (Retirements, RetireSink, QueueId) {
        let id = QueueId::next();
        let (retirements, sink) = Retirements::new(id, LaneId(3));
        (retirements, sink, id)
    }

    #[test]
    fn retirements_arrive_in_order_with_their_numbers() {
        let (mut r, sink, id) = channel();
        for _ in 0..3 {
            r.register(None);
        }
        assert!(r.poll(false).is_none(), "nothing arrived yet");
        sink.push(0);
        sink.push(0);
        sink.push(7);
        let tickets: Vec<RetireTicket> = std::iter::from_fn(|| r.poll(false)).collect();
        assert_eq!(
            tickets
                .iter()
                .map(|t| (t.seq(), t.status()))
                .collect::<Vec<_>>(),
            [(0, 0), (1, 0), (2, 7)]
        );
        assert!(
            tickets
                .iter()
                .all(|t| t.stream() == id && t.lane() == LaneId(3))
        );
        assert!(tickets[0].ok() && !tickets[2].ok());
        assert!(r.poll(false).is_none(), "each exactly once");
    }

    #[test]
    fn listeners_are_told_on_the_polling_thread_in_order() {
        struct Told(Arc<Mutex<Vec<(u64, i32, std::thread::ThreadId)>>>);
        impl RetireListener for Told {
            fn retired(self: Box<Self>, ticket: RetireTicket) {
                self.0.lock().unwrap().push((
                    ticket.seq(),
                    ticket.status(),
                    std::thread::current().id(),
                ));
            }
        }
        let (mut r, sink, _) = channel();
        let told = Arc::new(Mutex::new(Vec::new()));
        for _ in 0..3 {
            r.register(Some(Box::new(Told(told.clone()))));
        }
        // The callback side is another thread; it only pushes.
        #[allow(
            clippy::disallowed_methods,
            reason = "a thread stands in for the driver's callback thread"
        )]
        std::thread::scope(|scope| {
            scope.spawn(|| {
                sink.push(0);
                sink.push(700);
                sink.push(0);
            });
        });
        assert!(
            told.lock().unwrap().is_empty(),
            "nothing is told until the owner polls"
        );
        assert!(
            r.poll(false).is_none(),
            "listener-style retirements return no ticket"
        );
        let told = told.lock().unwrap();
        assert_eq!(
            told.iter().map(|(s, st, _)| (*s, *st)).collect::<Vec<_>>(),
            [(0, 0), (1, 700), (2, 0)]
        );
        assert!(
            told.iter()
                .all(|(_, _, t)| *t == std::thread::current().id())
        );
    }

    #[test]
    fn a_poisoned_device_reports_the_rest_and_drops_late_arrivals() {
        let (mut r, sink, _) = channel();
        for _ in 0..3 {
            r.register(None);
        }
        sink.push(700);
        // What arrived keeps its status; the two never reported are poisoned.
        let first = r.poll(true).unwrap();
        assert_eq!((first.seq(), first.status()), (0, 700));
        let second = r.poll(true).unwrap();
        assert_eq!((second.seq(), second.status()), (1, POISONED_STATUS));
        let third = r.poll(true).unwrap();
        assert_eq!((third.seq(), third.status()), (2, POISONED_STATUS));
        // Late callbacks no longer say whose they are: dropped, never matched to anything.
        sink.push(0);
        assert!(r.poll(true).is_none());
        assert!(r.poll(false).is_none());
    }

    #[test]
    fn arrivals_are_counted_even_when_they_are_dropped() {
        let (mut r, sink, _) = channel();
        for _ in 0..3 {
            r.register(None);
        }
        assert!(r.callbacks_pending(), "none arrived yet");
        sink.push(0);
        // The retirements were reported as poisoned before their callbacks arrived.
        let reported: Vec<_> = std::iter::from_fn(|| r.poll(true)).collect();
        assert_eq!(reported.len(), 3);
        assert!(
            r.callbacks_pending(),
            "yet two callbacks are still to come, and the sink must outlive them"
        );
        sink.push(0);
        sink.push(0);
        assert!(!r.callbacks_pending(), "all three arrived");
    }

    #[test]
    fn the_chunk_pool_is_seeded_at_creation() {
        assert_eq!(seeded_queue().pooled_chunks(), POOLED_CHUNKS);
    }

    #[test]
    fn a_status_nobody_armed_is_flagged() {
        let (mut r, sink, _) = channel();
        sink.push(0);
        assert!(r.poll(false).is_none());
        assert!(r.take_desync(), "a desync must never be silent");
        assert!(!r.take_desync(), "reported once");
    }

    #[test]
    fn listener_free_retirements_are_counted_until_their_tickets_return() {
        let (mut r, sink, _) = channel();
        r.register(None);
        r.register(None);
        assert_eq!(r.outstanding_tickets(), 2);
        sink.push(0);
        assert!(r.poll(false).is_some());
        assert_eq!(r.outstanding_tickets(), 1);
    }
}
