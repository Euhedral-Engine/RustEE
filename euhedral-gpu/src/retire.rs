//! Retirement into the caller's sink, and the channel that carries a retirement from the backend's callback to the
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
//! backend (via `cuStreamAddCallback`, plus `poll_retired` / idle fault probing for streams blocked behind another
//! lane's fault) and the fake backend uphold this contract.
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

use euhedral_core::frames::{Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason, IngestSink as _, QueueIngestSink};
use euhedral_data_structures::queues::{Consumer, Multi, PlainQueue, Producer, Queue, Single};
use euhedral_graph::{LaneId, QueueId, RetireSlot, RetireTarget};

use std::sync::Arc;

use crate::{GpuError, POISONED_STATUS, RetireListener, RetireTicket, Stream};

/// A frame that runs a closure once and owns whatever the closure moved in: the frame of a chain that carries a
/// submitter (and a graph) from one continuation to the next.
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

/// Arms a retirement on `stream` whose continuation is a frame offered to `sink` by the device's retirement callback.
///
/// The stream **travels with its continuation**: this takes the submitter by value, and `then(stream, ticket)` gets it
/// back together with the ticket. A submitter has one owner, so the frame that continues the work is the next owner,
/// and nothing is shared or locked between the frames of a chain. `then` settles the ticket with
/// [`Stream::confirm_retired`], submits more, and arms the next retirement with the stream it was given. If the arming
/// fails, the stream has a listener-free retirement outstanding ([`Stream::outstanding_tickets`]) or `sink` has
/// completed, nothing is armed and the stream comes back in the error.
///
/// When the retirement arrives, the callback offers a carrier frame to `sink`; a worker runs it, and it calls `then`
/// and offers the frame `then` returns to `sink` as well. The callback makes no driver call, takes no lock and runs
/// no user code. A frame `sink` refuses (it completed since) goes to `dead_letters` when one is given, and its handler
/// runs on a lattice worker; without one it is let go, and nothing runs on the callback's thread. **Dropping a
/// submitter is a shutdown call** (it waits for the device), so a refused continuation is never dropped there.
/// If the dead-letter queue is completed before the work it covers, refused continuations are leaked.
///
/// Every armed retirement delivers **exactly one** continuation, carrying the backend's non-zero device error status
/// on a stream or context fault. A device already poisoned when this is called continues at once with
/// [`POISONED_STATUS`](crate::POISONED_STATUS). A continuation done with the stream hands it back to the source that
/// owns it, which drops it in its lifecycle stop path, instead of dropping it in a frame. Thread safe.
pub fn retire_into<S: Stream>(
    stream: S,
    sink: &Arc<QueueIngestSink>,
    dead_letters: Option<&DeadLetterHandle>,
    then: impl FnOnce(S, RetireTicket) -> FrameBox + Send + 'static,
) -> Result<(), RetireError<S>> {
    retire_into_with(stream, (), sink, dead_letters, move |stream, (), ticket| {
        then(stream, ticket)
    })
}

/// [`retire_into`] with state that travels with the stream: `state` is handed to `then` with the stream and the
/// ticket, and comes back with the stream if arming fails, so nothing the chain owns is lost or dropped on the
/// lattice by an error.
pub fn retire_into_with<S: Stream, T: Send + 'static>(
    mut stream: S,
    state: T,
    sink: &Arc<QueueIngestSink>,
    dead_letters: Option<&DeadLetterHandle>,
    then: impl FnOnce(S, T, RetireTicket) -> FrameBox + Send + 'static,
) -> Result<(), RetireError<S, T>> {
    let refusal = if stream.outstanding_tickets() > 0 {
        Some("a listener-free retirement is already outstanding on this stream")
    } else if sink.is_complete() {
        Some("the sink has completed")
    } else {
        None
    };
    if let Some(reason) = refusal {
        return Err(RetireError {
            stream,
            state,
            error: GpuError::Invalid(reason.into()),
        });
    }
    let slot = Arc::new(RetireSlot::new());
    let seq = match stream.arm_retirement_into(&slot) {
        Ok(seq) => seq,
        Err(error) => {
            return Err(RetireError {
                stream,
                state,
                error,
            });
        }
    };
    let offer = Arc::new(Offer {
        sink: sink.clone(),
        dead_letters: dead_letters.cloned(),
    });
    let carrier = FrameBox::new(
        FrameHeader::new(0),
        Carrier {
            parcel: Some(Parcel {
                stream,
                state,
                then: Box::new(then),
                seq,
            }),
            slot: slot.clone(),
            offer: offer.clone(),
        },
    );
    // SAFETY: the slot was made and armed above and is parked here once, by the one call that waits for it.
    unsafe { slot.park(carrier, offer) };
    Ok(())
}

type Then<S, T> = Box<dyn FnOnce(S, T, RetireTicket) -> FrameBox + Send>;

/// What a retirement carries: the stream, its state and the continuation.
struct Parcel<S: Stream, T> {
    stream: S,
    state: T,
    then: Then<S, T>,
    seq: u64,
}

/// Where a retirement's frames go: the caller's sink, then its dead-letter handle.
struct Offer {
    sink: Arc<QueueIngestSink>,
    dead_letters: Option<DeadLetterHandle>,
}

impl Offer {
    /// Sends a frame the sink refused to the dead-letter handle (its handler runs on a worker). The handle's own
    /// queue having completed leaks the frame: nothing is dropped here. Without a handle the frame comes back.
    fn refuse(&self, frame: FrameBox) -> Option<FrameBox> {
        match &self.dead_letters {
            Some(handle) if frame.is_alive() => {
                if let Err(frame) = handle.try_send(frame, DeadLetterReason::SourceCompleted) {
                    std::mem::forget(frame);
                }
                None
            }
            _ => Some(frame),
        }
    }
}

impl RetireTarget for Offer {
    /// The driver's callback hands the carrier over: one offer. A refused carrier is leaked, not dropped, as dropping
    /// it would drop a submitter, which waits for the device.
    fn hand_back(&self, frame: FrameBox) {
        if let Err(refused) = self.sink.offer(frame)
            && let Some(frame) = self.refuse(refused)
        {
            std::mem::forget(frame);
        }
    }
}

/// The frame a retirement's callback offers to the caller's sink, and a worker runs. A carrier dropped without running
/// drops the parcel, and the stream in it, where it is dropped.
struct Carrier<S: Stream, T: Send + 'static> {
    parcel: Option<Parcel<S, T>>,
    slot: Arc<RetireSlot>,
    offer: Arc<Offer>,
}

impl<S: Stream, T: Send + 'static> std::fmt::Debug for Carrier<S, T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Carrier")
            .field("pending", &self.parcel.is_some())
            .finish()
    }
}

impl<S: Stream, T: Send + 'static> Frame for Carrier<S, T> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        let Some(Parcel {
            stream,
            state,
            then,
            seq,
        }) = self.parcel.take()
        else {
            return Ok(());
        };
        let status = self.slot.status().unwrap_or(POISONED_STATUS);
        let ticket = RetireTicket::new(stream.id(), stream.lane(), seq, status);
        let next = then(stream, state, ticket);
        if let Err(next) = self.offer.sink.offer(next) {
            // A worker may drop what nobody wants.
            drop(self.offer.refuse(next));
        }
        Ok(())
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

    /// Retirements armed and not yet reported, listeners and tickets together.
    pub(crate) fn outstanding(&self) -> usize {
        usize::try_from(self.armed.size_long()).unwrap_or(usize::MAX)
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
        assert_eq!(r.outstanding(), 0, "nothing is armed any more");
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
        assert_eq!((r.outstanding(), r.outstanding_tickets()), (2, 2));
        sink.push(0);
        assert!(r.poll(false).is_some());
        assert_eq!((r.outstanding(), r.outstanding_tickets()), (1, 1));
    }
}
