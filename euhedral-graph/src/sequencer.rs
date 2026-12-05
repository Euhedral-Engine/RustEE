//! Execute in any order, conclude in offer order (Java's `Sequencer`).
//!
//! Entries are offered in the order they must conclude and execute in any order. An entry that completes marks itself
//! [ready](Entry::ready) and calls [`drain`](Sequencer::drain). Whichever thread finds the head ready concludes the
//! ready prefix, in offer order, through the sequencer's `drained` function. A work-in-progress count makes exactly
//! one thread drain at a time, without a lock, and a completion that arrives during a drain makes that drain look
//! again instead of waiting.
//!
//! - **Any thread may offer**: the order is a growing multi-producer queue, so the order is the order of the offers,
//!   and an offer is never refused.
//! - **The entry is the caller's own object** and carries its readiness, so the sequencer allocates nothing for it
//!   (the queue recycles its chunks). A caller that pools its entries makes the whole path allocation-free.
//! - [`Progress`] is the readiness word an entry embeds: pending, ready or abandoned. An abandoned entry is ready
//!   (it concludes with nothing). Whoever owns an entry abandons it when it dies, or the order waits for it: only a
//!   [`Slot`] does that by itself, when it is dropped.
//! - [`Ticket`] is an entry that carries a value and [`Slot`] the holder's handle to one, for callers that do not need
//!   their own entry type.

#![allow(
    unsafe_code,
    reason = "the thread that wins the work-in-progress count owns the order's consumer side; a ticket's value is written before its progress word and read after it"
)]

use crate::sync::{AtomicU8, AtomicUsize, Ordering};
use euhedral_data_structures::atomics::CachePadded;
use euhedral_data_structures::pool::{PoolCapacityError, PoolRecycler, SharedPool};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::{HotScope, Owned};
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::Arc;

/// Something concluded in order.
pub trait Entry {
    /// Whether the entry completed and may conclude once everything offered before it concluded.
    fn ready(&self) -> bool;
}

const PENDING: u8 = 0;
const READY: u8 = 1;
const ABANDONED: u8 = 2;
/// A ready ticket whose value was taken.
const TAKEN: u8 = 3;

/// The readiness word of an entry: pending until it finishes or is abandoned, and ready from then on.
///
/// The finishing thread stores it with release ordering after it wrote whatever the entry carries, and the thread
/// that concludes reads it with acquire ordering, so a ready entry's data is visible to the conclusion.
pub struct Progress {
    state: AtomicU8,
}

impl Progress {
    /// A pending entry.
    pub fn new() -> Self {
        Self {
            state: AtomicU8::new(PENDING),
        }
    }

    /// Whether the entry finished or was abandoned.
    pub fn ready(&self) -> bool {
        self.state.load(Ordering::Acquire) != PENDING
    }

    /// Whether the entry was abandoned: ready, with nothing to conclude.
    pub fn is_abandoned(&self) -> bool {
        self.state.load(Ordering::Acquire) == ABANDONED
    }

    /// Marks the entry finished. Write what the entry carries first.
    pub fn finish(&self) {
        self.state.store(READY, Ordering::Release);
    }

    /// Marks the entry abandoned: it concludes with nothing.
    pub fn abandon(&self) {
        self.state.store(ABANDONED, Ordering::Release);
    }

    /// Makes a concluded entry pending again, for a caller that pools its entries. Only after the entry concluded and
    /// before it is offered again.
    pub fn reset(&self) {
        self.state.store(PENDING, Ordering::Release);
    }
}

impl Default for Progress {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Progress {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Progress")
            .field("ready", &self.ready())
            .finish()
    }
}

/// Concludes entries in the order they were offered, whatever order they complete in.
///
/// - [`offer`](Self::offer) appends an entry to the order, from any thread.
/// - An entry that became ready calls [`drain`](Self::drain). One drainer at a time (a work-in-progress counter:
///   whoever finds it busy leaves its work to the drainer) concludes the prefix of ready entries in order through
///   `drained`, which runs on the draining thread and must not wait.
///
/// A panic in `drained` is the entry's own: the entries behind it still conclude, and the panic resumes on the
/// draining thread once the drain ended (the sequencer is never left claimed). Every panic is logged; the first is the
/// one resumed (unless the thread is already unwinding). Java logs each and swallows it.
///
/// An entry whose [`ready`](Entry::ready) panics concludes as if it were ready and leaves the order: left in place it
/// would stall every entry behind it for good. Java lets the exception out of `drain` with the count raised and the
/// entry still at the head, which wedges the sequencer (**Java bug**).
pub struct Sequencer<E: Entry + Send + 'static> {
    producer: Producer<E, Multi>,
    /// The order's consumer side: used by the thread that holds the work-in-progress count only.
    consumer: Owned<Consumer<E, Single>>,
    /// The work-in-progress count: the thread that raises it from 0 drains; the others leave their work to it.
    wip: CachePadded<AtomicUsize>,
    drained: Box<dyn Fn(&E) + Send + Sync>,
    /// Concluded tickets waiting to be registered again: `Some` for a sequencer built by [`Sequencer::ordered`] or
    /// [`Sequencer::ordered_with_capacity`], `None` for one built by [`Sequencer::new`].
    tickets: Option<SharedPool<E>>,
}

// SAFETY: the consumer is used only by the thread that raised the work-in-progress count from zero (acquire on the
// raise, release on the lowering hand it from one such thread to the next); the producer is `Sync` and `E: Send`.
unsafe impl<E: Entry + Send + 'static> Send for Sequencer<E> {}
// SAFETY: as above.
unsafe impl<E: Entry + Send + 'static> Sync for Sequencer<E> {}

impl<E: Entry + Send + 'static> fmt::Debug for Sequencer<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sequencer")
            .field("len", &self.len())
            .finish_non_exhaustive()
    }
}

/// The chunk size of the order, and the chunks it keeps for reuse.
const ORDER_CHUNK: usize = 16;
const ORDER_POOLED: usize = 2;

impl<E: Entry + Send + 'static> Sequencer<E> {
    /// A sequencer that concludes each entry through `drained`, after every entry offered before it.
    pub fn new(drained: impl Fn(&E) + Send + Sync + 'static) -> Arc<Self> {
        Self::build(drained, None)
    }

    fn build(
        drained: impl Fn(&E) + Send + Sync + 'static,
        tickets: Option<SharedPool<E>>,
    ) -> Arc<Self> {
        let order = MpscQueue::<E>::with_pool(ORDER_CHUNK, ORDER_POOLED);
        Arc::new(Self {
            producer: order.producer(),
            consumer: Owned::new(order.consumer()),
            wip: CachePadded::new(AtomicUsize::new(0)),
            drained: Box::new(drained),
            tickets,
        })
    }

    /// Appends `entry` to the order. An entry that is already ready when it is offered concludes at the next
    /// [`drain`](Self::drain): offering does not drain, so call it after the offer.
    pub fn offer(&self, entry: E) {
        if self.producer.offer(entry).is_err() {
            // The order is unbounded: this does not happen.
            panic!("the sequencer refused an entry");
        }
    }

    /// Entries offered and not yet concluded.
    pub fn len(&self) -> usize {
        usize::try_from(self.producer.size_long()).unwrap_or(usize::MAX)
    }

    /// Whether every entry offered so far has concluded.
    pub fn is_empty(&self) -> bool {
        self.producer.is_empty()
    }

    /// Java's `drain`: concludes the ready prefix, unless another thread is draining: that one then concludes whatever
    /// became ready, this call's entry included.
    pub fn drain(&self) {
        let _hot = HotScope::enter();
        if self.wip.fetch_add(1, Ordering::AcqRel) != 0 {
            return;
        }
        // The count went from 0 to 1 on this thread, so no other thread is in this function until the count returns
        // to 0 below; the consumer belongs to this thread meanwhile. Everything the entries run (`ready`, the conclusion,
        // the drop of an entry) is inside `catch_unwind`: a panic there is the entry's own and must not leave the count
        // raised, which would stop every later drain.
        let mut panic = None;
        let mut missed = 1;
        loop {
            let drain = |consumer: &mut Consumer<E, Single>| {
                loop {
                    let head_ready = catch_unwind(AssertUnwindSafe(|| {
                        consumer.peek().map(|head| head.ready())
                    }));
                    let ready = match head_ready {
                        Ok(ready) => ready.unwrap_or(false),
                        Err(payload) => {
                            // An entry whose `ready` panics is concluded and removed: it would stall the order for good.
                            record(&mut panic, payload);
                            true
                        }
                    };
                    if !ready {
                        break;
                    }
                    // The entry stays in the order while it concludes, as Java's `finally` polls it afterwards.
                    if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
                        if let Some(head) = consumer.peek() {
                            (self.drained)(head);
                        }
                    })) {
                        record(&mut panic, payload);
                    }
                    if let Err(payload) = catch_unwind(AssertUnwindSafe(|| drop(consumer.poll()))) {
                        record(&mut panic, payload);
                    }
                }
            };
            // SAFETY: as above; the access ends before the count is lowered.
            unsafe { self.consumer.write(drain) };
            missed = self.wip.fetch_sub(missed, Ordering::AcqRel) - missed;
            if missed == 0 {
                break;
            }
        }
        if let Some(payload) = panic {
            if std::thread::panicking() {
                // A `Slot` dropped while its thread unwinds drains here, and a second panic would abort the process.
                log::error!("an entry failed to conclude while the thread was already panicking");
            } else {
                resume_unwind(payload);
            }
        }
    }
}

/// Keeps the first panic of a drain to resume, and logs every one: the later ones would otherwise vanish.
fn record(
    first: &mut Option<Box<dyn std::any::Any + Send>>,
    payload: Box<dyn std::any::Any + Send>,
) {
    let message = payload
        .downcast_ref::<&str>()
        .map(|message| (*message).to_owned())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "a panic with a payload that is not a string".to_owned());
    log::error!("an entry failed to conclude: {message}");
    first.get_or_insert(payload);
}

/// An entry that carries a value from the thread that completes it to the function that concludes it.
pub struct Ticket<T> {
    state: AtomicU8,
    /// Written once by the holder before `state` is stored `READY`, taken once by the concluding thread after it
    /// loads `READY`.
    value: Owned<Option<T>>,
}

// SAFETY: the value is written before the state word (release) and taken after it (acquire), by one thread each,
// and taken once (the take changes the state with a compare-and-set).
unsafe impl<T: Send> Send for Ticket<T> {}
// SAFETY: as above.
unsafe impl<T: Send> Sync for Ticket<T> {}

impl<T> fmt::Debug for Ticket<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ticket").finish_non_exhaustive()
    }
}

impl<T> Ticket<T> {
    /// A pending ticket.
    pub fn new() -> Self {
        Self {
            state: AtomicU8::new(PENDING),
            value: Owned::new(None),
        }
    }

    /// Completes the ticket with `value`. Only the ticket's holder does, once.
    fn complete(&self, value: T) {
        // SAFETY: the holder is the only writer, and the concluding thread reads only after it sees `READY`.
        unsafe { self.value.write(|slot| *slot = Some(value)) };
        self.state.store(READY, Ordering::Release);
    }

    fn abandon(&self) {
        self.state.store(ABANDONED, Ordering::Release);
    }

    /// Makes a concluded ticket pending again (its value is already taken). Only the concluding thread does, once,
    /// before it hands the ticket to the pool.
    fn reset(&self) {
        self.state.store(PENDING, Ordering::Release);
    }

    /// The value of a completed ticket, once; `None` for an abandoned or pending one, or after the take.
    pub fn take(&self) -> Option<T> {
        self.state
            .compare_exchange(READY, TAKEN, Ordering::Acquire, Ordering::Relaxed)
            .ok()?;
        // SAFETY: the value was written before `READY` (acquired above), and the compare-and-set let one caller in.
        unsafe { self.value.write(Option::take) }
    }
}

impl<T> Default for Ticket<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> Entry for Ticket<T> {
    fn ready(&self) -> bool {
        self.state.load(Ordering::Acquire) != PENDING
    }
}

/// A shared entry is an entry: callers pool their entries behind an `Arc` and offer clones of the handle.
impl<E: Entry + ?Sized> Entry for Arc<E> {
    fn ready(&self) -> bool {
        (**self).ready()
    }
}

/// A capacity [`Sequencer::ordered_with_capacity`] refused, with the `emit` the caller passed, unused.
pub struct TicketsRefused<F> {
    /// Why the capacity was refused.
    pub capacity: PoolCapacityError,
    /// The function the caller passed, exactly as passed.
    pub emit: F,
}

impl<F> fmt::Debug for TicketsRefused<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TicketsRefused")
            .field("capacity", &self.capacity)
            .finish_non_exhaustive()
    }
}

/// The tickets an [`ordered`](Sequencer::ordered) sequencer keeps for reuse unless told otherwise. Set the capacity to
/// about the number of slots in flight at once: fewer makes `register` allocate, more holds idle tickets.
pub const DEFAULT_TICKETS: usize = 64;

impl<T: Send + 'static> Sequencer<Arc<Ticket<T>>> {
    /// A sequencer of tickets that hands each completed value to `emit`, in offer order; abandoned tickets pass. It
    /// keeps up to [`DEFAULT_TICKETS`] concluded tickets for [`register`](Self::register) to reuse.
    pub fn ordered(emit: impl Fn(T) + Send + Sync + 'static) -> Arc<Self> {
        match Self::ordered_with_capacity(emit, DEFAULT_TICKETS) {
            Ok(sequencer) => sequencer,
            Err(_) => unreachable!("the default ticket capacity is valid"),
        }
    }

    /// Like [`ordered`](Self::ordered), keeping up to `tickets` concluded tickets for reuse (rounded up to a power of
    /// two). A concluded ticket that finds the pool full is dropped. Refuses `0` and a capacity above
    /// [`MAX_CAPACITY`](euhedral_data_structures::pool::MAX_CAPACITY); the refusal hands `emit` back unused.
    pub fn ordered_with_capacity<F: Fn(T) + Send + Sync + 'static>(
        emit: F,
        tickets: usize,
    ) -> Result<Arc<Self>, TicketsRefused<F>> {
        let pool = match SharedPool::with_capacity(tickets) {
            Ok(pool) => pool,
            Err(capacity) => return Err(TicketsRefused { capacity, emit }),
        };
        let tickets = pool.recycler();
        Ok(Self::build(
            move |ticket: &Arc<Ticket<T>>| {
                let value = ticket.take();
                // The ticket is pending and pooled before `emit` runs, so a panicking `emit` cannot lose it.
                ticket.reset();
                let _ = PoolRecycler::recycle(&tickets, ticket.clone());
                if let Some(value) = value {
                    emit(value);
                }
            },
            Some(pool),
        ))
    }

    /// Offers a ticket (a concluded one when the pool has it, else a new one) and returns its holder's handle. A
    /// caller that pools its entries offers them itself.
    pub fn register(self: &Arc<Self>) -> Slot<T> {
        let ticket = self
            .tickets
            .as_ref()
            .and_then(SharedPool::take)
            .unwrap_or_else(|| Arc::new(Ticket::new()));
        self.offer(ticket.clone());
        Slot {
            held: Some(Held {
                ticket,
                sequencer: self.clone(),
            }),
        }
    }
}

/// A sequencer of tickets.
type TicketOrder<T> = Sequencer<Arc<Ticket<T>>>;

/// The holder's handle to a [`Ticket`] in a sequencer's order. Complete it or abandon it; dropping it abandons it, so
/// a frame that dies holding one does not stall the order (an entry of the caller's own type has no such guarantee).
///
/// A slot keeps its sequencer alive (an `Arc`): without a collector, a completion on another thread must not outlive
/// the order it writes to.
pub struct Slot<T: Send + 'static> {
    held: Option<Held<T>>,
}

/// What a slot holds until it is completed or abandoned.
struct Held<T: Send + 'static> {
    ticket: Arc<Ticket<T>>,
    sequencer: Arc<TicketOrder<T>>,
}

impl<T: Send + 'static> fmt::Debug for Slot<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Slot").finish_non_exhaustive()
    }
}

impl<T: Send + 'static> Slot<T> {
    /// The value for this position; concluded once every earlier entry concluded.
    pub fn complete(mut self, value: T) {
        if let Some(Held { ticket, sequencer }) = self.held.take() {
            ticket.complete(value);
            sequencer.drain();
        }
    }

    /// This position has nothing to conclude (its frame was killed).
    pub fn abandon(mut self) {
        self.finish_abandoned();
    }

    fn finish_abandoned(&mut self) {
        if let Some(Held { ticket, sequencer }) = self.held.take() {
            ticket.abandon();
            sequencer.drain();
        }
    }
}

impl<T: Send + 'static> Drop for Slot<T> {
    fn drop(&mut self) {
        self.finish_abandoned();
    }
}

/// Ports of the reference tests of the in-order conclusion: results concluded in offer order after out-of-order
/// execution, a completion waiting for the lowest outstanding one, killed frames passed, a drain that never recurses,
/// a failing conclusion that does not stop the drain, and completions from many threads.
#[cfg(all(test, not(loom)))]
#[path = "../tests/unit/sequencer.rs"]
mod tests;

/// Offers racing a drain, and completions racing each other, under every interleaving the memory model allows. The
/// order queue is not modelled: its core (`euhedral-data-structures` `queues/core.rs`) uses `std` atomics, so an offer or a
/// poll runs as one step between the model's own atomics, and the model assumes the queue is a linearizable
/// multi-producer queue (its own tests cover that).
#[cfg(all(loom, test))]
mod loom_tests {
    use super::*;
    use loom::sync::Mutex;
    use loom::thread;

    fn model_sequencer() -> (Arc<Sequencer<Arc<Ticket<u32>>>>, Arc<Mutex<Vec<u32>>>) {
        let out = Arc::new(Mutex::new(Vec::new()));
        let sink = out.clone();
        let sequencer = Sequencer::ordered(move |value| sink.lock().unwrap().push(value));
        (sequencer, out)
    }

    // The holder of the first entry completes it while another thread offers a second entry and completes that: the
    // offer and the two drains race, and the entries conclude once each, in offer order, with nothing left behind.
    //
    // The tickets are made before the threads start: the order queue is not modelled, so a ticket made on one thread
    // and found in the queue by another would look unpublished to the checker. Each ticket's value and state, which
    // are modelled, are written by the thread that completes it and read by the one that concludes it.
    #[test]
    fn loom_an_offer_racing_a_drain_concludes_every_entry_once_in_order() {
        loom::model(|| {
            let (sequencer, out) = model_sequencer();
            let (first, second) = (Arc::new(Ticket::new()), Arc::new(Ticket::new()));
            sequencer.offer(first.clone());
            let other = {
                let (sequencer, second) = (sequencer.clone(), second.clone());
                thread::spawn(move || {
                    sequencer.offer(second.clone());
                    second.complete(2);
                    sequencer.drain();
                })
            };
            first.complete(1);
            sequencer.drain();
            other.join().unwrap();
            assert_eq!(*out.lock().unwrap(), [1, 2]);
            assert!(sequencer.is_empty(), "no entry is left behind a drain");
        });
    }

    // Two completions race on entries offered in order: whichever drains concludes both, in order, once.
    #[test]
    fn loom_two_completions_conclude_in_order_whoever_drains() {
        loom::model(|| {
            let (sequencer, out) = model_sequencer();
            let (a, b) = (sequencer.register(), sequencer.register());
            let t = thread::spawn(move || b.complete(2));
            a.complete(1);
            t.join().unwrap();
            assert_eq!(*out.lock().unwrap(), [1, 2]);
            assert!(sequencer.is_empty());
        });
    }

    // An abandoned slot (dropped) races a completion behind it.
    #[test]
    fn loom_a_dropped_slot_never_stalls_the_order() {
        loom::model(|| {
            let (sequencer, out) = model_sequencer();
            let (a, b) = (sequencer.register(), sequencer.register());
            let t = thread::spawn(move || drop(a));
            b.complete(2);
            t.join().unwrap();
            assert_eq!(*out.lock().unwrap(), [2]);
            assert!(sequencer.is_empty());
        });
    }
}
