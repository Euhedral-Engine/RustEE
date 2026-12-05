//! Retirement into a work pool.
//!
//! The backend's callback only fills a [`RetireSlot`] with the retirement's status: it runs no user code, and nothing
//! polls. The continuation waits in a work pool and runs on a lattice worker once its slot is filled or the user's
//! health check declared the device dead.
//!
//! **Device-error contract.** A retirement on the stream that faulted gets exactly one status: `0` on success, or the
//! backend's non-zero device error status. A retirement behind another lane's fault may get none: the user's health
//! check finds the fault and calls [`LanePool::declare_dead`], which ends the wait with [`POISONED_STATUS`]. Both the
//! CUDA backend (via `cuStreamAddCallback`) and the fake backend uphold this contract.

#![cfg_attr(
    not(any(feature = "fake", feature = "cuda")),
    allow(dead_code, reason = "the retirement numbers are used by the backends")
)]

use euhedral_core::frames::{Frame, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::LatticeSource as _;
use euhedral_core::impls::FrameFactory;
use euhedral_core::ingest::{DeadLetterHandle, DeadLetterReason};
use euhedral_graph::{Clock, Deferrable, LanePool, RetireSlot, Wait, WorkPool, WorkPoolSpec};

use std::sync::{Arc, Weak};
use std::time::Instant;

use crate::{GpuError, POISONED_STATUS, RetireTicket, Stream};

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
    /// The pool let the frame go unrun.
    stranded: bool,
}

impl<S: Stream, T: Send + 'static> Continuation<S, T> {
    fn frame(lanes: Arc<LanePool>, id_hash: u64, parcel: Parcel<S, T>) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(id_hash),
            Self {
                lanes,
                parcel: Some(parcel),
                stranded: false,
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
    fn stranded(&mut self) {
        self.stranded = true;
    }

    fn wait(&self) -> Option<Wait> {
        self.parcel.as_ref().map(|parcel| Wait::Timeline {
            timeline: usize::from(parcel.stream.lane().0),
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
    /// A continuation that never ran (its pool was completed, or its pool was gone) goes to
    /// its dead-letter handle in a fresh frame that carries no handle: the handler runs on a lattice worker, and a
    /// handler that drops its letter drops the stream there and sends nothing again. A handle whose queue completed
    /// leaks the letter. Without a handle the parcel is dropped here, unless the pool let the frame go unrun while its
    /// retirement has not arrived: dropping the stream waits for the device, so the parcel is leaked.
    fn drop(&mut self) {
        let Some(mut parcel) = self.parcel.take() else {
            return;
        };
        let Some(handle) = parcel.dead_letters.take() else {
            if self.stranded && !parcel.slot.arrived() {
                std::mem::forget(parcel);
            }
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
/// of the pool's lanes, or the pool is complete. So does arming that fails. A `complete` on another thread that lands after these
/// checks does not refuse the call: it returns `Ok`, and the continuation goes the way of any other stranded one (see
/// below), so complete a pool only once its chains ended.
///
/// A continuation behind a fault of another lane never gets its callback: the user's health check finds the fault and
/// calls [`LanePool::declare_dead`], and the continuation runs with [`POISONED_STATUS`], which
/// [`Stream::confirm_retired`] reports as [`GpuError::DeclaredDead`]. A continuation that never runs because its pool
/// was completed or dropped goes to `dead_letters`, whose handler runs on
/// a lattice worker; without a handle it is dropped, or leaked if the pool let it go unrun before its retirement arrived. **Dropping a submitter is a shutdown call** (it waits for the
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
    let known = lanes
        .lane(lane)
        .ok()
        .filter(|known| known.id() == parcel.stream.id());
    let Some(known) = known else {
        let reason = "the stream's lane is not one of the continuation pool's lanes";
        return Err(refuse(frame, GpuError::Invalid(reason.into())));
    };
    if pool.sources()[partition].is_complete() {
        let reason = "the continuation pool has completed";
        return Err(refuse(frame, GpuError::Invalid(reason.into())));
    }
    parcel.seq = match parcel.stream.arm_retirement_into(&slot) {
        Ok(seq) => seq,
        Err(error) => return Err(refuse(frame, error)),
    };
    parcel.issued = known.issued();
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

/// The numbers of the retirements a stream has armed: the n-th armed gets `n`, which its ticket and the values kept for
/// it carry.
#[derive(Debug, Default)]
pub(crate) struct Retirements {
    next: u64,
}

impl Retirements {
    /// Numbers a retirement armed now.
    pub(crate) fn handoff(&mut self) -> u64 {
        self.next += 1;
        self.next - 1
    }

    /// The number the next retirement armed gets.
    pub(crate) fn next_seq(&self) -> u64 {
        self.next
    }
}
