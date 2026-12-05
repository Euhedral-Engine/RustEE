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

use std::any::Any;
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
pub type RetirePool<S> = WorkPool<Parcel<S>, Continuation<S>>;

type Then<S> = Box<dyn FnOnce(S, Box<dyn Any + Send>, RetireTicket, &Arc<RetirePool<S>>) + Send>;

/// What a retirement carries: the stream, its state and the continuation. Opaque: [`retire_into_with`] makes it.
pub struct Parcel<S: Stream> {
    stream: S,
    state: Box<dyn Any + Send>,
    then: Then<S>,
    seq: u64,
    /// The lane's marker issued when the retirement was armed: the continuation waits behind it.
    issued: u64,
    slot: Arc<RetireSlot>,
    pool: Weak<RetirePool<S>>,
    dead_letters: Option<DeadLetterHandle>,
}

impl<S: Stream> std::fmt::Debug for Parcel<S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Parcel")
            .field("seq", &self.seq)
            .finish_non_exhaustive()
    }
}

/// The frame of a retirement's continuation. It waits in its pool's heap for the retirement, and runs on a lattice
/// worker once the device's callback arrived, or the user's health check declared the device dead. Made by the pool
/// of [`retire_pool_spec`]; opaque.
pub struct Continuation<S: Stream> {
    lanes: Arc<LanePool>,
    parcel: Option<Parcel<S>>,
}

impl<S: Stream> Continuation<S> {
    fn frame(lanes: Arc<LanePool>, id_hash: u64, parcel: Parcel<S>) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(id_hash),
            Self {
                lanes,
                parcel: Some(parcel),
            },
        )
    }
}

impl<S: Stream> std::fmt::Debug for Continuation<S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Continuation")
            .field("pending", &self.parcel.is_some())
            .finish()
    }
}

impl<S: Stream> Frame for Continuation<S> {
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

impl<S: Stream> Deferrable for Continuation<S> {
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

impl<S: Stream> Drop for Continuation<S> {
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
pub fn retire_pool_spec<S: Stream>(
    lanes: &Arc<LanePool>,
    partitions: usize,
) -> WorkPoolSpec<Parcel<S>, Continuation<S>> {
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
/// of the pool's lanes, or the pool is complete. So does arming that fails. A `complete` on another thread racing this
/// call may refuse it after arming; the stream still comes back, and the armed retirement fills a slot nobody reads.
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
    pool: &Arc<RetirePool<S>>,
    dead_letters: Option<&DeadLetterHandle>,
    then: impl FnOnce(S, T, RetireTicket, &Arc<RetirePool<S>>) + Send + 'static,
) -> Result<(), RetireError<S, T>> {
    let slot = Arc::new(RetireSlot::new());
    let parcel = Parcel {
        stream,
        state: Box::new(state),
        then: Box::new(move |stream, state, ticket, pool| then(stream, unbox(state), ticket, pool)),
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
    pool.offer(partition, frame).map_err(|frame| {
        refuse(
            frame,
            GpuError::Invalid("the continuation pool has completed".into()),
        )
    })
}

fn unbox<T: 'static>(state: Box<dyn Any + Send>) -> T {
    match state.downcast::<T>() {
        Ok(state) => *state,
        Err(_) => unreachable!("the state was boxed from this type"),
    }
}

/// Takes the stream and state back out of a frame that was not offered, with the error that refused it.
fn refuse<S: Stream, T: 'static>(
    mut frame: TypedFrame<Continuation<S>>,
    error: GpuError,
) -> RetireError<S, T> {
    let Some(parcel) = frame.parts_mut().1.parcel.take() else {
        unreachable!("a frame not run holds its parcel");
    };
    RetireError {
        stream: parcel.stream,
        state: unbox(parcel.state),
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
