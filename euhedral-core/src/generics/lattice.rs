use crate::frames::{Failure, FrameBox};
use euhedral_data_structures::sync::Callback;
use std::any::Any;
use std::sync::Arc;

/// The bottom of a chain of lattices: something that attaches to a source.
pub trait LatticeTerminal: Send + Sync {
    /// Called when `upstream` attaches this terminal.
    fn add_upstream(&self, upstream: Arc<dyn LatticeSource>);
}

/// Where frames flow to.
pub trait LatticeReceiver: LatticeTerminal {
    /// Takes ownership of a frame the source pushes.
    fn push(&self, frame: FrameBox);

    /// The source has finished and will push nothing more.
    fn on_complete(&self);

    /// The source failed.
    fn on_error(&self, error: Failure);

    /// Runs `action` when no `pull` or `request` of the source this receiver serves is in progress,
    /// without waiting: at once if none is, otherwise on the worker that holds the source, after
    /// that worker has let it go. Actions run one at a time, in the order they were handed over,
    /// each exactly once.
    ///
    /// This is the lattice's own hand-off, for state that belongs to the source's attachment (the
    /// interceptor releasing the source it holds). A source's lifecycle calls do not use it: they set
    /// atomic state, and the source applies that state in its next `request` or `pull`. The default
    /// runs `action` at once: a receiver that is no lattice has the caller as the source's only
    /// driver.
    fn serialize(&self, action: Box<dyn FnOnce() + Send>) {
        action();
    }

    /// Internal fast-dispatch hook returning an erased `Arc` of a built-in receiver type.
    /// External implementations inherit the default `None` and dispatch through
    /// `dyn LatticeReceiver`.
    #[doc(hidden)]
    fn fast_receiver_erased(&self) -> Option<Box<dyn Any>> {
        None
    }
}

/// Where frames come from.
///
/// **`request` and `pull` do no heavy or high-frequency work.** They run at every visit of a worker. They assemble
/// frames, hand them out and push them, and a small continuation may run there: pop a ready frame, read a counter that
/// says whether work is due. Anything heavy (looking at a device or the operating system, finishing copies, a lock and
/// a system call, detaching sinks), or that would recur at the rate of the visits (querying every operation that waits),
/// is a frame's work, because a worker can only measure how long work takes when the frame comes back through its
/// executor, and that is how it sizes its batches and decides to idle or take part. A source with such work owns a *key frame* ([`KeySlot`](super::KeySlot)):
/// `request` pushes it to the downstream when the work is due and it is home, a worker runs its `execute`, and
/// its `recycle` sends it home. **No `push` is reachable from `pull`**: a `pull` runs on a worker that has entered
/// from a pull, and the downstream's push is for a `request`. A `pull` does not hand the key to its `consumer` either:
/// the pulling worker would run it through its executor while the source's handle is held, and the work behind a key is
/// long, so nothing else could take ready work from the source meanwhile. So a key leaves only through `request`'s push.
/// The key is a control frame, not part of the demand. A key that polls blind is
/// paced ([`KeyPacing`](super::KeyPacing)): it is not pushed at every visit while nothing ends. A worker takes a
/// handle as productive only if its last service issued frames: a request that issued none (the key was not due) shows
/// the handle empty, as a pull that finds none does, and a request that pushed the key shows it productive for that one
/// service, so a worker that sees only keys at their pacing parks between them.
///
/// **Only the lattice's workers call `request` and `pull`.** Work that comes from outside (a submitter, a completion
/// poller, another runtime) is offered into a queue the source owns, an MPSC the source's `pull` and `request` take
/// from on the workers' own visits, and the outside thread returns at once: it never calls `request` or `pull` to get
/// its work admitted. A call from outside is not served by anything that is waiting for it: it can find the source
/// held by a worker's `pull`, which pushes nothing and serves nothing, and then waits for the lattice's next `request`
/// of that source. (A test or a caller with no lattice may stand in for the worker, and drive a source by hand.)
pub trait LatticeSource: Send + Sync {
    /// Attaches the receiver this source pushes to. A source that tells the receiver about itself
    /// does so through [`LatticeTerminal::add_upstream`], passing this `Arc`.
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>);

    /// Hands up to `demand` frames straight to `consumer`, without pushing, and reports how many.
    ///
    /// The demand is not accumulated like [`request`](Self::request)'s, and no frame is made to meet
    /// it. The pull stops before the first frame for which `stop` is true, leaving that frame in the
    /// source. For a partitioned queue, this stops only that partition. The pull can still
    /// visit other partitions with the remaining demand.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64;

    /// Signals demand for `demand` more frames; `u64::MAX` means unbounded and `0` asks for nothing.
    /// The source may push during this call or later from another thread. Each push is a separate
    /// admission that uses whatever routing is live when that push begins: returning from `request`
    /// reserves nothing for frames pushed later. A source that pushes only later, from another thread, shows no issued
    /// frame at any request, so a worker reads its handle as empty each time (its frames still run from the caches;
    /// only the worker's participation changes).
    ///
    /// Only a worker calls it (see the trait's documentation). A `request` made while a `pull` of the same source holds
    /// it (from the pull's consumer, or from a caller that is not a worker) banks its demand and is not served by that pull: a pull pushes nothing, not even as it lets go. The source
    /// serves it at the lattice's next `request` of that source, which comes when a worker's whole cycle processed
    /// nothing (its cache included), and `request` returns nothing, so a caller cannot tell it was refused. Frames
    /// the source already holds are handed out by the pulls meanwhile.
    fn request(&self, demand: u64);

    /// Finishes the source.
    fn complete(&self);

    fn is_complete(&self) -> bool;

    /// Registers a callback for the source's completion notification. If the notification has already
    /// fired, the callback runs on the calling thread during registration. A registering thread that
    /// overlaps the notification can also run a previously stored callback, even if its own
    /// registration is refused.
    ///
    /// On normal return, a refusal returns `Err(callback)` untouched. It can occur while another
    /// callback is stored or being registered, or if the source does not report completion. The default
    /// implementation refuses every registration.
    ///
    /// Thread safe in sources that override it. Callbacks must handle their own panics and must not wait.
    fn on_complete(&self, callback: Callback) -> Result<(), Callback> {
        Err(callback)
    }

    /// Internal fast-dispatch hook returning an erased `Arc` of a built-in source type.
    /// External implementations inherit the default `None` and dispatch through
    /// `dyn LatticeSource`.
    #[doc(hidden)]
    fn fast_source_erased(&self) -> Option<Box<dyn Any>> {
        None
    }
}

/// A stage that frames flow through, between a source and a receiver.
pub trait LatticeInterceptor: LatticeSource + LatticeReceiver {
    /// Called when `upstream` is chained in front of this interceptor. The default ignores it.
    fn add_upstream_interceptor(&self, upstream: Arc<dyn LatticeInterceptor>) {
        let _ = upstream;
    }

    /// Chains `downstream` behind this interceptor. The default ignores it.
    fn add_downstream_interceptor(self: Arc<Self>, downstream: Arc<dyn LatticeInterceptor>) {
        let _ = downstream;
    }
}

#[cfg(test)]
#[path = "../../tests/unit/generics/lattice.rs"]
mod tests;
