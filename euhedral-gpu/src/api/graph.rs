//! Recurring sequence capture and replay traits.

use std::fmt;

use euhedral_graph::Marker;

use crate::{Enqueue, Fingerprint, Gpu, GpuError, GraphHold, Kernel, Stream};

/// Recurring sequence of submissions over a fixed stream set, run as a recording, probe, or update.
pub trait Sequence {
    type Kernel: Kernel;
    type Enqueue<'a>: Enqueue<Kernel = Self::Kernel>;

    /// Submits operations on stream index `stream` of the sequence.
    fn submit(
        &mut self,
        stream: usize,
        f: impl FnOnce(&mut Self::Enqueue<'_>) -> Result<(), GpuError>,
    ) -> Result<(), GpuError>;

    /// Orders later work on `before` behind work submitted so far on `after`.
    fn order(&mut self, after: usize, before: usize) -> Result<(), GpuError>;

    /// Returns `true` if the body requested [`LaneStream::raw_stream`](crate::LaneStream::raw_stream)
    /// during this pass.
    fn library_stream_requested(&self) -> bool;
}

/// Recorded executable sequence of GPU operations.
///
/// `Send` and not `Sync`: replaying, updating, or re-recording takes `&mut self`.
pub trait Graph: Send + fmt::Debug + 'static {
    type Gpu: Gpu<Graph = Self>;

    /// Shape fingerprint of the recorded sequence.
    fn fingerprint(&self) -> Fingerprint;

    /// Number of kernel launches in the recording.
    fn launches(&self) -> usize;

    /// Replays the recording on owned `stream` with the arguments from the last update.
    ///
    /// Kept values are handed to `stream` and released when the next retirement armed after this
    /// call is confirmed.
    fn replay(&mut self, stream: &mut <Self::Gpu as Gpu>::Stream) -> Result<(), GpuError>;

    /// Replays the recording on shared `lane` after `waits`, adding kept values to `hold`.
    ///
    /// On CUDA, waits and `cuGraphLaunch` serialize exclusively on `lane` through its
    /// [`SubmitGate`](crate::SubmitGate). Returns `Err` with `hold` unchanged if validation,
    /// wait submission, or launch fails.
    fn replay_on(
        &mut self,
        lane: &<<Self::Gpu as Gpu>::Stream as Stream>::Lane,
        waits: &[Marker],
        hold: &mut GraphHold,
    ) -> Result<(), GpuError>;
}

/// Outcome of [`Gpu::rerecord`] and [`Gpu::rerecord_on`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rerecorded {
    /// The existing executable accepted the new recording in place.
    Updated,
    /// A new executable was instantiated.
    Instantiated,
}
