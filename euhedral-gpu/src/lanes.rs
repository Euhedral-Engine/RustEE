//! Streams as lane sources: [`LaneSubmit`] for the backends' streams, and [`open_lane_sources`], which opens a device's
//! lanes as a pool with its intakes and one [`LaneSource`] per lane.
//!
//! A lane's submitter has one owner, the lane's source; the lattice serializes the source's `request` and `pull`, so
//! the stream is only ever used by one worker at a time, and nothing is locked. A pool of several backends is built
//! with `LanePoolBuilder`, [`Gpu::open_lanes_at`], `LaneIntakes::new` and `LaneSource::new` instead.

use std::sync::Arc;

#[cfg(any(feature = "fake", feature = "cuda"))]
use euhedral_graph::Retired;
use euhedral_graph::{
    LaneId, LaneIntakes, LanePool, LanePoolBuilder, LaneSource, LaneState, LaneSubmit, LaneWork,
};

use crate::{Gpu, GpuError, Lane, Stream, StreamOptions};

/// Why a stream looks at the device.
#[cfg_attr(
    not(any(feature = "fake", feature = "cuda")),
    allow(dead_code, reason = "the backends' streams use it")
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Probe {
    /// No callback arrived and retirements are outstanding: one look, at most every millisecond, when a marker is
    /// still to complete.
    Idle,
    /// A retirement arrived with status 0 (its ticket is already taken, so it may have been the last one in flight):
    /// one look, when a marker is still to complete.
    Confirm,
}

/// One lane to open: its name, how its stream is set up, and the state its source keeps.
#[derive(Clone, Debug)]
pub struct LaneSpec<X> {
    pub name: String,
    pub options: StreamOptions,
    pub state: X,
}

/// The lanes [`open_lane_sources`] opened.
pub struct OpenedLanes<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> {
    pub pool: Arc<LanePool>,
    pub intakes: Arc<LaneIntakes<W>>,
    /// Lane `i`'s source is `sources[i]`.
    pub sources: Vec<Arc<LaneSource<S, X, W>>>,
}

impl<S: LaneSubmit, X: LaneState, W: LaneWork<S, X>> std::fmt::Debug for OpenedLanes<S, X, W> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OpenedLanes")
            .field("lanes", &self.sources.len())
            .finish()
    }
}

/// Refuses the groups `LaneIntakes::new` would refuse, with its messages, before any stream is opened: the lanes are
/// `0..count`.
fn check_groups(count: usize, groups: &[&[LaneId]]) -> Result<(), GpuError> {
    if groups.len() > usize::from(u16::MAX) + 1 {
        return Err(GpuError::Invalid(format!(
            "{} groups: at most 65536 are allowed",
            groups.len()
        )));
    }
    let mut listed = vec![false; count];
    for lane in groups.iter().copied().flatten() {
        match listed.get_mut(usize::from(lane.0)) {
            None => {
                return Err(GpuError::Invalid(format!(
                    "lane {} is not a lane of the pool",
                    lane.0
                )));
            }
            Some(true) => {
                return Err(GpuError::Invalid(format!(
                    "lane {} is in two groups",
                    lane.0
                )));
            }
            Some(slot) => *slot = true,
        }
    }
    Ok(())
}

/// One pool of this device's lanes, its intakes and a source per lane (lane `i` is `lanes[i]`). `groups` lists the
/// lanes of each group that shares an intake. Lanes whose states differ in type share an enum `X`.
///
/// `Err(Invalid)` for no lanes, more than 64, a group lane that is not one of the lanes, or a lane in two groups.
pub fn open_lane_sources<G, X, W>(
    gpu: &Arc<G>,
    lanes: Vec<LaneSpec<X>>,
    groups: &[&[LaneId]],
) -> Result<OpenedLanes<G::Stream, X, W>, GpuError>
where
    G: Gpu,
    G::Stream: LaneSubmit<Error = GpuError>,
    X: LaneState,
    W: LaneWork<G::Stream, X>,
{
    if lanes.is_empty() || lanes.len() > 64 {
        return Err(GpuError::Invalid("a pool has 1 to 64 lanes".into()));
    }
    check_groups(lanes.len(), groups)?;
    let names: Vec<&str> = lanes.iter().map(|l| l.name.as_str()).collect();
    let options: Vec<StreamOptions> = lanes.iter().map(|l| l.options).collect();
    let mut builder = LanePoolBuilder::new();
    let first = builder.reserve(lanes.len());
    let streams = gpu.open_lanes_at(first, &names, &options)?;
    for stream in &streams {
        builder.set(Stream::lane(stream), Stream::queue(stream));
    }
    let pool = builder.build();
    let (intakes, inputs) = LaneIntakes::new(pool.clone(), groups)
        .map_err(|refused| GpuError::Invalid(refused.to_string()))?;
    let sources = streams
        .into_iter()
        .zip(lanes)
        .zip(inputs)
        .map(|((stream, spec), input)| {
            LaneSource::new(stream, spec.state, input, intakes.clone())
                .map_err(|refused| GpuError::Invalid(refused.to_string()))
        })
        .collect::<Result<_, _>>()?;
    Ok(OpenedLanes {
        pool,
        intakes,
        sources,
    })
}

/// A device's lanes as a typed pool that any worker submits to: [`StageCx::lane_handle`] of a stage graph on this pool is
/// the lane, and the stage submits to it from whichever worker runs it.
///
/// [`StageCx::lane_handle`]: euhedral_graph::StageCx::lane_handle
pub struct SharedLanes<L: Lane> {
    /// The typed pool: lane `i` is the `i`-th spec.
    pub pool: Arc<LanePool<L>>,
    /// The same lanes as query queues, for [`Completions`](euhedral_graph::Completions) and the intakes.
    /// A view of [`pool`](Self::pool): a `Completions` holds it only weakly, so hold it for as long as `pool`, or its
    /// markers are leaked while the lanes still live.
    pub queues: Arc<LanePool>,
}

impl<L: Lane> std::fmt::Debug for SharedLanes<L> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SharedLanes")
            .field("lanes", &self.pool.len())
            .finish()
    }
}

/// Opens a device's lanes as one typed pool of shared lanes, `lanes[i]` as lane `i` (1 to 64). The streams'
/// owners are dropped at once: each lane keeps its driver stream until the last handle goes.
///
/// `Err(Invalid)` for no lanes or more than 64.
pub fn open_shared_lanes<G: Gpu>(
    gpu: &Arc<G>,
    lanes: &[(&str, StreamOptions)],
) -> Result<SharedLanes<<G::Stream as Stream>::Lane>, GpuError> {
    if lanes.is_empty() || lanes.len() > 64 {
        return Err(GpuError::Invalid("a pool has 1 to 64 lanes".into()));
    }
    let names: Vec<&str> = lanes.iter().map(|(name, _)| *name).collect();
    let options: Vec<StreamOptions> = lanes.iter().map(|(_, options)| *options).collect();
    let streams = gpu.open_lanes_at(LaneId(0), &names, &options)?;
    let handles = streams.iter().map(Stream::shared).collect();
    drop(streams);
    let pool = Arc::new(LanePool::typed(handles));
    let queues = pool.as_queues();
    Ok(SharedLanes { pool, queues })
}

/// `LaneSubmit` for a backend's stream: the methods delegate to the stream's own, with fully qualified calls.
#[cfg(any(feature = "fake", feature = "cuda"))]
macro_rules! lane_submit {
    ($stream:ty, $raw:ty, |$s:ident| $raw_of:expr) => {
        impl LaneSubmit for $stream {
            type Error = GpuError;
            type Raw = $raw;

            fn lane(&self) -> LaneId {
                Stream::lane(self)
            }

            fn quiesce(&mut self) {
                Stream::quiesce(self)
            }

            fn id(&self) -> euhedral_graph::QueueId {
                Stream::id(self)
            }

            fn queue(&self) -> Arc<dyn euhedral_graph::DeviceQueue> {
                Stream::queue(self)
            }

            fn accepts(&self, marker: euhedral_graph::Marker) -> bool {
                self.owns_marker_lane(marker)
            }

            fn await_marker(&mut self, marker: euhedral_graph::Marker) -> Result<(), GpuError> {
                Stream::await_marker(self, marker)
            }

            /// A full marker ring (or a slot an awaiter holds) is `Ok(None)`: the lane source stalls the lane and
            /// marks the item at its next entry.
            fn mark(&mut self) -> Result<Option<euhedral_graph::Marker>, GpuError> {
                match Stream::mark(self) {
                    Ok(marker) => Ok(Some(marker)),
                    Err(GpuError::Busy) => Ok(None),
                    Err(error) => Err(error),
                }
            }

            fn arm_retirement(&mut self) -> Result<u64, GpuError> {
                // The retirement armed next gets the number the stream's retirement queue counts next.
                let seq = self.retire.next_seq();
                Stream::arm_retirement(self)?;
                Ok(seq)
            }

            /// When no callback has arrived and retirements are outstanding, the stream looks at the device once: a
            /// retirement behind a lane that faulted never gets its callback, and the look is what poisons the
            /// device so the rest are reported. A retirement that arrived with status 0 is confirmed with the same
            /// look, as Java's `confirmRetired` queries the completion event.
            fn poll_retired(&mut self) -> Option<Retired<GpuError>> {
                let ticket = match Stream::poll_retired(self) {
                    Some(ticket) => ticket,
                    None => {
                        self.probe_fault(Probe::Idle);
                        Stream::poll_retired(self)?
                    }
                };
                if ticket.ok() {
                    self.probe_fault(Probe::Confirm);
                }
                let failure = Stream::confirm_retired(self, ticket);
                Some(Retired {
                    seq: ticket.seq(),
                    failure,
                })
            }

            /// The count the stream's retirement callback bumps where it queues a retirement.
            fn retirement_events(&self) -> Option<Arc<std::sync::atomic::AtomicU64>> {
                Some(self.retire.events())
            }

            /// # Safety
            ///
            /// As [`LaneSubmit::raw`]: the caller enqueues only from inside an item of this lane, a mark afterwards
            /// covers the work, and the caller makes the backend's context current (for CUDA, `Device::enter`)
            /// before it calls driver functions with the handle.
            unsafe fn raw(&mut self) -> $raw {
                let $s = self;
                $raw_of
            }
        }
    };
}

#[cfg(feature = "cuda")]
lane_submit!(
    crate::cuda::CudaStream,
    euhedral_memory::cuda::CuStream,
    |s| s.raw
);

#[cfg(feature = "fake")]
lane_submit!(crate::fake::FakeStream, u64, |s| Stream::id(s).get());
