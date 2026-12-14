//! Owned stream trait, enqueue trait, raw stream loan, and retirement tickets.

use std::any::Any;
use std::marker::PhantomData;
use std::sync::Arc;
use std::time::Duration;

use euhedral_graph::{LaneId, Marker, QueueId, RetireSlot, Timeline};

use crate::{Gpu, GpuError, Lane, LaneStream, RetireNotify, Span};

/// Status of a retirement that never reached the device because the device was poisoned or
/// declared dead first.
pub const POISONED_STATUS: i32 = -1;

/// Single-owner submitter of one ordered queue of device work and a lane of a `LanePool`.
///
/// `Send` and not `Sync`: every enqueuing method takes `&mut self`. An owned `Stream` cannot be
/// reopened on an existing lane once opened or dropped; when multiple workers, sessions, or
/// overlapping runtimes submit to the same lane, use a shared [`Lane`] via
/// [`open_shared_lanes`](crate::open_shared_lanes) or [`Stream::shared`] instead. Dropping a
/// submitter is a shutdown call that waits for the stream's work and armed callbacks to finish;
/// drop it on a lifecycle stop path rather than inside a frame.
pub trait Stream: Send + Sized + 'static {
    type Gpu: Gpu<Stream = Self>;
    type Enqueue<'a>: Enqueue<Kernel = <Self::Gpu as Gpu>::Kernel>;
    /// Shared handle over this stream's queue (`Send + Sync`).
    type Lane: Lane<Gpu = Self::Gpu>;

    fn gpu(&self) -> &Arc<Self::Gpu>;

    fn lane(&self) -> LaneId;

    /// Stream identity stamped on its markers and tickets, matching its queue's `Timeline::id`.
    fn id(&self) -> QueueId;

    /// Shared read-only query side of this stream.
    fn queue(&self) -> Arc<dyn Timeline>;

    /// Shared submit and query handle for multi-worker access. Keeps the underlying device queue
    /// alive until the last handle drops.
    fn shared(&self) -> Arc<Self::Lane>;

    /// Runs `f` with the stream selected for every operation; the stream cannot be re-entered from
    /// inside `f`.
    ///
    /// ```compile_fail,E0499
    /// use euhedral_gpu::fake::FakeGpu;
    /// use euhedral_gpu::{Gpu, Stream, StreamOptions};
    ///
    /// let gpu = FakeGpu::new();
    /// let (_pool, mut streams) = gpu.open_lanes(&["a"], StreamOptions::default()).unwrap();
    /// let stream = &mut streams[0];
    /// stream.submit(|_| stream.mark().map(|_| ())).unwrap();
    /// ```
    fn submit<R>(
        &mut self,
        f: impl FnOnce(&mut Self::Enqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError>;

    /// Waits for work and callbacks submitted so far to finish. Shutdown aid only.
    fn quiesce(&mut self) {}

    /// Records a marker after the work submitted so far. Returns `Err(GpuError::Busy)` when no
    /// marker slot is free without waiting.
    fn mark(&mut self) -> Result<Marker, GpuError>;

    /// Orders later work on this stream behind `marker` on the device (`cuStreamWaitEvent` on CUDA)
    /// without waiting on the host.
    ///
    /// Accepts only markers from lanes opened in the same [`Gpu::open_lanes`],
    /// [`Gpu::open_lanes_at`], or [`open_shared_lanes`](crate::open_shared_lanes) call; returns
    /// `Err(GpuError::Invalid)` for markers never issued, from other pools, or from foreign
    /// host-advanced `Timeline`s (wait on the host instead, such as `EdgeKind::Completion` in
    /// `StageGraph`). To order external GPU library work on the device, open that stream in the
    /// same call and lend it via [`LaneStream::raw_stream`].
    fn await_marker(&mut self, marker: Marker) -> Result<(), GpuError>;

    /// Arms a retirement after work submitted so far whose callback fills `slot`, returning its
    /// sequence number on this stream.
    ///
    /// Does not release values kept via [`Enqueue::keep`]; use [`retire_into`](crate::retire_into)
    /// to receive a [`RetireTicket`] and confirm it. A device already observed poisoned fills
    /// `slot` immediately with [`POISONED_STATUS`].
    fn arm_retirement_into(&mut self, slot: &Arc<RetireSlot>) -> Result<u64, GpuError>;

    /// Arms a retirement after work submitted so far whose callback invokes `notify`, returning
    /// its sequence number on this stream.
    ///
    /// A device already observed poisoned invokes `notify.notify(POISONED_STATUS)` immediately. If
    /// arming fails, nothing is armed and `notify` is not invoked.
    fn arm_retirement_notify(&mut self, notify: Arc<dyn RetireNotify>) -> Result<u64, GpuError>;

    /// Opens a timed span recording the start behind work submitted so far.
    fn span_begin(&mut self) -> Result<Span, GpuError> {
        Err(GpuError::Invalid("this stream keeps no timed spans".into()))
    }

    /// Closes `span` behind work submitted since [`span_begin`](Self::span_begin).
    fn span_end(&mut self, span: Span) -> Result<(), GpuError> {
        let _ = span;
        Err(GpuError::Invalid("this stream keeps no timed spans".into()))
    }

    /// Polls a closed span for its elapsed device duration without waiting; releases the slot once
    /// read.
    fn span_poll(&mut self, span: Span) -> Result<Option<Duration>, GpuError> {
        let _ = span;
        Err(GpuError::Invalid("this stream keeps no timed spans".into()))
    }

    /// Releases a span slot immediately without reading its duration.
    fn span_cancel(&mut self, span: Span) -> Result<(), GpuError> {
        let _ = span;
        Err(GpuError::Invalid("this stream keeps no timed spans".into()))
    }

    /// Settles `ticket`, releasing values kept for retirements through `ticket.seq()` (except on
    /// [`POISONED_STATUS`]) and returning any device error. Never panics.
    ///
    /// A ticket from another stream returns `Some(GpuError::Invalid)` and releases nothing.
    fn confirm_retired(&mut self, ticket: RetireTicket) -> Option<GpuError>;
}

/// Checks pitched copy geometry and returns `(dst_span, src_span)` in bytes (`(0, 0)` when empty).
pub fn check_pitched(
    dst_pitch: usize,
    src_pitch: usize,
    row_bytes: usize,
    rows: usize,
) -> Result<(usize, usize), GpuError> {
    if dst_pitch < row_bytes || src_pitch < row_bytes {
        return Err(GpuError::Invalid(format!(
            "a pitched copy's row pitch ({dst_pitch} for the destination, {src_pitch} for the source) is shorter than its row ({row_bytes} bytes)"
        )));
    }
    let span = |pitch: usize| {
        (rows - 1)
            .checked_mul(pitch)
            .and_then(|n| n.checked_add(row_bytes))
            .ok_or_else(|| {
                GpuError::Invalid(format!(
                    "a pitched copy of {rows} rows of {row_bytes} bytes at pitch {pitch} overflows the address range"
                ))
            })
    };
    if rows == 0 || row_bytes == 0 {
        return Ok((0, 0));
    }
    Ok((span(dst_pitch)?, span(src_pitch)?))
}

/// Backend driver stream handle lent for the duration of a submission closure.
///
/// Borrows the enqueue handle and is `!Send + !Sync`, so it cannot escape the closure or calling
/// thread:
///
/// ```compile_fail,E0521
/// use euhedral_gpu::fake::FakeGpu;
/// use euhedral_gpu::{Lane, LaneStream, LaneEnqueue, open_shared_lanes, StreamOptions};
///
/// let gpu = FakeGpu::new();
/// let lanes = open_shared_lanes(&gpu, &[("a", StreamOptions::default())]).unwrap();
/// let lane = lanes.pool.lane(euhedral_graph::LaneId(0)).unwrap();
/// let mut kept = None;
/// lane.submit(|q| { kept = q.raw_stream(); Ok(()) }).unwrap();
/// ```
///
/// ```compile_fail,E0277
/// use euhedral_gpu::fake::FakeGpu;
/// use euhedral_gpu::{Lane, LaneStream, open_shared_lanes, StreamOptions};
///
/// let gpu = FakeGpu::new();
/// let lanes = open_shared_lanes(&gpu, &[("a", StreamOptions::default())]).unwrap();
/// let lane = lanes.pool.lane(euhedral_graph::LaneId(0)).unwrap();
/// lane.submit(|q| {
///     let raw = q.raw_stream().unwrap();
///     std::thread::scope(|s| { s.spawn(move || drop(raw)); });
///     Ok(())
/// }).unwrap();
/// ```
#[derive(Debug)]
pub struct RawStream<'a, R> {
    raw: R,
    _lent: PhantomData<(&'a (), *const ())>,
}

impl<R: Copy> RawStream<'_, R> {
    /// Wraps a backend stream handle lent for the duration of a submission closure.
    pub fn new(raw: R) -> Self {
        Self {
            raw,
            _lent: PhantomData,
        }
    }

    /// Returns the backend's stream handle (CUDA: `CuStream`) to pass to a library call.
    pub fn as_raw(&self) -> R {
        self.raw
    }
}

/// Operations on an owned stream or a recurring sequence pass, adding value retention to
/// [`LaneStream`].
pub trait Enqueue: LaneStream {
    /// Keeps `value` alive until the next retirement armed on this stream is confirmed (or adds it
    /// to the caller's [`GraphHold`](crate::GraphHold) in [`Lane::submit_held`]).
    fn keep(&mut self, value: Box<dyn Any + Send>);

    /// Like [`keep`](Self::keep), invoking `make` only when values are retained (skipped during
    /// probe and update passes).
    fn keep_with<T: Any + Send>(&mut self, make: impl FnOnce() -> T)
    where
        Self: Sized,
    {
        self.keep(Box::new(make()));
    }
}

/// Completed retirement identity and backend status for [`Stream::confirm_retired`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetireTicket {
    stream: QueueId,
    lane: LaneId,
    seq: u64,
    status: i32,
}

impl RetireTicket {
    /// Constructs a retirement ticket for a custom [`Stream`] backend.
    pub fn new(stream: QueueId, lane: LaneId, seq: u64, status: i32) -> Self {
        Self {
            stream,
            lane,
            seq,
            status,
        }
    }

    /// Identity (`Timeline::id`) of the stream that armed the retirement.
    pub fn stream(&self) -> QueueId {
        self.stream
    }

    /// Lane id of the stream that armed the retirement.
    pub fn lane(&self) -> LaneId {
        self.lane
    }

    /// Monotonic retirement sequence number on its stream.
    pub fn seq(&self) -> u64 {
        self.seq
    }

    /// `0` on success, a non-zero backend error code on fault, or [`POISONED_STATUS`].
    pub fn status(&self) -> i32 {
        self.status
    }

    /// Returns `true` when the retirement completed with status `0`.
    pub fn ok(&self) -> bool {
        self.status == 0
    }
}
