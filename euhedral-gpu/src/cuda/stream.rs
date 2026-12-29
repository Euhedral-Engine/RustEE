//! CUDA streams as device lanes: an event ring behind `Timeline::completed`, device-side awaits, and enqueueing.

use std::sync::Arc;
use std::time::Duration;

use euhedral_graph::{FailureDomain, LaneControl, LaneId, Marker, QueueId, RetireSlot, Timeline};
use euhedral_memory::cuda::{CuEvent, CuStream, Device, STREAM_NON_BLOCKING};

use crate::event_pool::{EventPool, EventQuery, SlotReservation};
use crate::lanes::SubmitGate;
use crate::lanes::kept::Kept;
use crate::lanes::spans::{Span, SpanBook};
use crate::retire::Retirements;
use crate::{
    GpuError, POISONED_STATUS, RetireNotify, RetireTicket, Stream, StreamOptions, StreamPriority,
};

use super::{CudaEnqueue, CudaGpu, from_cuda};

/// `CU_EVENT_DISABLE_TIMING`: the events only mark completion.
const EVENT_DISABLE_TIMING: u32 = 2;
/// `CU_EVENT_DEFAULT`: events that keep their time stamp, for spans.
const EVENT_DEFAULT: u32 = 0;
/// `CUDA_ERROR_NOT_READY`, from `cuEventQuery` while the work before the event runs.
const NOT_READY: i32 = 600;

/// A lane's marker events managed by an [`EventPool`].
#[derive(Debug)]
pub(crate) struct LaneRing {
    /// The identity of the stream this ring belongs to, stamped on its markers.
    id: QueueId,
    device: Arc<Device>,
    events: Vec<CuEvent>,
    /// Slot reservation, sequence publication, completion tracking, and awaiter pins.
    pool: EventPool,
}

// SAFETY: events of the primary context, which any thread may record and query with the context current; the event pool
// is thread safe.
unsafe impl Send for LaneRing {}
// SAFETY: as above.
unsafe impl Sync for LaneRing {}

impl LaneRing {
    fn new(id: QueueId, device: &Arc<Device>, markers: u32) -> Result<Self, GpuError> {
        let pool = EventPool::new(markers as usize)?;
        let _c = device.enter().map_err(from_cuda)?;
        let f = &device.driver.fns;
        // The ring owns the events from the first one made, so a failure part way destroys them.
        let mut ring = Self {
            id,
            device: device.clone(),
            events: Vec::with_capacity(markers as usize),
            pool,
        };
        for _ in 0..markers {
            let mut event = std::ptr::null_mut();
            // SAFETY: an out pointer; the context is current.
            let code = unsafe { (f.event_create)(&mut event, EVENT_DISABLE_TIMING) };
            device.check("cuEventCreate", code).map_err(from_cuda)?;
            ring.events.push(event);
        }
        Ok(ring)
    }

    /// Advances `done` over the markers that completed. The context is current. A query that fails for any reason
    /// but "not ready" poisons the device, so `completed` reports every marker and nothing is stranded behind it.
    fn scan(&self, gpu: &CudaGpu) {
        let f = &gpu.device().driver.fns;
        let failed = self.pool.scan(|slot| {
            // SAFETY: an event of this ring; the context is current.
            match unsafe { (f.event_query)(self.events[slot]) } {
                0 => EventQuery::Done,
                NOT_READY => EventQuery::Pending,
                other => EventQuery::Failed(other),
            }
        });
        if let Some(code) = failed {
            gpu.fail("cuEventQuery", code);
        }
    }
}

impl Drop for LaneRing {
    fn drop(&mut self) {
        let Ok(_c) = self.device.enter() else { return };
        let f = &self.device.driver.fns;
        for event in &self.events {
            // SAFETY: events made in `new`; destroying one with a wait on it pending is deferred by the driver.
            unsafe { (f.event_destroy)(*event) };
        }
    }
}

/// The timing events of a stream's spans: a start and an end for each slot of the ring.
#[derive(Debug)]
struct SpanEvents {
    device: Arc<Device>,
    events: Vec<(CuEvent, CuEvent)>,
}

impl SpanEvents {
    fn new(device: &Arc<Device>, slots: u32) -> Result<Self, GpuError> {
        let mut made = SpanEvents {
            device: device.clone(),
            events: Vec::with_capacity(slots as usize),
        };
        if slots == 0 {
            return Ok(made);
        }
        let _c = device.enter().map_err(from_cuda)?;
        let f = &device.driver.fns;
        for _ in 0..slots {
            let (mut start, mut end) = (std::ptr::null_mut(), std::ptr::null_mut());
            // SAFETY: an out pointer; the context is current.
            let code = unsafe { (f.event_create)(&mut start, EVENT_DEFAULT) };
            device.check("cuEventCreate", code).map_err(from_cuda)?;
            // The slot owns the start event from here, so a failure making the end destroys it.
            made.events.push((start, end));
            // SAFETY: as above.
            let code = unsafe { (f.event_create)(&mut end, EVENT_DEFAULT) };
            device.check("cuEventCreate", code).map_err(from_cuda)?;
            made.events.last_mut().expect("just pushed").1 = end;
        }
        Ok(made)
    }
}

// SAFETY: events of the primary context, usable from any thread with it current; the owner (one stream) is their only user.
unsafe impl Send for SpanEvents {}

impl Drop for SpanEvents {
    fn drop(&mut self) {
        let Ok(_c) = self.device.enter() else { return };
        let f = &self.device.driver.fns;
        for (start, end) in &self.events {
            for event in [start, end] {
                if !event.is_null() {
                    // SAFETY: events made in `new`; destroying one with work recorded on it is deferred by the driver.
                    unsafe { (f.event_destroy)(*event) };
                }
            }
        }
    }
}

/// The shared side of a CUDA stream: what the pool holds, and what any worker submits to (it is the
/// stream's [`Lane`](crate::Lane)). Query methods read the marker ring's atomics and ask the driver whether an event
/// completed; they never wait and take no lock. It owns the driver stream, which is destroyed (after its work) when the
/// last handle goes.
#[derive(Debug)]
pub struct CudaQueue {
    pub(crate) gpu: Arc<CudaGpu>,
    pub(crate) ring: Arc<LaneRing>,
    name: String,
    pub(crate) lane: LaneId,
    /// The driver stream this queue stands for: usable from any thread with the context current.
    pub(crate) raw: CuStream,
    /// The rings of the lanes the opening call made, at their lane ids; the ids below the call's first lane are
    /// `None`. An await accepts only these lanes' markers.
    lanes: Arc<[Option<Arc<LaneRing>>]>,
    /// Writer-prioritized gate allowing concurrent plain launches while serializing waits + graph
    /// launches and lent raw-stream library calls on `self.raw`.
    pub(crate) gate: SubmitGate,
    shared_submission: bool,
}

// SAFETY: the stream handle belongs to the primary context and is usable from any thread with it current; everything
// else is atomics, immutable, or reached through a claim.
unsafe impl Send for CudaQueue {}
// SAFETY: as above.
unsafe impl Sync for CudaQueue {}

#[cfg(feature = "test-hooks")]
std::thread_local! {
    static FAIL_NEXT_RECORD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

impl CudaQueue {
    pub(crate) fn check_shared_submission(&self) -> Result<(), GpuError> {
        if self.shared_submission {
            Ok(())
        } else {
            Err(GpuError::Invalid(
                "owned CUDA stream queue supports queries only".into(),
            ))
        }
    }

    /// Injects a failure after the next marked submission has run on this thread.
    #[cfg(feature = "test-hooks")]
    #[doc(hidden)]
    pub fn fail_next_marker_record_for_tests() {
        FAIL_NEXT_RECORD.set(true);
    }

    /// The lane's own driver stream (test hook).
    #[cfg(feature = "test-hooks")]
    pub fn raw_stream_for_tests(&self) -> CuStream {
        self.raw
    }

    /// Reserves a marker event slot ahead of the work it will follow. `Err(Busy)` before anything is submitted.
    pub(crate) fn reserve(&self) -> Result<SlotReservation<'_>, GpuError> {
        self.gpu.poison.check()?;
        self.ring.pool.reserve(|| self.ring.scan(&self.gpu))
    }

    /// A marker after the work submitted so far (which may include other threads' work: that only over-waits). The
    /// context is current. Any thread may call it.
    pub(crate) fn mark_now(&self) -> Result<Marker, GpuError> {
        let claim = self.reserve()?;
        let _shared = self.gate.enter_shared();
        self.record_claim(claim)
    }

    /// Checks that `marker` belongs to this lane's pool under its queue identity and has already been issued.
    pub(crate) fn validate_wait(&self, marker: Marker) -> Result<&Arc<LaneRing>, GpuError> {
        let other = self
            .lanes
            .get(usize::from(marker.lane.0))
            .and_then(Option::as_ref)
            .filter(|ring| ring.id == marker.queue)
            .ok_or_else(|| {
                GpuError::Invalid(format!(
                    "{} lane {} is not a lane of this stream's pool",
                    marker.queue, marker.lane.0
                ))
            })?;
        if marker.value > other.pool.issued() {
            return Err(GpuError::Invalid("a marker that was never made".into()));
        }
        Ok(other)
    }

    /// Later work on `target` (this stream, or its shadow) waits for `marker`. The context is current.
    pub(crate) fn await_now(&self, target: CuStream, marker: Marker) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let other = self.validate_wait(marker)?;
        if marker.value == 0 || (target == self.raw && other.id == self.ring.id) {
            return Ok(());
        }
        if marker.value <= other.pool.done() {
            return Ok(());
        }
        other.scan(&self.gpu);
        if marker.value <= other.pool.done() {
            return Ok(());
        }
        // The slot must still hold this value's record when the wait is enqueued (see `EventPool`).
        let Some(pin) = other.pool.pin(marker.value) else {
            return Ok(());
        };
        // SAFETY: an event of the pool and a stream of this device; `pin` prevents slot reclamation
        // or re-recording until `cuStreamWaitEvent` returns; the context is current.
        self.gpu.check("cuStreamWaitEvent", unsafe {
            (self.gpu.fns.stream_wait_event)(target, other.events[pin.slot()], 0)
        })
    }

    /// A marker for `claim`, recorded after the work submitted so far. The context is current.
    pub(crate) fn record_claim(&self, claim: SlotReservation<'_>) -> Result<Marker, GpuError> {
        let ring = &self.ring;
        let f = &self.gpu.device().driver.fns;
        let value = claim.record(|slot| {
            #[cfg(feature = "test-hooks")]
            if FAIL_NEXT_RECORD.replace(false) {
                return Err(GpuError::Call {
                    call: "cuEventRecord",
                    code: 400,
                    name: "CUDA_ERROR_INVALID_HANDLE".into(),
                });
            }
            // SAFETY: the slot's event and this stream; the slot is exclusively owned by `claim`
            // until published (`EventPool::reserve`); the context is current.
            self.gpu.check("cuEventRecord", unsafe {
                (f.event_record)(ring.events[slot], self.raw)
            })
        })?;
        Ok(Marker::new(self.ring.id, self.lane, value))
    }
}

impl Drop for CudaQueue {
    /// The last handle is gone: the stream's work ends before the stream is destroyed. A retirement a lane armed holds
    /// its own clone of the cell the callback fills, so no callback can outlive what it writes.
    fn drop(&mut self) {
        if let Ok(_c) = self.gpu.device().enter() {
            let f = &self.gpu.device().driver.fns;
            // SAFETY: the stream this value stands for, no longer in use; the context is current.
            unsafe {
                (f.stream_synchronize)(self.raw);
                (f.stream_destroy)(self.raw);
            }
        }
    }
}

impl Timeline for CudaQueue {
    fn id(&self) -> QueueId {
        self.ring.id
    }

    fn completed(&self) -> u64 {
        if self.gpu.poison.get().is_some() {
            return self.ring.pool.issued();
        }
        if let Ok(_c) = self.gpu.device().enter().map_err(from_cuda) {
            self.ring.scan(&self.gpu);
        }
        if self.gpu.poison.get().is_some() {
            return self.ring.pool.issued();
        }
        self.ring.pool.done()
    }

    fn issued(&self) -> u64 {
        self.ring.pool.issued()
    }

    fn name(&self) -> &str {
        &self.name
    }

    fn control(&self) -> Option<&dyn LaneControl> {
        self.shared_submission.then_some(self)
    }

    fn failure_domain(&self) -> Option<Arc<FailureDomain>> {
        Some(self.gpu.device().failure_domain().clone())
    }
}

/// A CUDA stream's submitter: lane `lane` of its pool. It has one owner: it is `Send` and not `Sync`, and everything
/// that enqueues takes `&mut self`, so nothing is locked. The shared query side is [`CudaQueue`].
#[derive(Debug)]
pub struct CudaStream {
    pub(crate) gpu: Arc<CudaGpu>,
    pub(crate) id: QueueId,
    lane: LaneId,
    pub(crate) raw: CuStream,
    pub(crate) queue: Arc<CudaQueue>,
    /// The stream a recording captures this stream's work on, made on first use.
    pub(crate) shadow: Option<CuStream>,
    /// The numbers of the retirements armed.
    pub(crate) retire: Retirements,
    pub(crate) kept: Kept,
    /// The ring of timed spans: its slots, and the timing events behind them.
    spans: SpanBook,
    span_events: SpanEvents,
}

// SAFETY: the stream belongs to the primary context and is usable from any thread with it current. A submitter has
// one owner at a time (every enqueue takes `&mut self`), so moving it to another thread moves the whole of its state.
// It is deliberately not `Sync`: the `Kept` list holds values that are `Send` only.
unsafe impl Send for CudaStream {}

impl CudaStream {
    /// New streams `names[i]` as lane `first + i`, each with a ring of `options[i].markers` events and the priority
    /// `options[i].priority` names.
    pub(crate) fn open(
        gpu: &Arc<CudaGpu>,
        first: LaneId,
        names: &[&str],
        options: &[StreamOptions],
        shared_submission: bool,
    ) -> Result<Vec<CudaStream>, GpuError> {
        let first = usize::from(first.0);
        if names.is_empty() || first + names.len() > 64 {
            return Err(GpuError::Invalid(
                "a pool has 1 to 64 lanes, and the streams of a call fit in it".into(),
            ));
        }
        if options.len() != names.len() {
            return Err(GpuError::Invalid("one options entry per lane name".into()));
        }
        if options.iter().any(|o| o.markers == 0) {
            return Err(GpuError::Invalid("a lane needs at least one marker".into()));
        }
        gpu.poison.check()?;
        let device = gpu.device();
        let rings = options
            .iter()
            .map(|o| LaneRing::new(QueueId::next(), device, o.markers).map(Arc::new))
            .collect::<Result<Vec<_>, _>>()?;
        let mut slots: Vec<Option<Arc<LaneRing>>> = vec![None; first];
        slots.extend(rings.iter().cloned().map(Some));
        let lanes: Arc<[Option<Arc<LaneRing>>]> = slots.into();
        let _c = device.enter().map_err(from_cuda)?;
        let greatest = if options.iter().any(|o| o.priority == StreamPriority::High) {
            let (mut least, mut greatest) = (0, 0);
            // SAFETY: out pointers; the context is current.
            let code =
                unsafe { (gpu.fns.ctx_get_stream_priority_range)(&mut least, &mut greatest) };
            gpu.check("cuCtxGetStreamPriorityRange", code)?;
            greatest
        } else {
            0
        };
        let mut streams = Vec::with_capacity(names.len());
        for (i, name) in names.iter().enumerate() {
            let priority = match options[i].priority {
                StreamPriority::Normal => 0,
                StreamPriority::High => greatest,
            };
            let mut raw = std::ptr::null_mut();
            // SAFETY: an out pointer; the context is current.
            let code = unsafe {
                (gpu.fns.stream_create_with_priority)(&mut raw, STREAM_NON_BLOCKING, priority)
            };
            gpu.check("cuStreamCreateWithPriority", code)?;
            let lane = LaneId(u16::try_from(first + i).expect("at most 64 lanes"));
            let ring = rings[i].clone();
            let ring_id = ring.id;
            streams.push(CudaStream {
                gpu: gpu.clone(),
                id: ring.id,
                lane,
                raw,
                queue: Arc::new(CudaQueue {
                    gpu: gpu.clone(),
                    ring,
                    name: (*name).to_owned(),
                    lane,
                    raw,
                    lanes: lanes.clone(),
                    gate: SubmitGate::new(),
                    shared_submission,
                }),
                shadow: None,
                retire: Retirements::default(),
                kept: Kept::default(),
                spans: SpanBook::new(ring_id, options[i].spans),
                span_events: SpanEvents::new(device, options[i].spans)?,
            });
        }
        Ok(streams)
    }

    /// The stream's priority as the driver reports it (`cuStreamGetPriority`): 0 for [`StreamPriority::Normal`], the
    /// device's greatest (numerically lowest) for [`StreamPriority::High`].
    pub fn priority(&self) -> Result<i32, GpuError> {
        let _c = self.enter()?;
        let mut priority = 0;
        // SAFETY: this stream and an out pointer; the context is current.
        let code = unsafe { (self.gpu.fns.stream_get_priority)(self.raw, &mut priority) };
        self.gpu.check("cuStreamGetPriority", code)?;
        Ok(priority)
    }

    /// A marker after the work submitted so far. The context is current.
    pub(crate) fn mark_now(&self) -> Result<Marker, GpuError> {
        self.queue.mark_now()
    }

    /// Later work on `target` (this stream, or its shadow) waits for `marker`. The context is current.
    pub(crate) fn await_now(&self, target: CuStream, marker: Marker) -> Result<(), GpuError> {
        self.queue.await_now(target, marker)
    }

    /// The stream's own driver stream. (A test hook: a library is never lent it.)
    #[cfg(feature = "test-hooks")]
    pub fn raw_stream_for_tests(&self) -> CuStream {
        self.raw
    }

    /// The context current on the calling thread for as long as the guard lives.
    pub(crate) fn enter(&self) -> Result<euhedral_memory::cuda::Current<'_>, GpuError> {
        self.gpu.device().enter().map_err(from_cuda)
    }
}

impl Drop for CudaStream {
    /// A shutdown call: it waits for the stream's work, and every callback it armed, to end.
    fn drop(&mut self) {
        if let Ok(_c) = self.gpu.device().enter() {
            let f = &self.gpu.device().driver.fns;
            // SAFETY: streams made by this value, no longer in use; the context is current.
            unsafe {
                (f.stream_synchronize)(self.raw);
                if let Some(shadow) = self.shadow {
                    (f.stream_synchronize)(shadow);
                }
            }
            self.kept.clear();
            // The driver stream itself belongs to the shared queue, which destroys it with its last handle.
            // SAFETY: as above.
            unsafe {
                if let Some(shadow) = self.shadow {
                    (f.stream_destroy)(shadow);
                }
            }
        }
    }
}

impl Stream for CudaStream {
    type Gpu = CudaGpu;
    type Enqueue<'a> = CudaEnqueue<'a>;
    type Lane = CudaQueue;

    /// Synchronizes the stream (and its shadow stream): the work submitted so far and its callbacks have ended on return,
    /// unless the context is lost.
    fn quiesce(&mut self) {
        if let Ok(_c) = self.gpu.device().enter() {
            let f = &self.gpu.device().driver.fns;
            // SAFETY: streams made by this value; the context is current.
            unsafe {
                (f.stream_synchronize)(self.raw);
                if let Some(shadow) = self.shadow {
                    (f.stream_synchronize)(shadow);
                }
            }
        }
    }

    fn gpu(&self) -> &Arc<CudaGpu> {
        &self.gpu
    }

    fn lane(&self) -> LaneId {
        self.lane
    }

    fn id(&self) -> QueueId {
        self.id
    }

    fn queue(&self) -> Arc<dyn Timeline> {
        self.queue.clone()
    }

    fn shared(&self) -> Arc<CudaQueue> {
        self.queue.clone()
    }

    fn submit<R>(
        &mut self,
        f: impl FnOnce(&mut CudaEnqueue<'_>) -> Result<R, GpuError>,
    ) -> Result<R, GpuError> {
        self.gpu.poison.check()?;
        // One reference-count increment, so the context guard does not borrow the stream that `f` enqueues on.
        let gpu = self.gpu.clone();
        let _c = gpu.device().enter().map_err(from_cuda)?;
        f(&mut CudaEnqueue::on_stream(&gpu, self))
    }

    fn mark(&mut self) -> Result<Marker, GpuError> {
        let _c = self.enter()?;
        self.mark_now()
    }

    fn span_begin(&mut self) -> Result<Span, GpuError> {
        self.gpu.poison.check()?;
        let span = self.spans.begin()?;
        let (start, _) = self.span_events.events[span.slot()];
        let gpu = self.gpu.clone();
        let _c = gpu.device().enter().map_err(from_cuda)?;
        // SAFETY: an event of this stream's ring and this stream; the context is current.
        let recorded = self.gpu.check("cuEventRecord", unsafe {
            (self.gpu.device().driver.fns.event_record)(start, self.raw)
        });
        if let Err(e) = recorded {
            let _ = self.spans.release(span);
            return Err(e);
        }
        Ok(span)
    }

    fn span_end(&mut self, span: Span) -> Result<(), GpuError> {
        self.gpu.poison.check()?;
        let at = self.spans.end(span)?;
        let (_, end) = self.span_events.events[at];
        let gpu = self.gpu.clone();
        let _c = gpu.device().enter().map_err(from_cuda)?;
        // SAFETY: as in `span_begin`.
        self.gpu.check("cuEventRecord", unsafe {
            (self.gpu.device().driver.fns.event_record)(end, self.raw)
        })
    }

    fn span_poll(&mut self, span: Span) -> Result<Option<Duration>, GpuError> {
        let at = self.spans.closed(span)?;
        if self.gpu.poison.get().is_some() {
            self.spans.release(span)?;
            return Err(GpuError::Poisoned(Box::new(
                self.gpu.poison.get().expect("checked"),
            )));
        }
        let (start, end) = self.span_events.events[at];
        let gpu = self.gpu.clone();
        let _c = gpu.device().enter().map_err(from_cuda)?;
        let f = &gpu.device().driver.fns;
        // SAFETY: an event of this stream's ring; the context is current.
        match unsafe { (f.event_query)(end) } {
            0 => {}
            NOT_READY => return Ok(None),
            other => return Err(self.gpu.fail("cuEventQuery", other)),
        }
        let mut ms = 0f32;
        // SAFETY: two completed events of this stream's ring, recorded on one stream; an out pointer.
        self.gpu.check("cuEventElapsedTime", unsafe {
            (f.event_elapsed_time)(&mut ms, start, end)
        })?;
        self.spans.release(span)?;
        Ok(Some(Duration::from_secs_f64(
            f64::from(ms.max(0.0)) / 1000.0,
        )))
    }

    fn span_cancel(&mut self, span: Span) -> Result<(), GpuError> {
        self.spans.release(span)
    }

    fn await_marker(&mut self, marker: Marker) -> Result<(), GpuError> {
        let _c = self.enter()?;
        self.await_now(self.raw, marker)
    }

    fn arm_retirement_into(&mut self, slot: &Arc<RetireSlot>) -> Result<u64, GpuError> {
        if self.gpu.poison.get().is_some() {
            slot.arrive(POISONED_STATUS);
        } else {
            let gpu = self.gpu.clone();
            let _c = gpu.device().enter().map_err(from_cuda)?;
            self.queue.arm_slot(slot)?;
        }
        Ok(self.retire.handoff())
    }

    fn arm_retirement_notify(&mut self, notify: Arc<dyn RetireNotify>) -> Result<u64, GpuError> {
        if self.gpu.poison.get().is_some() {
            notify.notify(POISONED_STATUS);
        } else {
            let gpu = self.gpu.clone();
            let _c = gpu.device().enter().map_err(from_cuda)?;
            self.queue.arm_notify(notify)?;
        }
        Ok(self.retire.handoff())
    }

    fn confirm_retired(&mut self, ticket: RetireTicket) -> Option<GpuError> {
        if ticket.stream() != self.id {
            return Some(GpuError::Invalid(
                "a retirement ticket of another stream".into(),
            ));
        }
        let poisoned = || {
            self.gpu
                .poison
                .get()
                .map(|cause| GpuError::Poisoned(Box::new(cause)))
        };
        if ticket.status() == POISONED_STATUS {
            return Some(poisoned().unwrap_or(GpuError::DeclaredDead));
        }
        // Release only what this retirement covered; a poisoned ticket does not say which that was.
        self.kept.release_through(ticket.seq());
        if ticket.status() == 0 {
            return poisoned();
        }
        // Asking the driver for the error's name is a plain call. A device fault poisons the device there, so the
        // retirement that carries the fault reports what a retirement behind it reports, whichever of the callback
        // and the idle look at the device saw the fault first.
        let err = self
            .gpu
            .check("device work", ticket.status())
            .err()
            .unwrap_or(GpuError::Call {
                call: "device work",
                code: ticket.status(),
                name: "unknown".into(),
            });
        if matches!(err, GpuError::Fault { .. }) {
            poisoned()
        } else {
            Some(err)
        }
    }
}
