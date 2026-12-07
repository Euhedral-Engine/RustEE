//! Shared fixtures of the lane tests: a chain of frames on an ordered work pool over a device's shared lanes, a runner
//! that executes what a source hands out, and the user's health check.

#![allow(dead_code, reason = "each test binary uses part of the fixtures")]
#![allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "test threads stand in for workers"
)]

pub mod skip;

use std::sync::atomic::AtomicU32;
use std::sync::{Arc, Mutex, PoisonError, Weak};
use std::time::Instant;

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal};
use euhedral_core::impls::{DefaultExecutor, FrameFactory};
use euhedral_data_structures::sync::ClaimCell;
use euhedral_gpu::{Args, Gpu, GpuError, Lane, LaneEnqueue, Launch};
use euhedral_graph::{
    Clock, ControlError, Deferrable, LaneId, LanePool, Marker, RetireSlot, Wait, WorkPool,
    WorkPoolSpec,
};

pub fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A frame the source holds; else a request of it, which delivers its frame to the receiver's queue.
pub fn refill(source: &dyn LatticeSource) -> Option<FrameBox> {
    let mut frame = None;
    source.pull(&mut |f| frame = Some(f), &mut |_| false, 1);
    if frame.is_none() {
        source.request(1);
    }
    frame
}

/// `refill` as a lattice lets a worker in: one at a time. A worker that finds another inside drops its demand and
/// gets `None`.
pub fn refill_alone(source: &dyn LatticeSource, inside: &ClaimCell<()>) -> Option<FrameBox> {
    let _one = inside.try_claim()?;
    refill(source)
}

pub type Kern<L> = <<L as Lane>::Gpu as Gpu>::Kernel;
/// The launches of one kernel item: kernels with their arguments.
pub type Launches<L> = Vec<(Kern<L>, Args)>;

/// How a retirement frame ended.
#[derive(Clone, Debug, PartialEq)]
pub enum Retirement {
    /// The callback arrived and the lane confirmed its status clean.
    Ok,
    /// The callback arrived and the lane reports a failure.
    Failed(ControlError),
    /// The callback never came: the device was declared dead and released the frame.
    Unanswered,
}

/// What the items of a test record. Items are named by `(tag, step)`: the tag of the chain, the step in it.
#[derive(Default)]
pub struct Probe {
    /// `(tag, step)` of the items that ran, in order.
    pub ran: Mutex<Vec<(u64, u32)>>,
    pub retired: Mutex<Vec<(u64, u32, Retirement)>>,
    /// Items that ended with `failed`: a submission the device refused, or a retirement it could not arm.
    pub failed: Mutex<Vec<(u64, u32, GpuError)>>,
    /// Foreign markers an item was held behind, and ran after.
    pub bridged: Mutex<Vec<(u64, Marker)>>,
    /// The host word read back by each retirement that ended clean.
    pub received: Mutex<Vec<u64>>,
}

impl Probe {
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    pub fn ran(&self) -> Vec<(u64, u32)> {
        lock(&self.ran).clone()
    }

    pub fn received(&self) -> Vec<u64> {
        lock(&self.received).clone()
    }
}

/// A host word the device copies into: a pointer to 4 bytes, `Copy`, valid as its constructor says.
#[derive(Clone, Copy, Debug)]
pub struct HostWord(*mut u32);

// SAFETY: the word is plain memory that the device writes and the host reads after the retirement; the constructor's
// contract keeps it alive.
unsafe impl Send for HostWord {}
// SAFETY: as above.
unsafe impl Sync for HostWord {}

impl HostWord {
    /// A word that is never freed: 4 bytes per call.
    pub fn leaked() -> Self {
        Self(Box::leak(Box::new(AtomicU32::new(0))).as_ptr())
    }

    /// # Safety
    /// `ptr` is aligned and valid for reads and writes of 4 bytes (pinned host memory for a CUDA copy) until every item
    /// that holds the word is gone.
    pub unsafe fn from_raw(ptr: *mut u32) -> Self {
        Self(ptr)
    }

    pub fn bytes(&self) -> *mut u8 {
        self.0.cast()
    }

    /// The word, after the retirement that covers the copy.
    pub fn load(&self) -> u32 {
        // SAFETY: valid for reads by the constructor's contract.
        unsafe { self.0.read_volatile() }
    }
}

/// The work pool the items run on: one ordered partition per lane, item and frame the same value.
pub type Work<L> = WorkPool<Item<L>, Item<L>>;

/// A chain: `steps` kernel items, each offered behind its predecessor's marker to the lane its route names, then one
/// item that copies the device word to the host and asks for a retirement.
pub struct Plan<L: Lane> {
    pub steps: u32,
    /// The lane, and partition, of item `step`.
    pub route: Box<dyn Fn(u32) -> usize + Send + Sync>,
    /// The launches of kernel item `step`.
    pub launches: Box<dyn Fn(u32) -> Launches<L> + Send + Sync>,
    /// The device word the last item copies, and the host word it copies to.
    pub device_word: u64,
    pub host_word: HostWord,
    pub probe: Arc<Probe>,
    /// Every kernel item asks for a retirement too, not only the last item.
    pub retire_steps: bool,
    pub lanes: Arc<LanePool<L>>,
    pub work: Weak<Work<L>>,
}

/// What an item that waits holds on.
enum Hold {
    /// The retirement of `marker`'s work on `lane` arrives in `slot`.
    Retirement {
        lane: usize,
        marker: Marker,
        slot: Arc<RetireSlot>,
    },
    /// A marker of a pool this device is not part of.
    Foreign { pool: Arc<LanePool>, marker: Marker },
}

pub struct Item<L: Lane> {
    pub tag: u64,
    pub step: u32,
    pub plan: Arc<Plan<L>>,
    /// Markers of this device's lanes the work is ordered behind on the device.
    pub waits: Vec<Marker>,
    hold: Option<Hold>,
}

impl<L: Lane> Item<L> {
    /// Step 0 of a chain.
    pub fn first(plan: &Arc<Plan<L>>) -> Self {
        Self::at(plan, 0, 0, Vec::new())
    }

    /// An item that runs once the foreign `marker` of `pool` is reached.
    pub fn behind_foreign(plan: &Arc<Plan<L>>, pool: &Arc<LanePool>, marker: Marker) -> Self {
        let mut item = Self::first(plan);
        item.hold = Some(Hold::Foreign {
            pool: pool.clone(),
            marker,
        });
        item
    }

    fn at(plan: &Arc<Plan<L>>, tag: u64, step: u32, waits: Vec<Marker>) -> Self {
        Self {
            tag,
            step,
            plan: plan.clone(),
            waits,
            hold: None,
        }
    }

    fn last(&self) -> bool {
        self.step == self.plan.steps
    }

    /// Offers `item` to the partition of lane `lane`.
    fn offer(&self, lane: usize, item: Item<L>) {
        let work = self
            .plan
            .work
            .upgrade()
            .expect("the pool outlives its items");
        let frame = work.take_frame(item);
        if work.offer(lane, frame).is_err() {
            panic!("the pool refused an item");
        }
    }

    fn submit(&mut self) {
        let plan = self.plan.clone();
        lock(&plan.probe.ran).push((self.tag, self.step));
        if let Some(Hold::Foreign { marker, .. }) = self.hold.take() {
            lock(&plan.probe.bridged).push((self.tag, marker));
        }
        let index = (plan.route)(self.step);
        let lane = plan
            .lanes
            .lane(LaneId(u16::try_from(index).expect("a lane id")))
            .unwrap()
            .clone();
        let step = self.step;
        let last = self.last();
        let submitted = lane.submit_marked_after(&self.waits, |q| {
            if last {
                // SAFETY: the host word lives in the plan, which this item keeps until the retirement arrives; the
                // device word is a live allocation that only the chain touches.
                unsafe { q.copy_to_host(plan.host_word.bytes(), plan.device_word, 4) }
            } else {
                for (kernel, args) in (plan.launches)(step) {
                    // SAFETY: the arguments match the kernel; the device word is a live allocation that only the
                    // chain touches.
                    unsafe { q.launch(&kernel, Launch::linear(1, 1), &args)? };
                }
                Ok(())
            }
        });
        let marker = match submitted {
            Ok(((), marker)) => marker,
            Err(error) => {
                lock(&plan.probe.failed).push((self.tag, step, error));
                return;
            }
        };
        if !last {
            let next = Item::at(&plan, self.tag, step + 1, vec![marker]);
            self.offer((plan.route)(step + 1), next);
        }
        if last || plan.retire_steps {
            let slot = Arc::new(RetireSlot::new());
            if let Err(error) = lane.notify_retired(&slot) {
                lock(&plan.probe.failed).push((
                    self.tag,
                    step,
                    GpuError::Invalid(error.to_string()),
                ));
                return;
            }
            let mut read = Item::at(&plan, self.tag, step, Vec::new());
            read.hold = Some(Hold::Retirement {
                lane: index,
                marker,
                slot,
            });
            self.offer(index, read);
        }
    }

    /// The frame that waited for a retirement: its callback arrived, or the device was declared dead.
    fn read_back(&mut self, lane: usize, slot: &RetireSlot) {
        let plan = self.plan.clone();
        let outcome = match slot.status() {
            None => Retirement::Unanswered,
            Some(status) => {
                let lane = plan
                    .lanes
                    .lane(LaneId(u16::try_from(lane).expect("a lane id")))
                    .unwrap();
                match lane.confirm_retired(status) {
                    None => {
                        lock(&plan.probe.received).push(u64::from(plan.host_word.load()));
                        Retirement::Ok
                    }
                    Some(error) => Retirement::Failed(error),
                }
            }
        };
        lock(&plan.probe.retired).push((self.tag, self.step, outcome));
    }
}

impl<L: Lane> std::fmt::Debug for Item<L> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Item")
            .field("tag", &self.tag)
            .field("step", &self.step)
            .finish()
    }
}

impl<L: Lane> Frame for Item<L> {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        match self.hold.take() {
            Some(Hold::Retirement { lane, slot, .. }) => self.read_back(lane, &slot),
            held => {
                self.hold = held;
                self.submit();
            }
        }
        Ok(())
    }
}

impl<L: Lane> Deferrable for Item<L> {
    fn wait(&self) -> Option<Wait> {
        match self.hold.as_ref()? {
            Hold::Retirement { lane, marker, .. } => Some(Wait::Timeline {
                timeline: *lane,
                marker: marker.value,
            }),
            Hold::Foreign { marker, .. } => Some(Wait::Timeline {
                timeline: 0,
                marker: marker.value,
            }),
        }
    }

    fn is_ready(&self, _now: Instant) -> bool {
        match self.hold.as_ref() {
            None => true,
            Some(Hold::Retirement { slot, .. }) => slot.arrived() || self.plan.lanes.is_dead(),
            Some(Hold::Foreign { pool, marker }) => pool.reached(*marker),
        }
    }
}

/// Runs each frame a source hands out, as a worker would.
pub struct Runner;

impl LatticeTerminal for Runner {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for Runner {
    fn push(&self, frame: FrameBox) {
        DefaultExecutor::new().run(frame);
    }

    fn on_complete(&self) {}

    fn on_error(&self, _error: Failure) {}
}

/// The user's health check, as a readiness check would run it: asks each lane's queue whether its marked work
/// completed (a failed query poisons the device), and declares the device dead once it is poisoned.
pub fn health_check<G: Gpu>(
    gpu: &Arc<G>,
    queues: &Arc<LanePool>,
) -> impl Fn() + Send + Sync + 'static {
    let (gpu, queues) = (gpu.clone(), queues.clone());
    move || {
        for index in 0..queues.len() {
            let _ = queues
                .lane(LaneId(u16::try_from(index).expect("a lane id")))
                .unwrap()
                .completed();
        }
        if gpu.poisoned().is_some() {
            queues.declare_dead();
        }
    }
}

/// An ordered work pool with a partition per lane (`count` lanes), a runner behind every partition, and `health` as
/// its readiness check.
pub fn work_pool<L: Lane>(count: usize, health: impl Fn() + Send + Sync + 'static) -> Arc<Work<L>> {
    let spec = WorkPoolSpec::new(count, count, Clock::wall(), |_recycler| {
        FrameFactory::without_origin(
            |_, item: Item<L>| TypedFrame::new(FrameHeader::new(item.tag), item),
            |item, frame| **frame = item,
        )
    })
    .with_frame_capacity(0)
    .with_ordered()
    .with_readiness(move |_, _, _| health());
    let work = Arc::new(WorkPool::unattached(spec).unwrap());
    for source in work.sources() {
        source.clone().add_downstream(Arc::new(Runner));
    }
    work
}

impl<L: Lane> Plan<L> {
    pub fn new(
        lanes: &Arc<LanePool<L>>,
        work: &Arc<Work<L>>,
        steps: u32,
        route: impl Fn(u32) -> usize + Send + Sync + 'static,
        launches: impl Fn(u32) -> Launches<L> + Send + Sync + 'static,
        device_word: u64,
        host_word: HostWord,
    ) -> Self {
        Self {
            steps,
            route: Box::new(route),
            launches: Box::new(launches),
            device_word,
            host_word,
            probe: Probe::new(),
            retire_steps: false,
            lanes: lanes.clone(),
            work: Arc::downgrade(work),
        }
    }
}

/// One round of requests: what a worker pool does when it visits every source.
pub fn pump<L: Lane>(work: &Work<L>) {
    for source in work.sources() {
        source.request(u64::MAX);
    }
}

#[cfg(feature = "cuda")]
pub mod cuda_support;
