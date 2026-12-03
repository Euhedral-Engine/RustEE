//! The work lake: a [`Lake`] whose shards take work items as well as ready frames.
//!
//! A [`WorkShard`] is a [`LatticeSource`] with two lanes. Frames that already exist (a frame that is offered
//! again for its next step, a frame a producer made) go into the shard's *ready lane*, a [`QueueIngestSink`] that
//! delivers them as any sink does. Work items `W` that have no frame yet go into the shard's *work lane*, an
//! [`MpscQueue`]; the shard makes a frame of an item (through its [`FrameManager`], so a recycled frame is refilled
//! rather than allocated) only when a worker's `request` asks for more than the ready lane holds. So ready frames
//! always go first, and an item costs a frame only when there is demand for it.
//!
//! Only `request` materializes: it is the asynchronous path that may generate frames up to its demand. `pull` takes
//! what the ready lane holds and leaves. The work lane and the manager are state that only the worker inside the
//! source touches, so they sit in a [`SourceCell`]; producers on any thread only append to the work lane.
//!
//! The lake around the shards ([`Lake`]) is the one [`FrameLake`](crate::FrameLake) has: units, busy periods, the idle
//! watch, routing by hash. [`WorkLake::offer`] takes a ready frame by its routing hash, [`WorkLake::offer_work`] a work
//! item by a hash the caller gives.
//!
//! **Finishing.** [`LakeShard::complete_gracefully`] stops the work lane taking items; the shard goes on
//! materializing for demand until the lane is empty, then lets the ready lane drain and complete. Dropping a shard
//! drops the items still in its work lane, and finishes the frames still in its ready lane as a
//! [`QueueIngestSink`] does when it is dropped.

use std::fmt;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Weak};
use std::time::Duration;

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Failure, Frame, FrameBox};
use euhedral_core::generics::{LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell};
use euhedral_core::impls::{FrameFactory, FrameManager, Recycler};
use euhedral_core::ingest::{IngestSink, QueueIngestSink};
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::HotScope;

use crate::lake::{Lake, LakeShard};

/// The chunk size of a work lane. Under Miri it is small: initialising a chunk of the full size is most of what a
/// test that builds a queue costs there.
const WORK_CHUNK: usize = if cfg!(miri) { 64 } else { 1024 };

/// A lake whose shards take work items `W`, made into frames `F`, as well as ready frames.
pub type WorkLake<W, F> = Lake<WorkShard<W, F>>;

impl<W: Send + 'static, F: Frame> Lake<WorkShard<W, F>> {
    /// A lake of `shards` work shards, attached to `lattice` and detached as [`Lake::with_shards`] says.
    ///
    /// Each shard makes frames with the factory `make_factory` returns for the shard's own pool: it is given the
    /// pool's [`Recycler`], for the frames to return themselves to.
    pub fn with_factory(
        lattice: Arc<ControlPlaneLattice>,
        shards: NonZeroUsize,
        idle_release: Duration,
        make_factory: impl Fn(Recycler<F>) -> FrameFactory<W, F> + Send + Sync + 'static,
    ) -> Arc<Self> {
        Self::with_shards(lattice, shards, idle_release, move || {
            WorkShard::new(&make_factory)
        })
    }

    /// Queues `work` in the shard `routing_hash` selects, or hands it back when no unit is admitted, the lake has
    /// completed or the shard is finishing.
    pub fn offer_work(&self, routing_hash: u64, work: W) -> Result<(), W> {
        self.publish(routing_hash, work, |shard, work| shard.offer_work(work))
    }
}

/// One shard of a [`WorkLake`]. See the [module](self) documentation.
pub struct WorkShard<W: Send + 'static, F: Frame> {
    inner: Arc<ShardSource<W, F>>,
}

impl<W: Send + 'static, F: Frame> WorkShard<W, F> {
    /// A shard whose frames come from the factory `make_factory` returns for the shard's own pool.
    pub fn new(make_factory: impl FnOnce(Recycler<F>) -> FrameFactory<W, F>) -> Self {
        let mut manager = FrameManager::new();
        let factory = make_factory(manager.recycler());
        manager
            .set_factory(factory)
            .expect("a new manager has no factory");
        let queue = MpscQueue::new(WORK_CHUNK);
        let ready = QueueIngestSink::new();
        let source = IngestSink::delegate(&ready);
        Self {
            inner: Arc::new(ShardSource {
                ready,
                source,
                work: queue.producer(),
                intake: SourceCell::new(Intake {
                    work: queue.consumer(),
                    manager,
                }),
                finishing: AtomicBool::new(false),
            }),
        }
    }

    /// Queues `work`, or hands it back once the shard is finishing or has completed.
    pub fn offer_work(&self, work: W) -> Result<(), W> {
        let _hot = HotScope::enter();
        if self.inner.finishing.load(Ordering::Acquire)
            || IngestSink::is_complete(&self.inner.ready)
        {
            return Err(work);
        }
        self.inner.work.offer(work)
    }

    /// Items waiting in the work lane, give or take those being published.
    pub fn queued_work(&self) -> u64 {
        self.inner.work.size_long()
    }
}

impl<W: Send + 'static, F: Frame> fmt::Debug for WorkShard<W, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkShard")
            .field("queued_work", &self.queued_work())
            .field("ready", &self.inner.ready.size())
            .finish_non_exhaustive()
    }
}

impl<W: Send + 'static, F: Frame> LakeShard for WorkShard<W, F> {
    fn delegate(&self) -> Arc<dyn LatticeSource> {
        self.inner.clone()
    }

    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.inner.ready.offer(frame)
    }

    fn complete_gracefully(&self) {
        self.inner.finishing.store(true, Ordering::Release);
        self.inner.finish_if_drained();
    }

    fn abort(&self) {
        self.inner.finishing.store(true, Ordering::Release);
        self.inner.ready.complete();
        self.inner.ready.clear();
    }

    fn is_complete(&self) -> bool {
        IngestSink::is_complete(&self.inner.ready)
    }
}

/// What only the worker inside the source touches.
struct Intake<W, F> {
    work: Consumer<W, Single>,
    manager: FrameManager<W, F>,
}

/// The lattice-facing side of a shard.
struct ShardSource<W: Send + 'static, F: Frame> {
    ready: QueueIngestSink,
    /// `ready`'s source, which the ready lane's demand and delivery belong to.
    source: Arc<dyn LatticeSource>,
    work: Producer<W, Multi>,
    intake: SourceCell<Intake<W, F>>,
    finishing: AtomicBool,
}

impl<W: Send + 'static, F: Frame> ShardSource<W, F> {
    /// Makes frames of queued items for the demand the ready lane cannot meet from the frames it holds, and
    /// queues them behind those frames. Does nothing while another worker is inside.
    fn materialize(&self, demand: u64) {
        if demand == 0 || IngestSink::is_complete(&self.ready) {
            return;
        }
        let Some(mut intake) = self.intake.try_enter() else {
            return;
        };
        let Intake { work, manager } = &mut *intake;
        let short = self
            .ready
            .demand()
            .saturating_add(demand)
            .saturating_sub(self.ready.size());
        for _ in 0..short {
            let Some(item) = work.poll() else {
                break;
            };
            // A lane that refuses has completed: the frame was made for nothing and goes with the item.
            if self
                .ready
                .offer(manager.get_or_create(item).into_box())
                .is_err()
            {
                break;
            }
        }
    }

    /// Once the shard is finishing and the work lane is empty, lets the ready lane drain and complete.
    fn finish_if_drained(&self) {
        if self.finishing.load(Ordering::Acquire) && self.work.size_long() == 0 {
            self.ready.complete_gracefully();
        }
    }
}

impl<W: Send + 'static, F: Frame> LatticeSource for ShardSource<W, F> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        let ready = self.source.clone();
        ready.add_downstream(Arc::new(Through {
            downstream,
            shard: Arc::downgrade(&self),
        }));
    }

    /// Hands the ready lane's frames to `consumer`. It makes no frame: only `request` does.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.source.pull(consumer, stop, demand)
    }

    /// Makes frames of queued work for the demand the ready lane's frames leave over, then delivers up to the
    /// demand, ready frames first.
    fn request(&self, demand: u64) {
        self.materialize(demand);
        self.source.request(demand);
        self.finish_if_drained();
    }

    fn complete(&self) {
        self.source.complete();
    }

    fn is_complete(&self) -> bool {
        self.source.is_complete()
    }
}

/// The receiver the ready lane delivers to: the shard's real receiver, which is told about the shard and not about
/// the ready lane.
struct Through<W: Send + 'static, F: Frame> {
    downstream: Arc<dyn LatticeReceiver>,
    shard: Weak<ShardSource<W, F>>,
}

impl<W: Send + 'static, F: Frame> LatticeTerminal for Through<W, F> {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {
        if let Some(shard) = self.shard.upgrade() {
            self.downstream.add_upstream(shard);
        }
    }
}

impl<W: Send + 'static, F: Frame> LatticeReceiver for Through<W, F> {
    fn push(&self, frame: FrameBox) {
        self.downstream.push(frame);
    }

    fn on_complete(&self) {
        self.downstream.on_complete();
    }

    fn on_error(&self, error: Failure) {
        self.downstream.on_error(error);
    }

    fn serialize(&self, action: Box<dyn FnOnce() + Send>) {
        self.downstream.serialize(action);
    }

    fn fast_receiver_erased(&self) -> Option<Box<dyn std::any::Any>> {
        self.downstream.fast_receiver_erased()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use euhedral_core::frames::{FrameError, FrameHeader, TypedFrame};
    use euhedral_core::generics::AbstractExecutor;
    use euhedral_core::impls::DefaultExecutor;
    use euhedral_data_structures::sync::LifecycleMutex;
    use std::sync::atomic::AtomicU64;

    /// What the frames of a test did, by value.
    #[derive(Default)]
    struct Log {
        ran: LifecycleMutex<Vec<u64>>,
        cancelled: LifecycleMutex<Vec<u64>>,
    }

    struct Tag {
        value: u64,
        log: Arc<Log>,
        recycler: Option<Recycler<Tag>>,
    }

    impl Frame for Tag {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.log.ran.lock().push(self.value);
            Ok(())
        }

        fn do_finally_with_error(frame: TypedFrame<Self>, error: FrameError) {
            if matches!(error, FrameError::Cancelled) {
                frame.log.cancelled.lock().push(frame.value);
            }
            Self::return_home(frame);
        }

        fn recycle(frame: TypedFrame<Self>) {
            Self::return_home(frame);
        }
    }

    impl Tag {
        fn return_home(frame: TypedFrame<Self>) {
            Recycler::recycle_owned(frame, |tag| tag.recycler.as_ref());
        }
    }

    /// A frame that is not pooled: what a producer offers ready.
    fn ready(value: u64, log: &Arc<Log>) -> FrameBox {
        TypedFrame::new(
            FrameHeader::new(value),
            Tag {
                value,
                log: log.clone(),
                recycler: None,
            },
        )
        .into_box()
    }

    fn shard(log: &Arc<Log>) -> WorkShard<u64, Tag> {
        let log = log.clone();
        WorkShard::new(move |recycler| {
            FrameFactory::new(
                move |id, value| {
                    TypedFrame::new(
                        FrameHeader::new(id),
                        Tag {
                            value,
                            log: log.clone(),
                            recycler: Some(recycler.clone()),
                        },
                    )
                },
                |value, frame: &mut TypedFrame<Tag>| frame.value = value,
            )
        })
    }

    /// A receiver that keeps what the source pushes, to be run as a worker would, and the source it was told of.
    #[derive(Default)]
    struct Keep {
        frames: LifecycleMutex<Vec<FrameBox>>,
        upstream: LifecycleMutex<Option<Arc<dyn LatticeSource>>>,
    }

    impl Keep {
        fn kept(&self) -> usize {
            self.frames.lock().len()
        }

        /// Runs every frame kept and returns how many.
        fn run(&self) -> usize {
            let frames = std::mem::take(&mut *self.frames.lock());
            let count = frames.len();
            for frame in frames {
                DefaultExecutor::new().run(frame);
            }
            count
        }
    }

    impl LatticeTerminal for Keep {
        fn add_upstream(&self, upstream: Arc<dyn LatticeSource>) {
            *self.upstream.lock() = Some(upstream);
        }
    }

    impl LatticeReceiver for Keep {
        fn push(&self, frame: FrameBox) {
            self.frames.lock().push(frame);
        }

        fn on_complete(&self) {}

        fn on_error(&self, _error: Failure) {}
    }

    fn attached(shard: &WorkShard<u64, Tag>) -> (Arc<dyn LatticeSource>, Arc<Keep>) {
        let source = shard.delegate();
        let keep = Arc::new(Keep::default());
        source.clone().add_downstream(keep.clone());
        (source, keep)
    }

    #[test]
    fn the_receiver_is_attached_to_the_shard_and_not_to_its_ready_lane() {
        let shard = shard(&Arc::default());
        let (source, keep) = attached(&shard);
        let told = keep.upstream.lock().clone().expect("told of a source");
        assert!(
            std::ptr::addr_eq(Arc::as_ptr(&told), Arc::as_ptr(&source)),
            "a worker that pulls from the source it was told of must reach the shard's own pull"
        );
    }

    #[test]
    fn ready_frames_are_delivered_before_new_work() {
        let log = Arc::new(Log::default());
        let shard = shard(&log);
        let (source, keep) = attached(&shard);
        for item in [1, 2, 3] {
            shard.offer_work(item).expect("the shard takes work");
        }
        shard
            .offer(ready(100, &log))
            .expect("the shard takes frames");
        shard
            .offer(ready(101, &log))
            .expect("the shard takes frames");

        source.request(3);
        assert_eq!(keep.run(), 3);
        assert_eq!(
            *log.ran.lock(),
            [100, 101, 1],
            "the two ready frames, then the first item"
        );
        assert_eq!(shard.queued_work(), 2);
    }

    #[test]
    fn work_is_materialized_only_for_the_demand_the_ready_frames_leave() {
        let log = Arc::new(Log::default());
        let shard = shard(&log);
        let (source, keep) = attached(&shard);
        for item in 1..=5 {
            shard.offer_work(item).expect("the shard takes work");
        }
        for value in [100, 101, 102] {
            shard
                .offer(ready(value, &log))
                .expect("the shard takes frames");
        }

        // Three ready frames meet a demand of two: no item is made a frame.
        source.request(2);
        assert_eq!(keep.kept(), 2);
        assert_eq!(shard.queued_work(), 5, "the ready frames met the demand");

        // One ready frame is left, so one of the four more asked for is met by an item.
        source.request(4);
        assert_eq!(keep.kept(), 6);
        assert_eq!(shard.queued_work(), 2, "three items covered the rest");
        assert_eq!(keep.run(), 6);
        assert_eq!(*log.ran.lock(), [100, 101, 102, 1, 2, 3]);
    }

    #[test]
    fn a_pull_hands_out_ready_frames_and_makes_none() {
        let log = Arc::new(Log::default());
        let shard = shard(&log);
        let (source, _keep) = attached(&shard);
        shard.offer_work(1).expect("the shard takes work");
        shard
            .offer(ready(100, &log))
            .expect("the shard takes frames");

        let mut pulled = Vec::new();
        let count = source.pull(&mut |frame| pulled.push(frame), &mut |_| false, 5);
        assert_eq!(count, 1, "only the ready frame");
        assert_eq!(shard.queued_work(), 1, "the item was not made a frame");
        for frame in pulled {
            DefaultExecutor::new().run(frame);
        }
        assert_eq!(*log.ran.lock(), [100]);
    }

    #[test]
    fn a_refusing_shard_hands_a_frame_and_an_item_back_untouched() {
        let log = Arc::new(Log::default());
        let shard = shard(&log);
        shard.abort();

        let refused = shard
            .offer(ready(7, &log))
            .expect_err("a shard that aborted takes no frame");
        assert_eq!(refused.header().id_hash(), 7);
        assert!(log.ran.lock().is_empty(), "the frame did not run");
        assert!(
            log.cancelled.lock().is_empty(),
            "the frame was not finished"
        );
        assert_eq!(shard.offer_work(9), Err(9));
        assert_eq!(shard.queued_work(), 0);
        // Handed back to the caller, who decides what becomes of it.
        drop(refused);
    }

    #[test]
    fn a_shard_the_lattice_completed_takes_no_work() {
        let shard = shard(&Arc::default());
        let (source, _keep) = attached(&shard);
        source.complete();
        assert_eq!(shard.offer_work(3), Err(3));
        assert_eq!(shard.queued_work(), 0);
    }

    #[test]
    fn a_finishing_shard_stays_open_while_an_item_is_queued() {
        let log = Arc::new(Log::default());
        let shard = shard(&log);
        let (source, keep) = attached(&shard);
        shard.offer_work(1).expect("the shard takes work");
        shard.complete_gracefully();

        assert_eq!(
            source.pull(&mut |_| panic!("no frame"), &mut |_| false, 1),
            0
        );
        assert!(!shard.is_complete(), "an item is still queued");
        source.request(1);
        assert_eq!(keep.run(), 1);
        assert_eq!(*log.ran.lock(), [1]);
    }

    #[test]
    fn a_request_for_nothing_makes_no_frame() {
        let shard = shard(&Arc::default());
        let (source, keep) = attached(&shard);
        source.request(1);
        shard.offer_work(1).expect("the shard takes work");
        source.request(0);
        assert_eq!(keep.kept(), 0);
        assert_eq!(shard.queued_work(), 1);
    }

    #[test]
    fn a_finishing_shard_makes_every_item_a_frame_before_it_completes() {
        let log = Arc::new(Log::default());
        let shard = shard(&log);
        let (source, keep) = attached(&shard);
        for item in 1..=4 {
            shard.offer_work(item).expect("the shard takes work");
        }
        shard.complete_gracefully();
        assert_eq!(
            shard.offer_work(5),
            Err(5),
            "a finishing shard takes no item"
        );
        assert!(!shard.is_complete(), "four items are queued");

        source.request(3);
        keep.run();
        assert!(!shard.is_complete(), "one item is left");
        source.request(3);
        keep.run();
        assert_eq!(*log.ran.lock(), [1, 2, 3, 4]);
        // Nothing is left: the next visit completes the ready lane.
        source.request(1);
        assert!(shard.is_complete());
    }

    #[test]
    fn dropping_a_shard_drops_its_items_and_finishes_its_undelivered_frames() {
        struct Item(Arc<AtomicU64>);

        impl Drop for Item {
            fn drop(&mut self) {
                self.0.fetch_add(1, Ordering::AcqRel);
            }
        }

        struct Made;

        impl Frame for Made {}

        let dropped = Arc::new(AtomicU64::new(0));
        let log = Arc::new(Log::default());
        let items = WorkShard::<Item, Made>::new(|_| {
            FrameFactory::new(
                |id, _item| TypedFrame::new(FrameHeader::new(id), Made),
                |_item, _frame| {},
            )
        });
        for _ in 0..3 {
            assert!(items.offer_work(Item(dropped.clone())).is_ok());
        }
        drop(items);
        assert_eq!(dropped.load(Ordering::Acquire), 3, "each item dropped once");

        let shard = shard(&log);
        shard
            .offer(ready(100, &log))
            .expect("the shard takes frames");
        shard
            .offer(ready(101, &log))
            .expect("the shard takes frames");
        drop(shard);
        assert_eq!(
            *log.cancelled.lock(),
            [100, 101],
            "the ready lane finishes what it holds as a queue sink does"
        );
        assert!(log.ran.lock().is_empty());
    }
}
