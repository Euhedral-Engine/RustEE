//! A [`Lake`] whose shards take work items as well as ready frames.
//!
//! A [`WorkShard`] delivers the frames offered to it first, then makes frames of queued work items for the demand
//! left over. Only `request` makes frames; `pull` hands out what is ready.

use std::fmt;
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::frames::{Frame, FrameBox};
use euhedral_core::generics::{DownstreamSlot, LatticeReceiver, LatticeSource, SourceCell};
use euhedral_core::impls::{DEFAULT_CAPACITY, FrameFactory, FrameManager, Recycler};
use euhedral_core::ingest::QueueIngestSink;
use euhedral_data_structures::pool::PoolCapacityError;
use euhedral_data_structures::queues::{
    Consumer, MpscQueue, Multi, PointerMpscQueue, PointerSlot, Producer, Single,
};
use euhedral_data_structures::sync::HotScope;

use crate::lake::{Lake, LakeShard};

/// The chunk size of a shard's queues. Under Miri it is small: initialising a chunk of the full size is most of what a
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
        Self::with_shards(lattice, shards, idle_release, move |_| {
            WorkShard::with_capacity(DEFAULT_CAPACITY, &make_factory)
                .expect("DEFAULT_CAPACITY is within the frame pool capacity range")
        })
    }

    /// Queues `work` in the shard `routing_hash` selects, or hands it back when no unit is admitted or the lake has
    /// completed.
    pub fn offer_work(&self, routing_hash: u64, work: W) -> Result<(), W> {
        self.publish(routing_hash, work, |shard, work| shard.offer_work(work))
    }
}

/// One shard of a [`WorkLake`]: a [`LatticeSource`] with a queue of ready frames and a queue of work items.
pub struct WorkShard<W: Send + 'static, F: Frame> {
    pub(crate) inner: Arc<ShardSource<W, F>>,
}

impl<W: Send + 'static, F: Frame> WorkShard<W, F> {
    /// A shard whose frames come from the factory `make_factory` returns for its own pool, which holds up to
    /// `capacity` returned frames (rounded up to a power of two).
    ///
    /// # Errors
    ///
    /// Returns [`PoolCapacityError`] if `capacity` is zero or above the pool's maximum; no shard is made and
    /// `make_factory` is not called.
    pub fn with_capacity(
        capacity: usize,
        make_factory: impl FnOnce(Recycler<F>) -> FrameFactory<W, F>,
    ) -> Result<Self, PoolCapacityError> {
        let mut frames = FrameManager::with_capacity(capacity)?;
        let factory = make_factory(frames.recycler());
        frames
            .set_factory(factory)
            .expect("a new manager has no factory");
        let ready = PointerMpscQueue::new(WORK_CHUNK);
        let incoming = MpscQueue::new(WORK_CHUNK);
        Ok(Self {
            inner: Arc::new(ShardSource {
                downstream: DownstreamSlot::new(),
                finishing: AtomicBool::new(false),
                ready: ready.producer(),
                incoming: incoming.producer(),
                intake: SourceCell::new(Intake {
                    ready: ready.consumer(),
                    incoming: incoming.consumer(),
                    frames,
                }),
            }),
        })
    }

    /// Queues `work`, or hands it back once the shard is finishing or has completed.
    pub fn offer_work(&self, work: W) -> Result<(), W> {
        let _hot = HotScope::enter();
        if self.inner.finishing.load(Ordering::Acquire) || self.inner.downstream.is_complete() {
            return Err(work);
        }
        self.inner.incoming.offer(work)
    }
}

impl<W: Send + 'static, F: Frame> fmt::Debug for WorkShard<W, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WorkShard").finish_non_exhaustive()
    }
}

impl<W: Send + 'static, F: Frame> LakeShard for WorkShard<W, F> {
    fn delegate(&self) -> Arc<dyn LatticeSource> {
        self.inner.clone()
    }

    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        let _hot = HotScope::enter();
        if self.inner.downstream.is_complete() {
            return Err(frame);
        }
        self.inner.ready.offer(frame)
    }

    fn complete_gracefully(&self) {
        self.inner.finishing.store(true, Ordering::Release);
        self.inner.finish_if_drained();
    }

    fn abort(&self) {
        self.inner.finishing.store(true, Ordering::Release);
        self.inner.downstream.complete();
        if let Some(mut intake) = self.inner.intake.try_enter() {
            cancel_ready(&mut intake.ready);
        }
    }

    fn is_complete(&self) -> bool {
        self.inner.downstream.is_complete()
    }
}

/// What only the worker inside the source touches.
struct Intake<W, F> {
    ready: Consumer<FrameBox, Single, PointerSlot<FrameBox>>,
    incoming: Consumer<W, Single>,
    frames: FrameManager<W, F>,
}

/// The lattice-facing side of a shard.
pub(crate) struct ShardSource<W: Send + 'static, F: Frame> {
    downstream: DownstreamSlot,
    finishing: AtomicBool,
    ready: Producer<FrameBox, Multi, PointerSlot<FrameBox>>,
    pub(crate) incoming: Producer<W, Multi>,
    intake: SourceCell<Intake<W, F>>,
}

impl<W: Send + 'static, F: Frame> ShardSource<W, F> {
    /// Once the shard is finishing and holds nothing, it completes.
    fn finish_if_drained(&self) {
        if self.finishing.load(Ordering::Acquire)
            && self.incoming.is_empty()
            && self.ready.is_empty()
        {
            self.downstream.complete();
        }
    }
}

/// Finishes every ready frame as cancelled. Only core finishes a frame, so a queue of core's does it.
fn cancel_ready(ready: &mut Consumer<FrameBox, Single, PointerSlot<FrameBox>>) {
    let queue = QueueIngestSink::new();
    ready.drain_all(|frame| {
        let _ = queue.offer(frame);
    });
    queue.clear();
}

impl<W: Send + 'static, F: Frame> Drop for ShardSource<W, F> {
    fn drop(&mut self) {
        cancel_ready(&mut self.intake.get_mut().ready);
    }
}

impl<W: Send + 'static, F: Frame> LatticeSource for ShardSource<W, F> {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        self.downstream.attach(self.clone(), downstream);
    }

    /// Hands the ready frames to `consumer`. It makes no frame: only `request` does.
    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        if self.downstream.is_complete() {
            return 0;
        }
        let Some(mut intake) = self.intake.try_enter() else {
            return 0;
        };
        intake.ready.drain_while(consumer, stop, demand)
    }

    /// Pushes up to `demand` frames to the downstream: the ready ones first, then frames made of queued items.
    fn request(&self, demand: u64) {
        let Some(receiver) = self.downstream.receiver() else {
            return;
        };
        let Some(mut intake) = self.intake.try_enter() else {
            return;
        };
        let Intake {
            ready,
            incoming,
            frames,
        } = &mut *intake;
        let pushed = ready.drain(|frame| receiver.push(frame), demand);
        for _ in pushed..demand {
            let Some(item) = incoming.poll() else {
                break;
            };
            receiver.push(frames.get_or_create(item).into_box());
        }
        drop(intake);
        self.finish_if_drained();
    }

    fn complete(&self) {
        self.downstream.complete();
    }

    fn is_complete(&self) -> bool {
        self.downstream.is_complete()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use euhedral_core::frames::{Failure, FrameError, FrameHeader, TypedFrame};
    use euhedral_core::generics::{AbstractExecutor, LatticeTerminal};
    use euhedral_core::impls::DefaultExecutor;
    use euhedral_data_structures::sync::LifecycleMutex;
    use std::sync::atomic::{AtomicU64, Ordering};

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
        WorkShard::with_capacity(DEFAULT_CAPACITY, move |recycler| {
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
        .expect("DEFAULT_CAPACITY is a capacity")
    }

    fn queued_work(shard: &WorkShard<u64, Tag>) -> u64 {
        shard.inner.incoming.size_long()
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
        assert_eq!(queued_work(&shard), 2);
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
        assert_eq!(queued_work(&shard), 5, "the ready frames met the demand");

        // One ready frame is left, so one of the four more asked for is met by an item.
        source.request(4);
        assert_eq!(keep.kept(), 6);
        assert_eq!(queued_work(&shard), 2, "three items covered the rest");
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
        assert_eq!(queued_work(&shard), 1, "the item was not made a frame");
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
        assert_eq!(queued_work(&shard), 0);
        // Handed back to the caller, who decides what becomes of it.
        drop(refused);
    }

    #[test]
    fn a_shard_the_lattice_completed_takes_no_work() {
        let shard = shard(&Arc::default());
        let (source, _keep) = attached(&shard);
        source.complete();
        assert_eq!(shard.offer_work(3), Err(3));
        assert_eq!(queued_work(&shard), 0);
    }

    #[test]
    fn a_request_for_nothing_makes_no_frame() {
        let shard = shard(&Arc::default());
        let (source, keep) = attached(&shard);
        source.request(1);
        shard.offer_work(1).expect("the shard takes work");
        source.request(0);
        assert_eq!(keep.kept(), 0);
        assert_eq!(queued_work(&shard), 1);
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
        let items = WorkShard::<Item, Made>::with_capacity(DEFAULT_CAPACITY, |_| {
            FrameFactory::new(
                |id, _item| TypedFrame::new(FrameHeader::new(id), Made),
                |_item, _frame| {},
            )
        })
        .expect("DEFAULT_CAPACITY is a capacity");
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
            "the ready frames are finished as cancelled"
        );
        assert!(log.ran.lock().is_empty());
    }
}
