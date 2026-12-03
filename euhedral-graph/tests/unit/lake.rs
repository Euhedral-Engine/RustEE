use super::*;
use euhedral_core::frames::{Failure, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{AbstractExecutor, LatticeTerminal};
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::sync::LifecycleMutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// What the frames of a test did, by value.
#[derive(Default)]
struct Log {
    ran: LifecycleMutex<Vec<u64>>,
    cancelled: LifecycleMutex<Vec<u64>>,
    dropped: LifecycleMutex<Vec<u64>>,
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

impl Drop for Tag {
    fn drop(&mut self) {
        self.log.dropped.lock().push(self.value);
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

fn shard(log: &Arc<Log>) -> Arc<WorkShard<u64, Tag>> {
    Arc::new(unattached(log))
}

fn unattached(log: &Arc<Log>) -> WorkShard<u64, Tag> {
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

/// Asks for everything the shard still holds and runs it: how many frames that made.
fn run_rest(source: &Arc<dyn LatticeSource>, keep: &Keep) -> usize {
    source.request(u64::MAX);
    keep.run()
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

fn attached(shard: &Arc<WorkShard<u64, Tag>>) -> (Arc<dyn LatticeSource>, Arc<Keep>) {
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
    assert_eq!(run_rest(&source, &keep), 2, "the other two items were left");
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

    // One ready frame is left, so one of the four more asked for is met by an item.
    source.request(4);
    assert_eq!(keep.kept(), 6);
    assert_eq!(keep.run(), 6);
    assert_eq!(*log.ran.lock(), [100, 101, 102, 1, 2, 3]);
    assert_eq!(run_rest(&source, &keep), 2, "items 4 and 5 were left");
}

#[test]
fn a_pull_hands_out_ready_frames_and_makes_none() {
    let log = Arc::new(Log::default());
    let shard = shard(&log);
    let (source, keep) = attached(&shard);
    shard.offer_work(1).expect("the shard takes work");
    shard
        .offer(ready(100, &log))
        .expect("the shard takes frames");

    let mut pulled = Vec::new();
    let count = source.pull(&mut |frame| pulled.push(frame), &mut |_| false, 5);
    assert_eq!(count, 1, "only the ready frame");
    for frame in pulled {
        DefaultExecutor::new().run(frame);
    }
    assert_eq!(*log.ran.lock(), [100]);
    assert_eq!(run_rest(&source, &keep), 1, "the item was not made a frame");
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
    // Handed back to the caller, who decides what becomes of it.
    drop(refused);
}

#[test]
fn a_shard_the_lattice_completed_takes_no_work() {
    let shard = shard(&Arc::default());
    let (source, _keep) = attached(&shard);
    source.complete();
    assert_eq!(shard.offer_work(3), Err(3));
}

#[test]
fn a_request_for_nothing_makes_no_frame() {
    let shard = shard(&Arc::default());
    let (source, keep) = attached(&shard);
    source.request(1);
    shard.offer_work(1).expect("the shard takes work");
    source.request(0);
    assert_eq!(keep.kept(), 0);
    assert_eq!(run_rest(&source, &keep), 1);
}

#[test]
fn dropping_a_shard_drops_its_items_and_gives_up_its_undelivered_frames() {
    struct Item(Arc<AtomicU64>);

    impl Drop for Item {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::AcqRel);
        }
    }

    struct Made;

    impl Frame for Made {}

    let dropped = Arc::new(AtomicU64::new(0));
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

    let log = Arc::new(Log::default());
    let letters = Arc::new(QueueIngestSink::new());
    let given_up = Arc::new(LifecycleMutex::new(Vec::new()));
    let seen = given_up.clone();
    let handle = DeadLetterHandle::new(letters.clone(), move |frame, reason| {
        seen.lock().push((frame.header().id_hash(), reason));
    });
    let shard = Arc::new(unattached(&log).with_dead_letters(handle));
    shard
        .offer(ready(100, &log))
        .expect("the shard takes frames");
    let dead = TypedFrame::new(
        FrameHeader::with_kill_switch(101, Some(Arc::new(AtomicBool::new(true)))),
        Tag {
            value: 101,
            log: log.clone(),
            recycler: None,
        },
    )
    .into_box();
    shard.offer(dead).expect("the shard takes frames");
    drop(shard);

    assert_eq!(
        *log.dropped.lock(),
        [101],
        "the dead frame is dropped plainly"
    );
    let keep = Arc::new(Keep::default());
    let letters = IngestSink::delegate(&*letters);
    letters.clone().add_downstream(keep.clone());
    letters.request(4);
    assert_eq!(keep.run(), 1, "only the alive frame is a dead letter");
    assert_eq!(*given_up.lock(), [(100, DeadLetterReason::SourceDropped)]);
    assert!(log.ran.lock().is_empty() && log.cancelled.lock().is_empty());
}

#[test]
fn two_idle_watches_spread_detach_frame_routing_hashes() {
    const PUSHES: usize = 8;
    let watch_a = IdleWatch::<QueueIngestSink>::new(
        Weak::new(),
        Arc::new(Admission::new()),
        Duration::ZERO,
        1,
    );
    let watch_b = IdleWatch::<QueueIngestSink>::new(
        Weak::new(),
        Arc::new(Admission::new()),
        Duration::ZERO,
        2,
    );
    let mut key_a = DetachFrame::new(Arc::downgrade(&watch_a));
    let mut key_b = DetachFrame::new(Arc::downgrade(&watch_b));

    assert_ne!(
        key_a.header().id_hash(),
        key_b.header().id_hash(),
        "distinct IdleWatch sources must not share a key-frame id hash"
    );
    let (mut seq_a, mut seq_b) = (Vec::with_capacity(PUSHES), Vec::with_capacity(PUSHES));
    for _ in 0..PUSHES {
        DetachFrame::arm(&mut key_a);
        DetachFrame::arm(&mut key_b);
        seq_a.push(key_a.header().routing_hash());
        seq_b.push(key_b.header().routing_hash());
    }
    assert!(
        !key_a.header().is_ordered(),
        "detach frame must be unordered"
    );
    assert!(
        !key_b.header().is_ordered(),
        "detach frame must be unordered"
    );
    for k in 0..PUSHES {
        assert_ne!(
            seq_a[k], seq_b[k],
            "two IdleWatch sources collided on push {k}"
        );
    }
    for k in 1..PUSHES {
        assert_ne!(seq_a[k - 1], seq_a[k], "watch A must advance routing hash");
        assert_ne!(seq_b[k - 1], seq_b[k], "watch B must advance routing hash");
    }
    let first_xor = seq_a[0] ^ seq_b[0];
    assert!(
        (1..PUSHES).any(|k| (seq_a[k] ^ seq_b[k]) != first_xor),
        "routing hashes across watches must not differ only by a constant XOR"
    );
}
