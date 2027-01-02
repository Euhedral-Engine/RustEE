//! Public-API integration tests for `euhedral-net` timeouts, station actor engine, TX budget
//! reservation, and TLS 1.2 explicit IV helper.

use std::cell::RefCell;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Duration;

use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader};
use euhedral_core::generics::{
    AbstractExecutor, DownstreamSlot, FrameSink, LatticeReceiver, LatticeSource, LatticeTerminal,
    SourceCell,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_data_structures::queues::MpscQueue;
use euhedral_graph::clock::Clock;
use euhedral_graph::testing::StepClock;
use euhedral_net::frame::{ReserveOutcome, StreamTxBudget};
use euhedral_net::station::{Drive, Post, ReadyQueue, Station, WeakReadySink};
use euhedral_net::timeouts::{Timeouts, Timer};

struct TagFrame {
    tag: u64,
    ran: Arc<AtomicUsize>,
}

impl Frame for TagFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.ran.fetch_add(self.tag as usize, Ordering::Relaxed);
        Ok(())
    }
}

struct CollectingReceiver {
    pushed: MpscQueue<FrameBox>,
    completed: AtomicBool,
}

impl CollectingReceiver {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            pushed: MpscQueue::new(16),
            completed: AtomicBool::new(false),
        })
    }

    fn drain(&self) -> Vec<FrameBox> {
        let Some(mut consumer) = self.pushed.try_consumer() else {
            panic!("expected the test consumer to be available");
        };
        let mut out = Vec::new();
        while let Some(frame) = consumer.poll() {
            out.push(frame);
        }
        out
    }
}

impl LatticeTerminal for CollectingReceiver {
    fn add_upstream(&self, _: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for CollectingReceiver {
    fn push(&self, frame: FrameBox) {
        let _ = self.pushed.producer().offer(frame);
    }

    fn on_complete(&self) {
        self.completed.store(true, Ordering::Release);
    }

    fn on_error(&self, _: Failure) {}
}

#[test]
fn timeouts_heap_orders_by_deadline_fifo_and_handles_cancel() {
    let clock = Clock::stepped(StepClock::new());
    let t0 = clock.now();
    let t1 = t0 + Duration::from_secs(1);
    let t2 = t0 + Duration::from_secs(2);

    let mut timeouts: Timeouts<(&'static str, u64)> = Timeouts::default();
    assert!(timeouts.is_empty());
    assert_eq!(timeouts.len(), 0);
    assert_eq!(timeouts.next_deadline(), None);
    assert_eq!(timeouts.pop_due(t2), None);

    let later = timeouts.arm(t2, |g| ("later", g)).ok().unwrap();
    let first_t1 = timeouts.arm(t1, |g| ("first-t1", g)).ok().unwrap();
    let second_t1 = timeouts.arm(t1, |g| ("second-t1", g)).ok().unwrap();
    assert_eq!(later.generation(), later.generation);
    assert_eq!(first_t1.generation(), later.generation() + 1);
    assert_eq!(second_t1.generation(), first_t1.generation() + 1);
    assert_eq!(timeouts.len(), 3);
    assert!(!timeouts.is_empty());
    assert_eq!(timeouts.next_deadline(), Some(t1));

    // Before t1 nothing is due.
    assert_eq!(timeouts.pop_due(t0), None);

    // Cancel later timer; second cancel returns false.
    assert!(timeouts.cancel(later));
    assert!(!timeouts.cancel(later));
    assert_eq!(timeouts.len(), 2);

    // Equal deadlines pop in arming (FIFO) order.
    assert_eq!(
        timeouts.pop_due(t1),
        Some(("first-t1", first_t1.generation()))
    );
    assert_eq!(
        timeouts.pop_due(t1),
        Some(("second-t1", second_t1.generation()))
    );
    assert!(timeouts.is_empty());
    assert_eq!(timeouts.next_deadline(), None);

    // Stale cancel after pop returns false.
    assert!(!timeouts.cancel(first_t1));
}

#[derive(Debug)]
enum ActorEvent {
    Emit(u64),
    ScheduleFinish,
    FinishNow(u64),
}

struct CustomActor {
    station: Station<Self>,
    seen: SourceCell<Vec<u64>>,
    emitted_sum: Arc<AtomicUsize>,
    finish_timer: SourceCell<Option<Timer>>,
}

impl CustomActor {
    fn new(clock: Clock, emitted_sum: Arc<AtomicUsize>) -> Arc<Self> {
        Arc::new_cyclic(|me| Self {
            station: Station::new(me.clone(), clock),
            seen: SourceCell::new(Vec::new()),
            emitted_sum,
            finish_timer: SourceCell::new(None),
        })
    }
}

impl Drive for CustomActor {
    type Event = ActorEvent;

    fn station(&self) -> &Station<Self> {
        &self.station
    }

    fn run(self: &Arc<Self>, event: Self::Event) {
        match event {
            ActorEvent::Emit(tag) => {
                self.seen.enter().push(tag);
                let frame = FrameBox::new(
                    FrameHeader::new(tag),
                    TagFrame {
                        tag,
                        ran: self.emitted_sum.clone(),
                    },
                );
                assert!(self.station.emit(frame).is_ok());
            }
            ActorEvent::ScheduleFinish => {
                let deadline = self.station.now() + Duration::from_secs(5);
                let timer = self
                    .station
                    .arm(deadline, ActorEvent::FinishNow)
                    .ok()
                    .unwrap();
                *self.finish_timer.enter() = Some(timer);
            }
            ActorEvent::FinishNow(generation) => {
                if self
                    .finish_timer
                    .enter()
                    .is_some_and(|t| t.generation() == generation)
                {
                    self.station.finish();
                }
            }
        }
    }
}

impl LatticeSource for CustomActor {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        let me: Arc<dyn LatticeSource> = self.clone();
        self.station.add_downstream(me, downstream);
    }

    fn pull(
        &self,
        consumer: &mut dyn FnMut(FrameBox),
        stop: &mut dyn FnMut(&FrameBox) -> bool,
        demand: u64,
    ) -> u64 {
        self.station.pull(consumer, stop, demand)
    }

    fn request(&self, demand: u64) {
        self.station.request(demand);
    }

    fn complete(&self) {
        self.station.complete();
    }

    fn is_complete(&self) -> bool {
        self.station.is_complete()
    }
}

#[test]
fn station_runs_custom_drive_actor_emits_frames_fires_timeouts_and_completes() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let emitted_sum = Arc::new(AtomicUsize::new(0));
    let actor = CustomActor::new(clock, emitted_sum.clone());

    let done = Arc::new(AtomicBool::new(false));
    assert!(
        actor
            .station()
            .on_complete({
                let done = done.clone();
                Box::new(move || done.store(true, Ordering::Release))
            })
            .is_ok()
    );
    // Second registration is refused and returns the callback untouched.
    assert!(actor.station().on_complete(Box::new(|| {})).is_err());

    let rx = CollectingReceiver::new();
    actor.clone().add_downstream(rx.clone());

    // Deliver events via both Post::new frame and direct Station::post.
    let exec = DefaultExecutor::new();
    let post_frame = Post::new(actor.clone(), ActorEvent::Emit(10));
    exec.run(post_frame);
    actor.station().post(ActorEvent::Emit(25));
    actor.station().post(ActorEvent::ScheduleFinish);

    // Request pushes the key frame; executing it runs all three events and emits 2 ready frames.
    actor.request(1);
    let pushed = rx.drain();
    assert_eq!(pushed.len(), 1);
    for frame in pushed {
        exec.run(frame);
    }
    assert!(actor.station().has_ready());
    assert_eq!(*actor.seen.enter(), vec![10, 25]);

    // Pull ready frames synchronously without running Drive::run.
    let pulled = RefCell::new(Vec::new());
    let n = actor.pull(&mut |f| pulled.borrow_mut().push(f), &mut |_| false, 8);
    assert_eq!(n, 2);
    for frame in pulled.into_inner() {
        exec.run(frame);
    }
    assert_eq!(emitted_sum.load(Ordering::Relaxed), 35);
    assert!(!actor.station().is_complete());

    // Advance virtual clock past the armed timeout and drive the key frame to finish cleanly.
    step.advance_by(Duration::from_secs(5));
    actor.request(4);
    for frame in rx.drain() {
        exec.run(frame);
    }
    assert!(actor.station().is_finishing());
    assert!(actor.station().is_complete());
    assert!(done.load(Ordering::Acquire));
    assert!(rx.completed.load(Ordering::Acquire));
}

#[test]
fn ready_queue_and_weak_ready_sink_refuse_after_drop_or_finish() {
    let queue = Arc::new(ReadyQueue::new());
    let weak = WeakReadySink::new(&queue);
    let downstream = DownstreamSlot::new();
    let sum = Arc::new(AtomicUsize::new(0));

    // Attach a receiver so `drain_to_receiver` can be exercised directly.
    let step = StepClock::new();
    let source = CustomActor::new(Clock::stepped(step), sum.clone());
    let rx = CollectingReceiver::new();
    downstream.attach(source, rx.clone());

    // `try_complete_if_drained` is a no-op before `finish` / `mark_finishing`, leaving the queue open.
    assert!(!queue.try_complete_if_drained(&downstream));
    assert!(!downstream.is_complete());

    let mk = |tag| {
        FrameBox::new(
            FrameHeader::new(tag),
            TagFrame {
                tag,
                ran: sum.clone(),
            },
        )
    };
    assert!(weak.offer(mk(3)).is_ok());
    assert!(queue.has_ready());

    // `drain_to_receiver` with demand == 0 is a no-op returning `(0, false)`.
    let fast_rx = downstream.fast_receiver().unwrap();
    assert_eq!(
        queue.drain_to_receiver(&downstream, &fast_rx, 0),
        (0, false)
    );
    assert!(queue.has_ready());
    assert!(rx.drain().is_empty());

    // Finish refuses new offers while allowing already-queued frames to drain.
    assert!(!queue.finish(&downstream));
    assert!(weak.offer(mk(9)).is_err());

    let exec = DefaultExecutor::new();
    let (pulled, completed) = queue.pull(&downstream, &mut |f| exec.run(f), &mut |_| false, 4);
    assert_eq!(pulled, 1);
    assert!(completed);
    assert_eq!(sum.load(Ordering::Relaxed), 3);

    // Dropping the queue causes WeakReadySink::offer to return Err(frame) untouched.
    drop(queue);
    assert!(weak.offer(mk(4)).is_err());
}

#[test]
fn stream_tx_budget_try_reserve_release_and_close() {
    let queue = Arc::new(ReadyQueue::new());
    let sink: Arc<dyn FrameSink> = Arc::new(WeakReadySink::new(&queue));
    let budget = StreamTxBudget::new(100, Some(sink));

    assert_eq!(budget.try_reserve(0), ReserveOutcome::Reserved);
    assert_eq!(budget.try_reserve(60), ReserveOutcome::Reserved);
    assert_eq!(budget.unsent_bytes(), 60);
    assert_eq!(budget.try_reserve(41), ReserveOutcome::Full);
    assert_eq!(budget.unsent_bytes(), 60);

    assert_eq!(budget.release(20), 40);
    assert_eq!(budget.try_reserve(60), ReserveOutcome::Reserved);
    assert_eq!(budget.unsent_bytes(), 100);

    budget.close();
    assert!(budget.is_closed());
    assert_eq!(budget.try_reserve(1), ReserveOutcome::Closed);

    // Overflowing `cur + bytes` against `cap == usize::MAX` returns Full rather than saturating.
    let huge = StreamTxBudget::new(usize::MAX, None);
    assert_eq!(huge.try_reserve(100), ReserveOutcome::Reserved);
    assert_eq!(huge.try_reserve(usize::MAX), ReserveOutcome::Full);
    assert_eq!(huge.unsent_bytes(), 100);
}

#[cfg(feature = "tls")]
#[test]
fn tls12_gcm_tx_explicit_iv_flips_msb_and_clears_low_bits() {
    use euhedral_net::tls::tls12_gcm_tx_explicit_iv;

    assert_eq!(
        tls12_gcm_tx_explicit_iv([0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF]),
        [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    );
    assert_eq!(
        tls12_gcm_tx_explicit_iv([0xFF, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77]),
        [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    );
}

#[cfg(any(target_os = "linux", target_os = "android", windows))]
#[test]
fn http_server_handle_intake_closed_methods_are_public() {
    use euhedral_net::HttpServerHandle;

    let _: fn(&HttpServerHandle, FrameBox) = HttpServerHandle::on_intake_closed;
    let _: fn(&HttpServerHandle) -> bool = HttpServerHandle::is_intake_closed;
}

#[cfg(feature = "http2")]
#[test]
fn h2_conn_is_goaway_finalized_is_public() {
    use euhedral_net::proto::h2::H2Conn;

    let _: fn(&H2Conn) -> bool = H2Conn::is_goaway_finalized;
}

#[test]
fn dns_from_system_returns_valid_config() {
    use euhedral_net::DnsResolverConfig;

    let cfg = DnsResolverConfig::from_system();
    assert!(cfg.validate().is_ok());
}
