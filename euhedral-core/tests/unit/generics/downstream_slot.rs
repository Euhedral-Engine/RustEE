use super::*;
use crate::generics::LatticeTerminal;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::{Barrier, Mutex};
use std::thread;

/// A source that is only the identity `attach` hands on.
struct Nothing;

impl LatticeSource for Nothing {
    fn add_downstream(self: Arc<Self>, _downstream: Arc<dyn LatticeReceiver>) {}
    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }
    fn request(&self, _demand: u64) {}
    fn complete(&self) {}
    fn is_complete(&self) -> bool {
        false
    }
}

fn source() -> Arc<dyn LatticeSource> {
    Arc::new(Nothing)
}

/// Counts what it is told.
#[derive(Default)]
struct Counting {
    completes: AtomicUsize,
    errors: Mutex<Vec<String>>,
    upstreams: AtomicUsize,
}

impl LatticeTerminal for Counting {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {
        self.upstreams.fetch_add(1, SeqCst);
    }
}

impl LatticeReceiver for Counting {
    fn push(&self, _frame: FrameBox) {}

    fn on_complete(&self) {
        self.completes.fetch_add(1, SeqCst);
    }

    fn on_error(&self, error: Failure) {
        self.errors.lock().unwrap().push(error.to_string());
    }
}

#[test]
fn attach_then_complete_tells_the_receiver_once() {
    let slot = DownstreamSlot::new();
    let receiver = Arc::new(Counting::default());
    slot.attach(source(), receiver.clone());
    assert_eq!(receiver.upstreams.load(SeqCst), 1);
    assert!(slot.receiver().is_some());
    assert!(slot.complete());
    assert!(!slot.complete());
    assert_eq!(receiver.completes.load(SeqCst), 1);
    assert!(slot.is_complete());
}

#[test]
fn complete_before_attach_tells_the_late_receiver_once() {
    let slot = DownstreamSlot::new();
    assert!(slot.complete());
    let receiver = Arc::new(Counting::default());
    slot.attach(source(), receiver.clone());
    assert_eq!(receiver.completes.load(SeqCst), 1);
    assert!(slot.receiver().is_none());
    assert!(!slot.complete());
    assert_eq!(receiver.completes.load(SeqCst), 1);
}

#[test]
fn a_second_attach_is_refused_with_an_error() {
    let slot = DownstreamSlot::new();
    let first = Arc::new(Counting::default());
    let second = Arc::new(Counting::default());
    slot.attach(source(), first.clone());
    slot.attach(source(), second.clone());
    assert_eq!(
        *second.errors.lock().unwrap(),
        ["the source already has a downstream"]
    );
    assert_eq!(second.upstreams.load(SeqCst), 0);
    assert!(first.errors.lock().unwrap().is_empty());
    assert!(slot.receiver().is_some());
    slot.complete();
    assert_eq!(first.completes.load(SeqCst), 1);
    assert_eq!(second.completes.load(SeqCst), 0);
}

#[test]
fn attach_racing_complete_tells_the_receiver_exactly_once() {
    const ROUNDS: usize = 10_000;
    let barrier = Arc::new(Barrier::new(2));
    let slots: Arc<Vec<DownstreamSlot>> =
        Arc::new((0..ROUNDS).map(|_| DownstreamSlot::new()).collect());
    let receivers: Arc<Vec<Arc<Counting>>> =
        Arc::new((0..ROUNDS).map(|_| Arc::new(Counting::default())).collect());
    let completer = {
        let (slots, barrier) = (slots.clone(), barrier.clone());
        thread::spawn(move || {
            barrier.wait();
            for slot in slots.iter() {
                slot.complete();
            }
        })
    };
    barrier.wait();
    for (slot, receiver) in slots.iter().zip(receivers.iter()) {
        slot.attach(source(), receiver.clone());
    }
    completer.join().unwrap();
    for (round, receiver) in receivers.iter().enumerate() {
        assert_eq!(receiver.completes.load(SeqCst), 1, "round {round}");
    }
}

#[test]
fn receiver_is_none_after_complete_and_the_arc_lives_until_the_slot_drops() {
    let slot = DownstreamSlot::new();
    let receiver = Arc::new(Counting::default());
    slot.attach(source(), receiver.clone());
    assert_eq!(Arc::strong_count(&receiver), 2);
    slot.complete();
    assert!(slot.receiver().is_none());
    assert_eq!(
        Arc::strong_count(&receiver),
        2,
        "a reader may still hold the slot's Arc"
    );
    drop(slot);
    assert_eq!(Arc::strong_count(&receiver), 1);
}

#[test]
fn fast_receiver_resolves_interceptor_default_executor_and_custom_fallback() {
    use crate::flow_control::testing::{Fate, Fates, TestReceiver, Tracked, frame};
    use crate::flow_control::{LatticeEdge, LatticeVertex, UpstreamHandle, UpstreamRegistry};
    use crate::generics::CloneableObject;
    use crate::ingest::{IngestSink, QueueIngestSink};
    use euhedral_hardware_utils::util::CpuSet;
    use std::sync::atomic::AtomicBool;

    // Custom receiver resolves to `FastReceiverKind::Custom`.
    let custom_slot = DownstreamSlot::new();
    assert!(custom_slot.fast_receiver().is_none());
    let custom = Arc::new(Counting::default());
    custom_slot.attach(source(), custom.clone());
    assert!(matches!(
        custom_slot.fast_receiver().map(FastReceiverRef::kind),
        Some(FastReceiverKind::Custom(_))
    ));
    assert!(custom_slot.complete());
    assert!(custom_slot.fast_receiver().is_none());

    // Built-in `UpstreamInterceptor` resolves to `FastReceiverKind::Interceptor` and routes frames.
    let registry = UpstreamRegistry::with_topology(4, CpuSet::new());
    let vertex = LatticeVertex::new(&registry, "slot-test", 1);
    let edge = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    let downstream = TestReceiver::new();
    edge.add_downstream(downstream.clone());
    vertex.set_drain(true);
    assert!(vertex.set_downstream_mapping(&[0], &[Some(edge.clone())]));
    vertex.set_drain(false);

    let sink = QueueIngestSink::new();
    let interceptor = vertex.ingest(sink.delegate()).unwrap();
    let slot = DownstreamSlot::new();
    assert!(slot.fast_receiver().is_none());
    slot.attach(source(), interceptor.clone());
    let fast = slot.fast_receiver().expect("slot is live");
    assert!(matches!(fast.kind(), FastReceiverKind::Interceptor(_)));
    fast.push(frame(77));
    assert_eq!(downstream.received(), [77]);
    assert!(slot.complete());
    assert!(slot.fast_receiver().is_none());
    assert!(interceptor.is_complete());

    // Built-in `DefaultExecutor` (`ExecutionTerminal<DefaultExecutor>`) resolves to
    // `FastReceiverKind::DefaultExec` and runs frames directly.
    struct CaptureSlot {
        slot: DownstreamSlot,
    }
    impl LatticeSource for CaptureSlot {
        fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
            self.slot.attach(self.clone(), downstream);
        }
        fn pull(
            &self,
            _consumer: &mut dyn FnMut(FrameBox),
            _stop: &mut dyn FnMut(&FrameBox) -> bool,
            _demand: u64,
        ) -> u64 {
            0
        }
        fn request(&self, _demand: u64) {}
        fn complete(&self) {
            self.slot.complete();
        }
        fn is_complete(&self) -> bool {
            self.slot.is_complete()
        }
    }

    let capture = Arc::new(CaptureSlot {
        slot: DownstreamSlot::new(),
    });
    assert!(capture.slot.fast_receiver().is_none());
    Arc::new(DefaultExecutor::new()).input(capture.clone());
    let exec_fast = capture.slot.fast_receiver().expect("executor is attached");
    assert!(matches!(exec_fast.kind(), FastReceiverKind::DefaultExec(_)));
    let fates = Fates::default();
    exec_fast.push(Tracked::new(88, &fates));
    assert_eq!(*fates.lock().unwrap(), [(88, Fate::Finished)]);
    capture.complete();
    assert!(capture.slot.fast_receiver().is_none());
}
