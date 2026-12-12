//! Public-API tests for `DownstreamSlot::fast_receiver` and `FastReceiverRef`.
#![cfg(not(loom))]

use euhedral_core::config::LatticeConfig;
use euhedral_core::control_plane::ControlPlaneLattice;
use euhedral_core::flow_control::{LatticeEdge, LatticeVertex, UpstreamHandle, UpstreamRegistry};
use euhedral_core::frames::{Failure, Frame, FrameBox, FrameError, FrameHeader, TypedFrame};
use euhedral_core::generics::{
    CloneableObject, DownstreamSlot, FastReceiverRef, LatticeReceiver, LatticeSource,
    LatticeTerminal,
};
use euhedral_core::impls::DefaultExecutor;
use euhedral_hardware_utils::affinity::base_mask;
use euhedral_hardware_utils::util::CpuSet;
use std::collections::BTreeSet;
use std::fmt;
use std::sync::Arc;
#[allow(clippy::disallowed_types, reason = "test fixture")]
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
#[allow(clippy::disallowed_types, reason = "test fixture")]
use std::sync::mpsc::{Sender, channel};
use std::time::Duration;

fn assert_fast_receiver_traits<T: Copy + Clone + fmt::Debug + Send + Sync>(_: T) {}

struct SlotSource {
    slot: DownstreamSlot,
}

impl SlotSource {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            slot: DownstreamSlot::new(),
        })
    }
}

impl LatticeSource for SlotSource {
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

#[derive(Default)]
struct RecordingReceiver {
    #[allow(clippy::disallowed_types, reason = "test fixture")]
    received: Mutex<Vec<u64>>,
    completes: AtomicUsize,
}

impl LatticeTerminal for RecordingReceiver {
    fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
}

impl LatticeReceiver for RecordingReceiver {
    fn push(&self, frame: FrameBox) {
        self.received.lock().unwrap().push(frame.header().id_hash());
    }

    fn on_complete(&self) {
        self.completes.fetch_add(1, Ordering::SeqCst);
    }

    fn on_error(&self, _error: Failure) {}
}

struct IdFrame;

impl Frame for IdFrame {}

fn id_frame(id: u64) -> FrameBox {
    FrameBox::new(FrameHeader::new(id), IdFrame)
}

struct LifecycleFrame {
    executed: bool,
    #[allow(clippy::disallowed_types, reason = "test fixture")]
    log: Arc<Mutex<Vec<(u64, bool)>>>,
}

impl Frame for LifecycleFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.executed = true;
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        let id = frame.header().id_hash();
        let executed = frame.executed;
        frame.log.lock().unwrap().push((id, executed));
    }
}

struct ChannelFrame {
    executed: bool,
    #[allow(clippy::disallowed_types, reason = "test fixture")]
    done: Sender<(u64, bool)>,
}

impl Frame for ChannelFrame {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.executed = true;
        Ok(())
    }

    fn do_finally(frame: TypedFrame<Self>) {
        let id = frame.header().id_hash();
        let executed = frame.executed;
        let _ = frame.done.send((id, executed));
    }
}

#[test]
fn fast_receiver_custom_receiver_pushes_and_returns_none_when_not_live() {
    let source = SlotSource::new();
    assert!(source.slot.fast_receiver().is_none());

    let receiver = Arc::new(RecordingReceiver::default());
    source.clone().add_downstream(receiver.clone());

    let fast: FastReceiverRef<'_> = source.slot.fast_receiver().expect("slot is live");
    assert_fast_receiver_traits(fast);
    let fast_copy = fast;
    assert_eq!(format!("{fast:?}"), "FastReceiverRef { .. }");

    fast.push(id_frame(101));
    fast_copy.push(id_frame(102));
    assert_eq!(*receiver.received.lock().unwrap(), [101, 102]);

    source.complete();
    assert!(source.slot.fast_receiver().is_none());
    assert_eq!(receiver.completes.load(Ordering::SeqCst), 1);
}

#[test]
fn fast_receiver_default_executor_runs_live_and_finalizes_killed_frames() {
    let source = SlotSource::new();
    assert!(source.slot.fast_receiver().is_none());

    Arc::new(DefaultExecutor::new()).input(source.clone());

    let fast = source.slot.fast_receiver().expect("executor is attached");
    #[allow(clippy::disallowed_types, reason = "test fixture")]
    let log = Arc::new(Mutex::new(Vec::new()));

    let live = FrameBox::new(
        FrameHeader::new(201),
        LifecycleFrame {
            executed: false,
            log: log.clone(),
        },
    );
    let killed = FrameBox::new(
        FrameHeader::with_kill_switch(202, Some(Arc::new(AtomicBool::new(true)))),
        LifecycleFrame {
            executed: false,
            log: log.clone(),
        },
    );

    fast.push(live);
    fast.push(killed);
    assert_eq!(*log.lock().unwrap(), [(201, true), (202, false)]);

    source.complete();
    assert!(source.slot.fast_receiver().is_none());
}

#[test]
fn fast_receiver_upstream_interceptor_routes_frames_to_downstream() {
    let registry = UpstreamRegistry::with_topology(4, CpuSet::new());
    let vertex = LatticeVertex::new(&registry, "fast-receiver-test", 1);
    let edge = LatticeEdge::new(&registry, Arc::new(AtomicBool::new(false)));
    let downstream = Arc::new(RecordingReceiver::default());
    edge.add_downstream(downstream.clone());
    vertex.set_drain(true);
    assert!(vertex.set_downstream_mapping(&[0], &[Some(edge.clone())]));
    vertex.set_drain(false);

    let source = SlotSource::new();
    assert!(source.slot.fast_receiver().is_none());

    let interceptor = vertex.ingest(source.clone()).unwrap();
    let fast = source
        .slot
        .fast_receiver()
        .expect("interceptor is attached");

    fast.push(id_frame(301));
    fast.push(id_frame(302));
    assert_eq!(*downstream.received.lock().unwrap(), [301, 302]);

    source.complete();
    assert!(source.slot.fast_receiver().is_none());
    assert!(interceptor.is_complete());
}

#[test]
fn fast_receiver_control_plane_lattice_executes_pushed_frames() {
    let first_cpu = base_mask()
        .first()
        .expect("process has at least one allowed CPU");
    let mut config = LatticeConfig::with_executor(DefaultExecutor::new());
    config.name = "fast-receiver-test".into();
    config.allowed_cpus = [first_cpu].into_iter().collect();
    let lattice = ControlPlaneLattice::new(config).unwrap();

    let source = SlotSource::new();
    assert!(source.slot.fast_receiver().is_none());

    let interceptor = lattice.add_upstream(source.clone()).unwrap();
    let fast = source
        .slot
        .fast_receiver()
        .expect("lattice interceptor is attached");

    let (tx, rx) = channel();
    for id in [401_u64, 402] {
        fast.push(FrameBox::new(
            FrameHeader::new(id),
            ChannelFrame {
                executed: false,
                done: tx.clone(),
            },
        ));
    }
    drop(tx);

    let mut finished = BTreeSet::new();
    for _ in 0..2 {
        let (id, executed) = rx
            .recv_timeout(Duration::from_secs(10))
            .expect("frame pushed through DownstreamSlot::fast_receiver never completed on ControlPlaneLattice");
        assert!(executed, "live frame {id} should execute");
        assert!(finished.insert(id), "frame {id} should finish once");
    }
    assert_eq!(finished, BTreeSet::from([401, 402]));

    source.complete();
    assert!(source.slot.fast_receiver().is_none());
    assert!(interceptor.is_complete());
    lattice.close().wait();
}
