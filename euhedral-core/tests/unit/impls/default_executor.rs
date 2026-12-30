use super::*;
use crate::config::CloneConfig;
use crate::frames::testing::outcome_of;
use crate::frames::{Frame, FrameBox, FrameHeader, PipelineFrame, Status, TypedFrame};
use crate::generics::{
    CloneableObject, FrameSink, LatticeReceiver, LatticeSource, contain_completion_panic,
};
use euhedral_hardware_utils::affinity::{self, PinnedThreadExecutor};
use euhedral_hardware_utils::util::CpuSet;
use std::collections::VecDeque;
use std::panic::panic_any;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

type Log = Arc<Mutex<Vec<String>>>;

#[derive(Clone, Copy)]
enum Behaviour {
    Succeed,
    Cancel,
    Fail,
    Panic,
}

/// A frame that logs its lifecycle and behaves as scripted when executed.
struct Scripted {
    behaviour: Behaviour,
    panic_in_finalizer: bool,
    log: Log,
}

impl Scripted {
    fn new(behaviour: Behaviour, log: &Log) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(1),
            Self {
                behaviour,
                panic_in_finalizer: false,
                log: log.clone(),
            },
        )
    }

    fn dead(behaviour: Behaviour, log: &Log) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::with_kill_switch(1, Some(Arc::new(AtomicBool::new(true)))),
            Self {
                behaviour,
                panic_in_finalizer: false,
                log: log.clone(),
            },
        )
    }

    fn record(&self, event: impl Into<String>) {
        self.log.lock().unwrap().push(event.into());
    }
}

impl Frame for Scripted {
    fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
        self.record("execute");
        match self.behaviour {
            Behaviour::Succeed => Ok(()),
            Behaviour::Cancel => Err(FrameError::Cancelled),
            Behaviour::Fail => Err(FrameError::failed("scripted failure")),
            Behaviour::Panic => panic!("scripted panic"),
        }
    }

    fn do_finally(frame: TypedFrame<Self>) {
        frame.record("finally");
        if frame.panic_in_finalizer {
            panic!("finalizer panic");
        }
    }

    fn do_finally_with_error(frame: TypedFrame<Self>, error: FrameError) {
        frame.record(format!("finally with error: {error}"));
        if frame.panic_in_finalizer {
            panic!("error finalizer panic");
        }
    }
}

fn log() -> Log {
    Arc::new(Mutex::new(Vec::new()))
}

fn events(log: &Log) -> Vec<String> {
    log.lock().unwrap().clone()
}

/// Pushes its frames as demand arrives, and records the demand it was asked for.
#[derive(Default)]
struct TestSource {
    frames: Mutex<VecDeque<FrameBox>>,
    downstream: Mutex<Option<Arc<dyn LatticeReceiver>>>,
    requested: AtomicU64,
}

impl TestSource {
    fn with(frames: Vec<FrameBox>) -> Arc<Self> {
        Arc::new(Self {
            frames: Mutex::new(frames.into()),
            ..Self::default()
        })
    }

    fn deliver(&self) {
        let Some(downstream) = self.downstream.lock().unwrap().clone() else {
            return;
        };
        while self.requested.load(Ordering::Acquire) > 0 {
            let Some(frame) = self.frames.lock().unwrap().pop_front() else {
                return;
            };
            if self.requested.load(Ordering::Acquire) != u64::MAX {
                self.requested.fetch_sub(1, Ordering::AcqRel);
            }
            downstream.push(frame);
        }
    }
}

impl LatticeSource for TestSource {
    fn add_downstream(self: Arc<Self>, downstream: Arc<dyn LatticeReceiver>) {
        *self.downstream.lock().unwrap() = Some(downstream.clone());
        downstream.add_upstream(self);
    }

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    fn request(&self, demand: u64) {
        self.requested.store(demand, Ordering::Release);
        self.deliver();
    }

    fn complete(&self) {}

    fn is_complete(&self) -> bool {
        false
    }
}

impl FrameSink for TestSource {
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        self.frames.lock().unwrap().push_back(frame);
        self.deliver();
        Ok(())
    }
}

#[test]
fn constructors_set_the_cpu() {
    assert_eq!(DefaultExecutor::new().cpu(), None);
    assert_eq!(DefaultExecutor::default().cpu(), None);
    assert_eq!(DefaultExecutor::on_cpu(3).cpu(), Some(3));
}

#[test]
fn a_clone_runs_on_the_first_effective_cpu() {
    let executor = DefaultExecutor::on_cpu(0);
    let config = CloneConfig::new("shard", 1, CpuSet::from_iter([5, 4]));
    assert_eq!(executor.clone_for(&config).cpu(), Some(4));
    let empty = CloneConfig::new("shard", 1, CpuSet::new());
    assert_eq!(executor.clone_for(&empty).cpu(), None);
}

#[test]
fn clone_object_makes_a_new_executor() {
    let executor: Arc<dyn CloneableObject> = Arc::new(DefaultExecutor::on_cpu(0));
    let clone = executor.clone_object(&CloneConfig::new("", 0, CpuSet::new()));
    assert!(!Arc::ptr_eq(&executor, &clone));
}

#[test]
fn clone_object_on_a_pinned_executor_makes_a_new_executor() {
    let Some(cpu) = affinity::base_mask().first() else {
        return;
    };
    let _turn = crate::control_plane::testing::pinned_turn();
    let pinned = PinnedThreadExecutor::get_or_create(cpu, "executor-test").unwrap();
    let executor: Arc<dyn CloneableObject> = Arc::new(DefaultExecutor::on_cpu(cpu));
    let config = CloneConfig::new("", 0, CpuSet::from_iter([cpu]));
    let clone = executor.clone_object_on(&config, &pinned);
    assert!(!Arc::ptr_eq(&executor, &clone));
}

#[test]
fn input_requests_unbounded_demand_and_runs_every_pushed_frame() {
    let log = log();
    let source = TestSource::with(vec![
        Scripted::new(Behaviour::Succeed, &log).into_box(),
        Scripted::new(Behaviour::Succeed, &log).into_box(),
    ]);
    Arc::new(DefaultExecutor::new()).input(source.clone());

    assert_eq!(source.requested.load(Ordering::Acquire), u64::MAX);
    assert_eq!(events(&log), ["execute", "finally", "execute", "finally"]);
}

#[test]
fn a_dead_frame_is_finalized_without_running() {
    let log = log();
    DefaultExecutor::new().run(Scripted::dead(Behaviour::Succeed, &log).into_box());
    assert_eq!(events(&log), ["finally"]);
}

#[test]
fn a_cancelled_frame_finishes_normally() {
    let log = log();
    DefaultExecutor::new().run(Scripted::new(Behaviour::Cancel, &log).into_box());
    assert_eq!(events(&log), ["execute", "finally"]);
}

#[test]
fn a_failed_frame_finishes_with_its_error() {
    let log = log();
    DefaultExecutor::new().run(Scripted::new(Behaviour::Fail, &log).into_box());
    assert_eq!(
        events(&log),
        [
            "execute",
            "finally with error: frame failed: scripted failure"
        ]
    );
}

#[test]
fn a_panicking_frame_finishes_with_the_panic_as_its_error() {
    let log = log();
    let executor = DefaultExecutor::new();
    executor.run(Scripted::new(Behaviour::Panic, &log).into_box());
    executor.run(Scripted::new(Behaviour::Succeed, &log).into_box());
    assert_eq!(
        events(&log),
        [
            "execute",
            "finally with error: frame failed: scripted panic",
            "execute",
            "finally"
        ]
    );
}

#[test]
fn a_panicking_finalizer_does_not_escape_the_executor() {
    let log = log();
    let executor = DefaultExecutor::new();
    for behaviour in [Behaviour::Succeed, Behaviour::Fail] {
        let mut frame = Scripted::new(behaviour, &log);
        frame.panic_in_finalizer = true;
        executor.run(frame.into_box());
    }
    executor.run(Scripted::new(Behaviour::Succeed, &log).into_box());
    assert_eq!(
        events(&log),
        [
            "execute",
            "finally",
            "execute",
            "finally with error: frame failed: scripted failure",
            "execute",
            "finally",
        ]
    );
}

#[test]
fn a_custom_executor_supplies_execute_and_clone() {
    struct Counting {
        cpu: Option<usize>,
        executed: Arc<AtomicUsize>,
    }

    impl AbstractExecutor for Counting {
        fn cpu(&self) -> Option<usize> {
            self.cpu
        }

        fn execute(&self, frame: &mut FrameBox) -> Result<(), FrameError> {
            self.executed.fetch_add(1, Ordering::Relaxed);
            DefaultExecutor::new().execute(frame)
        }

        fn hook_on_clone(&self, cpu: Option<usize>) -> Self {
            Self {
                cpu,
                executed: self.executed.clone(),
            }
        }
    }

    let executed = Arc::new(AtomicUsize::new(0));
    let original = Counting {
        cpu: None,
        executed: executed.clone(),
    };
    let clone = Arc::new(original.clone_for(&CloneConfig::new("", 0, CpuSet::from_iter([2]))));
    assert_eq!(clone.cpu(), Some(2));

    let log = log();
    let source = TestSource::with(vec![
        Scripted::new(Behaviour::Succeed, &log).into_box(),
        Scripted::dead(Behaviour::Succeed, &log).into_box(),
    ]);
    clone.input(source);
    assert_eq!(
        executed.load(Ordering::Relaxed),
        1,
        "dead frames never reach execute"
    );
    assert_eq!(events(&log), ["execute", "finally", "finally"]);
}

#[test]
fn an_attached_executor_drives_a_pipeline_to_completion() {
    let source = TestSource::with(Vec::new());
    Arc::new(DefaultExecutor::new()).input(source.clone());

    let output = Arc::new(Mutex::new(Vec::new()));
    let consumer_output = output.clone();
    let mut chains = PipelineFrame::<u32>::builder()
        .fan_out(|value| value + 1)
        .fan_in(|value| value * 10)
        .compose_fanned_out(
            source.clone(),
            move |value| consumer_output.lock().unwrap().push(value),
            Arc::new(AtomicBool::new(false)),
        );
    let mut outcomes = Vec::new();
    for input in 0..3 {
        let mut chain = chains.get_or_create(input);
        outcomes.push(outcome_of(&mut chain));
        assert!(source.offer(chain.into_box()).is_ok());
    }

    assert_eq!(*output.lock().unwrap(), [10, 20, 30]);
    let statuses: Vec<_> = outcomes
        .iter()
        .map(|outcome| outcome.take().map(|outcome| outcome.status()))
        .collect();
    assert_eq!(statuses, [Some(Status::Success); 3]);
}

#[test]
fn a_panicking_pipeline_stage_still_reports_its_outcome() {
    let source = TestSource::with(Vec::new());
    Arc::new(DefaultExecutor::new()).input(source.clone());
    let mut chains = PipelineFrame::<u32>::builder()
        .fan_out(|value: u32| -> u32 { panic!("stage {value} broke") })
        .compose_fanned_out(source.clone(), |_| {}, Arc::new(AtomicBool::new(false)));
    let mut chain = chains.get_or_create(7);
    let outcome = outcome_of(&mut chain);

    assert!(source.offer(chain.into_box()).is_ok());
    assert_eq!(
        outcome.take().unwrap().failure().unwrap().to_string(),
        "stage 7 broke"
    );
    assert_eq!(chains.recycle_queue_size(), 1);
}

#[test]
fn run_batch_handles_empty_batch() {
    let executor = DefaultExecutor::new();
    let mut batch: Vec<FrameBox> = Vec::with_capacity(4);
    executor.run_batch(&mut batch);
    assert!(batch.is_empty());
    assert_eq!(batch.capacity(), 4);
}

#[test]
fn run_batch_executes_normal_cancelled_failed_and_dead_frames_and_preserves_capacity() {
    let executor = DefaultExecutor::new();
    let log = log();
    let mut batch = Vec::with_capacity(8);
    batch.push(Scripted::new(Behaviour::Succeed, &log).into_box());
    batch.push(Scripted::new(Behaviour::Cancel, &log).into_box());
    batch.push(Scripted::new(Behaviour::Fail, &log).into_box());
    batch.push(Scripted::dead(Behaviour::Succeed, &log).into_box());
    batch.push(Scripted::new(Behaviour::Succeed, &log).into_box());

    executor.run_batch(&mut batch);

    assert!(batch.is_empty());
    assert!(batch.capacity() >= 8);
    assert_eq!(
        events(&log),
        [
            "execute",
            "finally",
            "execute",
            "finally",
            "execute",
            "finally with error: frame failed: scripted failure",
            "finally",
            "execute",
            "finally",
        ]
    );
}

#[test]
fn run_batch_recovers_from_mid_batch_execute_panic_and_runs_remaining_frames() {
    let executor = DefaultExecutor::new();
    let log = log();
    let mut batch = vec![
        Scripted::new(Behaviour::Succeed, &log).into_box(),
        Scripted::new(Behaviour::Panic, &log).into_box(),
        Scripted::new(Behaviour::Succeed, &log).into_box(),
    ];

    executor.run_batch(&mut batch);

    assert!(batch.is_empty());
    assert_eq!(
        events(&log),
        [
            "execute",
            "finally",
            "execute",
            "finally with error: frame failed: scripted panic",
            "execute",
            "finally",
        ]
    );
}

#[test]
fn run_batch_recovers_from_mid_batch_finalizer_panic_and_runs_remaining_frames() {
    let executor = DefaultExecutor::new();
    let log = log();
    let mut panicking_finalizer = Scripted::new(Behaviour::Succeed, &log);
    panicking_finalizer.panic_in_finalizer = true;
    let mut dead_panicking_finalizer = Scripted::dead(Behaviour::Succeed, &log);
    dead_panicking_finalizer.panic_in_finalizer = true;

    let mut batch = vec![
        Scripted::new(Behaviour::Succeed, &log).into_box(),
        panicking_finalizer.into_box(),
        Scripted::new(Behaviour::Succeed, &log).into_box(),
        dead_panicking_finalizer.into_box(),
        Scripted::new(Behaviour::Succeed, &log).into_box(),
    ];

    executor.run_batch(&mut batch);

    assert!(batch.is_empty());
    assert_eq!(
        events(&log),
        [
            "execute", "finally", "execute", "finally", "execute", "finally", "finally", "execute",
            "finally",
        ]
    );
}

#[test]
fn run_batch_recovers_when_both_execute_and_error_finalizer_panic() {
    struct DoublePanic(Log);

    impl Frame for DoublePanic {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            self.0.lock().unwrap().push("double-execute".into());
            panic!("execute boom");
        }

        fn do_finally_with_error(frame: TypedFrame<Self>, error: FrameError) {
            frame
                .0
                .lock()
                .unwrap()
                .push(format!("double-finally-error: {error}"));
            panic!("error finalizer boom");
        }
    }

    let executor = DefaultExecutor::new();
    let log = log();
    let mut batch = vec![
        Scripted::new(Behaviour::Succeed, &log).into_box(),
        FrameBox::new(FrameHeader::new(2), DoublePanic(log.clone())),
        Scripted::new(Behaviour::Succeed, &log).into_box(),
    ];

    executor.run_batch(&mut batch);

    assert!(batch.is_empty());
    assert_eq!(
        events(&log),
        [
            "execute",
            "finally",
            "double-execute",
            "double-finally-error: frame failed: execute boom",
            "execute",
            "finally",
        ]
    );
}

#[test]
fn batch_and_completion_recover_when_panic_payload_drop_panics() {
    struct SecondaryPayload;

    impl Drop for SecondaryPayload {
        fn drop(&mut self) {
            panic!("secondary panic payload was dropped");
        }
    }

    struct Payload(Arc<AtomicUsize>);

    impl Drop for Payload {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
            panic_any(SecondaryPayload);
        }
    }

    struct PanickingFinalizer(Arc<AtomicUsize>);

    impl Frame for PanickingFinalizer {
        fn execute(&mut self, _header: &mut FrameHeader) -> Result<(), FrameError> {
            Ok(())
        }

        fn do_finally(frame: TypedFrame<Self>) {
            panic_any(Payload(frame.0.clone()));
        }
    }

    let dropped = Arc::new(AtomicUsize::new(0));
    contain_completion_panic(|| {
        panic_any(Payload(dropped.clone()));
    });
    assert_eq!(dropped.load(Ordering::Relaxed), 1);

    let log = log();
    let mut batch = vec![
        FrameBox::new(FrameHeader::new(1), PanickingFinalizer(dropped.clone())),
        Scripted::new(Behaviour::Succeed, &log).into_box(),
    ];
    DefaultExecutor::new().run_batch(&mut batch);
    assert_eq!(dropped.load(Ordering::Relaxed), 2);
    assert!(batch.is_empty());
    assert_eq!(events(&log), ["execute", "finally"]);
}

// Tests that observe or change a frame between execution and finalization.
impl DefaultExecutor {
    pub(crate) fn execute_typed<F: Frame>(frame: &mut TypedFrame<F>) -> Result<(), FrameError> {
        frame.execute()
    }

    pub(crate) fn finish_typed<F: Frame>(frame: TypedFrame<F>) {
        frame.do_finally();
    }

    pub(crate) fn fail_typed<F: Frame>(frame: TypedFrame<F>, error: FrameError) {
        frame.do_finally_with_error(error);
    }

    pub(crate) fn recycle_typed<F: Frame>(frame: TypedFrame<F>) {
        frame.recycle();
    }

    pub(crate) fn finish_box(frame: FrameBox) {
        frame.do_finally();
    }

    pub(crate) fn fail_box(frame: FrameBox, error: FrameError) {
        frame.do_finally_with_error(error);
    }
}
