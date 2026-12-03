use super::*;
use crate::frames::FrameBox;
use crate::impls::FrameManager;
use std::collections::VecDeque;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, PoisonError};

type Log = Arc<Mutex<Vec<&'static str>>>;

fn note(log: &Log, event: &'static str) {
    log.lock()
        .unwrap_or_else(PoisonError::into_inner)
        .push(event);
}

fn events(log: &Log) -> Vec<&'static str> {
    log.lock().unwrap_or_else(PoisonError::into_inner).clone()
}

/// What the test stepper does after a step while alive.
enum Plan {
    Advance(u64),
    Park,
    Finish,
}

/// A sink that takes frames into a queue, or refuses them.
struct TestSink {
    queue: Mutex<VecDeque<FrameBox>>,
    refuse: AtomicBool,
    kill_on_refuse: Mutex<Option<Arc<AtomicBool>>>,
}

impl TestSink {
    fn new(refuse: bool) -> Arc<Self> {
        Arc::new(Self {
            queue: Mutex::new(VecDeque::new()),
            refuse: AtomicBool::new(refuse),
            kill_on_refuse: Mutex::new(None),
        })
    }

    fn poll(&self) -> Option<FrameBox> {
        self.queue.lock().unwrap().pop_front()
    }
}

impl FrameSink for TestSink {
    fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
        if self.refuse.load(Ordering::Acquire) {
            if let Some(kill_switch) = &*self.kill_on_refuse.lock().unwrap() {
                kill_switch.store(true, Ordering::Release);
            }
            return Err(frame);
        }
        self.queue.lock().unwrap().push_back(frame);
        Ok(())
    }
}

/// Parks frames into a list.
struct TestParker(Arc<Mutex<Vec<TypedFrame<StepFrame<TestStepper>>>>>);

impl Parker<TestStepper> for TestParker {
    fn park(self, frame: TypedFrame<StepFrame<TestStepper>>) {
        self.0.lock().unwrap().push(frame);
    }
}

struct TestStepper {
    plan: Plan,
    sink: Arc<TestSink>,
    parked: Arc<Mutex<Vec<TypedFrame<StepFrame<TestStepper>>>>>,
    log: Log,
}

impl Stepper for TestStepper {
    type Parker = TestParker;
    type Terminal = &'static str;

    fn execute_step(&mut self) -> Result<(), FrameError> {
        note(&self.log, "execute");
        Ok(())
    }

    fn next_step(&mut self, _header: &FrameHeader, alive: bool) -> NextStep<Self> {
        note(&self.log, if alive { "next_alive" } else { "next_dead" });
        match (&self.plan, alive) {
            (_, false) | (Plan::Finish, _) => NextStep::Finish("finished"),
            (Plan::Advance(hash), true) => NextStep::Advance {
                routing_hash: *hash,
            },
            (Plan::Park, true) => NextStep::Park(TestParker(Arc::clone(&self.parked))),
        }
    }

    fn sink(&self) -> Arc<dyn FrameSink> {
        self.sink.clone()
    }

    fn refused(&mut self, alive: bool) -> &'static str {
        if alive {
            "refused_alive"
        } else {
            "refused_dead"
        }
    }

    fn failed(&mut self, _error: FrameError) -> &'static str {
        "failed"
    }

    fn reset(&mut self, _header: &mut FrameHeader) {
        note(&self.log, "reset");
    }
}

struct Fixture {
    manager: Arc<Mutex<FrameManager<(), StepFrame<TestStepper>>>>,
    sink: Arc<TestSink>,
    parked: Arc<Mutex<Vec<TypedFrame<StepFrame<TestStepper>>>>>,
    log: Log,
}

impl Fixture {
    fn new(refuse: bool) -> Self {
        Self {
            manager: Arc::new(Mutex::new(FrameManager::new())),
            sink: TestSink::new(refuse),
            parked: Arc::default(),
            log: Arc::default(),
        }
    }

    fn frame(
        &self,
        plan: Plan,
        kill_switch: Option<Arc<AtomicBool>>,
    ) -> TypedFrame<StepFrame<TestStepper>> {
        let stepper = TestStepper {
            plan,
            sink: Arc::clone(&self.sink),
            parked: Arc::clone(&self.parked),
            log: Arc::clone(&self.log),
        };
        let recycler = self.manager.lock().unwrap().recycler();
        StepFrame::new(
            FrameHeader::with_kill_switch(5, kill_switch),
            stepper,
            recycler,
        )
    }

    fn pooled(&self) -> bool {
        self.manager.lock().unwrap().get().is_some()
    }
}

fn address(frame: &FrameBox) -> *const FrameHeader {
    frame.header()
}

#[test]
fn advance_reoffers_the_same_frame_with_the_new_header_and_no_pool_traffic() {
    let fixture = Fixture::new(false);
    let mut frame = fixture.frame(Plan::Advance(0xABCD), None);
    let before = address(frame.as_box());
    frame.execute().unwrap();
    frame.do_finally();

    let offered = fixture.sink.poll().expect("the frame is re-offered");
    assert_eq!(address(&offered), before);
    assert_eq!(offered.header().routing_hash(), 0xABCD);
    assert_eq!(events(&fixture.log), ["execute", "next_alive"]);
    assert!(!fixture.pooled());
    assert_eq!(fixture.manager.lock().unwrap().total_recycled(), 0);
}

#[test]
fn park_hands_the_typed_frame_over_untouched() {
    let fixture = Fixture::new(false);
    let mut frame = fixture.frame(Plan::Park, None);
    let before = address(frame.as_box());
    let hash = frame.header().routing_hash();
    let observed = Arc::new(AtomicBool::new(false));
    let seen = Arc::clone(&observed);
    frame.observe(move |_| seen.store(true, Ordering::Release));
    frame.do_finally();

    let parked = fixture
        .parked
        .lock()
        .unwrap()
        .pop()
        .expect("the frame is parked");
    assert_eq!(address(parked.as_box()), before);
    assert_eq!(parked.header().routing_hash(), hash);
    assert!(fixture.sink.poll().is_none());
    assert_eq!(events(&fixture.log), ["next_alive"]);
    assert!(!observed.load(Ordering::Acquire));
    assert!(!fixture.pooled());
}

#[test]
fn finish_recycles_before_the_observer_and_the_observer_before_the_completion() {
    let fixture = Fixture::new(false);
    let mut frame = fixture.frame(Plan::Finish, None);
    let (log, manager) = (Arc::clone(&fixture.log), Arc::clone(&fixture.manager));
    frame.observe(move |terminal| {
        assert_eq!(terminal, "finished");
        let recycled = manager.lock().unwrap().get().is_some();
        note(
            &log,
            if recycled {
                "observer_after_recycle"
            } else {
                "observer_before_recycle"
            },
        );
    });
    let log = Arc::clone(&fixture.log);
    frame.on_completion(Arc::new(move || note(&log, "completion")));
    frame.do_finally();

    assert_eq!(
        events(&fixture.log),
        [
            "next_alive",
            "reset",
            "observer_after_recycle",
            "completion"
        ]
    );
}

#[test]
fn completion_runs_when_the_observer_panics() {
    let fixture = Fixture::new(false);
    let mut frame = fixture.frame(Plan::Finish, None);
    frame.observe(|_| panic!("observer failure"));
    let log = Arc::clone(&fixture.log);
    frame.on_completion(Arc::new(move || note(&log, "completion")));
    let result = catch_unwind(AssertUnwindSafe(|| frame.do_finally()));

    assert!(result.is_err());
    assert_eq!(events(&fixture.log).last(), Some(&"completion"));
}

#[test]
fn a_refused_advance_finishes_in_core_with_the_frame_back_in_its_pool() {
    let fixture = Fixture::new(true);
    let mut frame = fixture.frame(Plan::Advance(9), None);
    let terminals = Arc::new(Mutex::new(Vec::new()));
    let seen = Arc::clone(&terminals);
    frame.observe(move |terminal| seen.lock().unwrap().push(terminal));
    frame.do_finally();

    assert_eq!(*terminals.lock().unwrap(), ["refused_alive"]);
    assert!(fixture.sink.poll().is_none());
    assert!(fixture.pooled());
}

#[test]
fn a_refused_advance_of_a_frame_killed_meanwhile_finishes_as_dead() {
    let fixture = Fixture::new(true);
    let kill_switch = Arc::new(AtomicBool::new(false));
    *fixture.sink.kill_on_refuse.lock().unwrap() = Some(Arc::clone(&kill_switch));
    let mut frame = fixture.frame(Plan::Advance(9), Some(kill_switch));
    let terminals = Arc::new(Mutex::new(Vec::new()));
    let seen = Arc::clone(&terminals);
    frame.observe(move |terminal| seen.lock().unwrap().push(terminal));
    frame.do_finally();

    assert_eq!(*terminals.lock().unwrap(), ["refused_dead"]);
}

#[test]
fn a_dead_frame_is_cleaned_up_and_does_no_forward_work() {
    let fixture = Fixture::new(false);
    let kill_switch = Arc::new(AtomicBool::new(true));
    let mut frame = fixture.frame(Plan::Advance(9), Some(kill_switch));
    let terminals = Arc::new(Mutex::new(Vec::new()));
    let seen = Arc::clone(&terminals);
    frame.observe(move |terminal| seen.lock().unwrap().push(terminal));
    assert!(!frame.is_alive());
    frame.do_finally();

    assert_eq!(events(&fixture.log), ["next_dead", "reset"]);
    assert_eq!(*terminals.lock().unwrap(), ["finished"]);
    assert!(fixture.sink.poll().is_none());
    assert!(fixture.pooled());
}

#[test]
fn a_failed_step_ends_with_the_steppers_failure_terminal() {
    let fixture = Fixture::new(false);
    let mut frame = fixture.frame(Plan::Advance(9), None);
    let terminals = Arc::new(Mutex::new(Vec::new()));
    let seen = Arc::clone(&terminals);
    frame.observe(move |terminal| seen.lock().unwrap().push(terminal));
    frame.do_finally_with_error(FrameError::failed("broken"));

    assert_eq!(*terminals.lock().unwrap(), ["failed"]);
    assert!(fixture.sink.poll().is_none());
    assert!(fixture.pooled());
}
