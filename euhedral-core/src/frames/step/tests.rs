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

struct TestStepper {
    plan: Plan,
    sink: Arc<TestSink>,
    log: Log,
    /// Carried only by the frame built with it.
    token: u32,
}

impl Stepper for TestStepper {
    type Terminal = &'static str;

    fn execute_step(&mut self) -> Result<(), FrameError> {
        note(&self.log, "execute");
        Ok(())
    }

    fn next_step(&mut self, _header: &FrameHeader) -> NextStep<Self> {
        note(&self.log, "next");
        match &self.plan {
            Plan::Finish => NextStep::Finish("finished"),
            Plan::Advance(hash) => NextStep::Advance {
                routing_hash: *hash,
            },
        }
    }

    fn sink(&self) -> Arc<dyn FrameSink> {
        self.sink.clone()
    }

    fn abandoned(&mut self, alive: bool) -> &'static str {
        if alive { "refused_alive" } else { "dead" }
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
    log: Log,
}

impl Fixture {
    fn new(refuse: bool) -> Self {
        Self {
            manager: Arc::new(Mutex::new(FrameManager::with_capacity(8).unwrap())),
            sink: TestSink::new(refuse),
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
            log: Arc::clone(&self.log),
            token: TOKEN,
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

const TOKEN: u32 = 0xC0FFEE;

#[test]
fn advance_reoffers_the_same_frame_with_the_new_header_and_no_pool_traffic() {
    let fixture = Fixture::new(false);
    let mut frame = fixture.frame(Plan::Advance(0xABCD), None);
    frame.execute().unwrap();
    frame.do_finally();

    let offered = fixture.sink.poll().expect("the frame is re-offered");
    let offered = offered.downcast::<StepFrame<TestStepper>>().ok().unwrap();
    assert_eq!(offered.stepper.token, TOKEN);
    assert_eq!(offered.header().routing_hash(), 0xABCD);
    assert_eq!(events(&fixture.log), ["execute", "next"]);
    assert!(!fixture.pooled());
    assert_eq!(fixture.manager.lock().unwrap().total_recycled(), 0);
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
        ["next", "reset", "observer_after_recycle", "completion"]
    );
}

/// Notes which end of the handle contract the frame used.
struct Recorder(Log);

impl Terminate<&'static str> for Recorder {
    fn finish(self: Arc<Self>, terminal: &'static str) {
        assert_eq!(terminal, "finished");
        note(&self.0, "told_finish");
    }

    fn abandon(self: Arc<Self>) {
        note(&self.0, "told_abandon");
    }
}

#[test]
fn a_handle_is_told_once_of_a_finish_and_never_of_an_abandon() {
    let fixture = Fixture::new(false);
    let mut frame = fixture.frame(Plan::Finish, None);
    frame.observe_with(Arc::new(Recorder(Arc::clone(&fixture.log))));
    frame.do_finally();

    assert_eq!(events(&fixture.log), ["next", "reset", "told_finish"]);
}

#[test]
fn a_handle_is_told_once_that_a_frame_dropped_untold_abandoned_it() {
    let fixture = Fixture::new(false);
    let mut frame = fixture.frame(Plan::Finish, None);
    frame.observe_with(Arc::new(Recorder(Arc::clone(&fixture.log))));
    drop(frame);

    assert_eq!(events(&fixture.log), ["told_abandon"]);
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

    assert_eq!(*terminals.lock().unwrap(), ["dead"]);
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

    assert_eq!(events(&fixture.log), ["reset"]);
    assert_eq!(*terminals.lock().unwrap(), ["dead"]);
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
