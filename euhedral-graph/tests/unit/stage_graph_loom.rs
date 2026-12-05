
use super::*;
use crate::QueueId;
use loom::sync::Arc;
use loom::thread;

#[test]
fn loom_the_first_cause_stands_whoever_races() {
    loom::model(|| {
        let cause = Arc::new(FirstCause::<u32>::new());
        let other = {
            let cause = cause.clone();
            thread::spawn(move || cause.claim(1))
        };
        let mine = cause.claim(2);
        let theirs = other.join().unwrap();
        assert_ne!(mine, theirs, "exactly one claim wins");
        // SAFETY: both claimants joined.
        let taken = unsafe { cause.take() };
        assert_eq!(taken, Some(if mine { 2 } else { 1 }));
    });
}

// A stage held at its gate: the gating thread writes what the stage will read and takes the gate (the gate state); a
// releaser that spends the gate (however the gate reached it) sees the write, and a second party racing for the same
// gate (a fail against a release) loses. The stage is published at most once, and exactly once when the gate was
// taken before both looked.
#[test]
fn loom_a_held_stage_is_published_once_and_the_releaser_sees_what_the_gating_thread_wrote() {
    loom::model(|| {
        let stage = Arc::new(StageRun::new());
        let data = Arc::new(Owned::new(0u32));
        let published = Arc::new(crate::sync::AtomicUsize::new(0));
        let spend = |stage: Arc<StageRun>,
                     data: Arc<Owned<u32>>,
                     published: Arc<crate::sync::AtomicUsize>| {
            move || {
                if stage.spend_gate(GATE_RELEASED) == Spend::Now {
                    // SAFETY: the swap made this the only party past the gate, after the write.
                    assert_eq!(unsafe { data.read(|d| *d) }, 7);
                    published.fetch_add(1, Ordering::AcqRel);
                }
            }
        };
        let release = thread::spawn(spend(stage.clone(), data.clone(), published.clone()));
        let fail = thread::spawn(spend(stage.clone(), data.clone(), published.clone()));
        // SAFETY: no one reads the cell before the flag is set.
        unsafe { data.write(|d| *d = 7) };
        stage.gate.store(GATE_HELD, Ordering::Release);
        release.join().unwrap();
        fail.join().unwrap();
        assert!(
            published.load(Ordering::Acquire) <= 1,
            "published at most once"
        );
    });
}

// A gate taken in `run`: the end of the run and the spender of the gate each arrive once, in either order, and the
// second to arrive publishes the stage (or drops its count), seeing what the first wrote before it. Exactly one of
// them acts, so the stage is published exactly once, never beside its running `run`.
#[test]
fn loom_the_second_of_a_runs_end_and_its_gates_release_publishes_the_stage_and_sees_both_writes() {
    loom::model(|| {
        let stage = Arc::new(StageRun::new());
        let by_run = Arc::new(Owned::new(0u32));
        let by_releaser = Arc::new(Owned::new(0u32));
        stage.gate.store(GATE_RUNNING, Ordering::Relaxed);
        let releaser = {
            let (stage, by_run, by_releaser) = (stage.clone(), by_run.clone(), by_releaser.clone());
            thread::spawn(move || {
                // SAFETY: only this thread writes the cell, and the other reads it after the exchange orders it.
                unsafe { by_releaser.write(|d| *d = 8) };
                match stage.spend_gate(GATE_RELEASED) {
                    Spend::Now => {
                        // SAFETY: the exchange that found the stage parked follows the run's writes.
                        assert_eq!(unsafe { by_run.read(|d| *d) }, 7);
                        true
                    }
                    Spend::AtRunEnd => false,
                    Spend::Nothing => panic!("the gate was out"),
                }
            })
        };
        // SAFETY: only this thread writes the cell, and the other reads it after the exchange orders it.
        unsafe { by_run.write(|d| *d = 7) };
        let ended = match stage.run_ended_with_gate() {
            RunEnd::Released => {
                // SAFETY: the exchange that found the gate released follows the releaser's write.
                assert_eq!(unsafe { by_releaser.read(|d| *d) }, 8);
                true
            }
            RunEnd::Parked => false,
            other => panic!("a release left {other:?}"),
        };
        let released = releaser.join().unwrap();
        assert_ne!(ended, released, "exactly one of them publishes");
        assert_eq!(stage.gate.load(Ordering::Acquire), GATE_IDLE);
    });
}

// The same for a gate that fails, through the code `fail_gate` runs (`fail_gate_of`): the failer notes the cause
// before it spends the gate, and the party that acts drops the stage's count, once. The end of the run that finds the
// gate failed sees the cause claimed, whenever it sees `GATE_FAILED`.
#[test]
fn loom_the_second_of_a_runs_end_and_its_gates_failure_drops_the_count_once_and_sees_the_cause() {
    loom::model(|| {
        let stage = Arc::new(StageRun::new());
        let cause = Arc::new(FirstCause::<QuantumOutcome>::new());
        let stopped = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let drops = Arc::new(crate::sync::AtomicUsize::new(0));
        stage.gate.store(GATE_RUNNING, Ordering::Relaxed);
        let failer = {
            let (stage, cause, stopped, drops) =
                (stage.clone(), cause.clone(), stopped.clone(), drops.clone());
            thread::spawn(move || {
                let error = StageError::Corrupt("the artifact would not read".into());
                if fail_gate_of(&cause, &stopped, &stage, StageId(0), error, false) == Spend::Now {
                    drops.fetch_add(1, Ordering::AcqRel);
                }
            })
        };
        if stage.run_ended_with_gate() == RunEnd::Failed {
            assert!(cause.is_claimed(), "the run's end sees the cause");
            assert!(
                stopped.load(std::sync::atomic::Ordering::Acquire),
                "and that the quantum stopped"
            );
            drops.fetch_add(1, Ordering::AcqRel);
        }
        failer.join().unwrap();
        assert_eq!(
            drops.load(Ordering::Acquire),
            1,
            "the count is dropped once"
        );
    });
}

// The in-run gate is stored with Relaxed, and the gate then reaches the spender by a hand-over of the stage's own
// (here a flag stored with Release and loaded with Acquire, as a lock or a channel would): the spender sees the gate
// out, so exactly one of the run's end and the spender acts.
#[test]
fn loom_a_gate_stored_in_run_and_handed_to_another_thread_is_spent_by_exactly_one_party() {
    loom::model(|| {
        let stage = Arc::new(StageRun::new());
        let handed = Arc::new(crate::sync::AtomicBool::new(false));
        let spender = {
            let (stage, handed) = (stage.clone(), handed.clone());
            thread::spawn(move || {
                while !handed.load(Ordering::Acquire) {
                    thread::yield_now();
                }
                stage.spend_gate(GATE_RELEASED)
            })
        };
        // What `hold_gate_in_run` stores, then the hand-over.
        stage.gate.store(GATE_RUNNING, Ordering::Relaxed);
        handed.store(true, Ordering::Release);
        let ended = stage.run_ended_with_gate();
        let spent = spender.join().unwrap();
        match (ended, spent) {
            (RunEnd::Parked, Spend::Now) | (RunEnd::Released, Spend::AtRunEnd) => {}
            other => panic!("a gate out in run was spent twice or not at all: {other:?}"),
        }
    });
}

// A gate that is spent twice (a release and a fail both reach the stage) acts once, whichever of the run's end and
// the two spenders comes first.
#[test]
fn loom_a_gate_spent_twice_while_its_run_ends_acts_once() {
    loom::model(|| {
        let stage = Arc::new(StageRun::new());
        let acts = Arc::new(crate::sync::AtomicUsize::new(0));
        stage.gate.store(GATE_RUNNING, Ordering::Relaxed);
        let spenders: Vec<_> = [GATE_RELEASED, GATE_FAILED]
            .into_iter()
            .map(|to| {
                let (stage, acts) = (stage.clone(), acts.clone());
                thread::spawn(move || {
                    if stage.spend_gate(to) == Spend::Now {
                        acts.fetch_add(1, Ordering::AcqRel);
                    }
                })
            })
            .collect();
        if matches!(
            stage.run_ended_with_gate(),
            RunEnd::Released | RunEnd::Failed
        ) {
            acts.fetch_add(1, Ordering::AcqRel);
        }
        for spender in spenders {
            spender.join().unwrap();
        }
        assert_eq!(acts.load(Ordering::Acquire), 1, "a gate acts once");
    });
}

// A join with two predecessors: each writes its output, then arrives. The arrival that finds it was the last
// reads both outputs, whichever thread it is on.
#[test]
fn loom_the_last_arrival_sees_every_predecessors_markers() {
    loom::model(|| {
        let stages: Arc<[StageRun; 3]> =
            Arc::new([StageRun::new(), StageRun::new(), StageRun::new()]);
        stages[2].pending.store(2, Ordering::Relaxed);
        let queue = QueueId::next();
        let arrive = move |stages: &[StageRun; 3], which: usize| -> bool {
            // SAFETY: this thread owns predecessor `which`'s output until it arrives.
            unsafe {
                stages[which]
                    .out
                    .write(|out| out.push(Marker::new(queue, LaneId(which as u16), 1)))
            };
            if !stages[2].arrive() {
                return false;
            }
            for predecessor in &stages[..2] {
                // SAFETY: the last arrival follows both predecessors' writes.
                let seen = unsafe { predecessor.out.read(Vec::len) };
                assert_eq!(seen, 1, "the last arrival sees every output");
            }
            true
        };
        let other = {
            let stages = stages.clone();
            thread::spawn(move || arrive(&stages, 1))
        };
        let mine = arrive(&stages, 0);
        let theirs = other.join().unwrap();
        assert_ne!(mine, theirs, "exactly one arrival is the last");
    });
}

// A reader that sees a lane in the table sees at least the value recorded before the bit; the latest of two
// recorders stands.
#[test]
fn loom_a_reader_that_sees_a_lane_sees_its_value() {
    loom::model(|| {
        let table = Arc::new(LaneTable::new(2));
        let recorders: Vec<_> = [5u64, 7]
            .into_iter()
            .map(|value| {
                let table = table.clone();
                thread::spawn(move || table.record(1, value))
            })
            .collect();
        let used = table.used();
        if used & 0b10 != 0 {
            assert!(table.value(1) >= 5, "a lane in the table has its value");
        }
        for recorder in recorders {
            recorder.join().unwrap();
        }
        assert_eq!(table.used(), 0b10);
        assert_eq!(table.value(1), 7);
        table.clear();
        assert_eq!((table.used(), table.value(1)), (0, 0));
    });
}
