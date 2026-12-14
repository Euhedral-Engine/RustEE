use super::*;
use std::sync::{Mutex, mpsc};

impl PinnedThreadExecutor {
    fn active_tasks(&self) -> usize {
        self.inner.control.lock().tasks.len()
    }
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

#[derive(Default)]
struct Recording {
    events: Mutex<Vec<String>>,
}

impl TaskBinding for Recording {
    fn bind(&self, cpu: usize) -> Option<Box<dyn Any>> {
        lock(&self.events).push(format!("bind {cpu}"));
        Some(Box::new(()))
    }

    fn set_affinity(&self, cpu: usize) -> bool {
        lock(&self.events).push(format!("pin {cpu}"));
        true
    }

    fn release_affinity(&self) {
        lock(&self.events).push("release".into());
    }
}

fn registry() -> (Registry, Arc<Recording>) {
    let binding = Arc::new(Recording::default());
    // CPU 2 is a hole.
    (
        Registry::new(binding.clone(), |cpu| cpu < 4 && cpu != 2),
        binding,
    )
}

#[test]
fn runs_each_command_pinned_and_releases_after() {
    let (registry, binding) = registry();
    let executor = registry.acquire(1, "pinned-1").unwrap();
    let handle = executor
        .submit(|| thread::current().name().map(str::to_owned))
        .unwrap();
    assert_eq!(handle.join().unwrap().as_deref(), Some("pinned-1"));
    executor.shutdown();
    assert!(executor.await_termination(Duration::from_secs(5)));
    assert_eq!(*lock(&binding.events), ["bind 1", "pin 1", "release"]);
}

#[test]
fn holes_and_bad_names_are_rejected() {
    let (registry, _) = registry();
    assert_eq!(
        registry.acquire(2, "x").unwrap_err(),
        ExecutorError::InvalidCpu(2)
    );
    assert_eq!(
        registry.acquire(9, "x").unwrap_err(),
        ExecutorError::InvalidCpu(9)
    );
    assert_eq!(registry.get(2).unwrap_err(), ExecutorError::InvalidCpu(2));
    assert_eq!(
        registry.acquire(0, "a\0b").unwrap_err(),
        ExecutorError::InvalidName
    );
}

#[test]
fn one_live_executor_per_cpu() {
    let (registry, _) = registry();
    let first = registry.acquire(0, "a").unwrap();
    let second = registry.acquire(0, "b").unwrap();
    assert!(Arc::ptr_eq(&first.inner, &second.inner));
    assert!(registry.get(0).unwrap().is_some());
    assert!(registry.get(1).unwrap().is_none());
}

#[test]
fn a_shut_down_executor_restarts_on_acquire() {
    let (registry, _) = registry();
    let executor = registry.acquire(0, "before").unwrap();
    executor.shutdown();
    assert!(matches!(executor.execute(|| {}), Err(Rejected::NotRunning)));
    assert!(registry.get(0).unwrap().is_none(), "get never restarts");
    let restarted = registry.acquire(0, "after").unwrap();
    assert!(Arc::ptr_eq(&executor.inner, &restarted.inner));
    let name = restarted
        .submit(|| thread::current().name().map(str::to_owned))
        .unwrap();
    assert_eq!(name.join().unwrap().as_deref(), Some("after"));
}

#[test]
fn dropping_the_last_handle_closes_and_frees_the_slot() {
    let (registry, _) = registry();
    let executor = registry.acquire(0, "a").unwrap();
    let control = Arc::clone(&executor.inner.control);
    drop(executor);
    assert_eq!(control.state(), State::Closed);
    assert!(registry.get(0).unwrap().is_none());
    assert_eq!(registry.entry_count(), 0);
    let replacement = registry.acquire(0, "b").unwrap();
    assert!(!replacement.is_shutdown());
}

#[test]
fn executor_closes_after_last_user() {
    let (registry, _) = registry();
    let first = registry.acquire(0, "a").unwrap();
    let second = registry.acquire(0, "b").unwrap();
    let third = registry.get(0).unwrap().unwrap();
    let cloned = second.clone();
    let control = Arc::clone(&first.inner.control);
    assert!(Arc::ptr_eq(&first.inner, &third.inner));
    assert_eq!(control.lock().users, 4);

    first.release();
    // Releasing twice ends the use once.
    first.release();
    drop(second);
    third.release();
    assert_eq!(control.state(), State::Running, "a user is left");
    assert!(!cloned.is_shutdown());
    cloned.submit(|| {}).unwrap().join().unwrap();
    assert_eq!(registry.entry_count(), 1);

    drop(cloned);
    assert_eq!(control.state(), State::Closed);
    assert_eq!(registry.entry_count(), 0);
    assert!(registry.get(0).unwrap().is_none());
    // Dropping the released handles ends nothing a second time.
    drop(first);
    let replacement = registry.acquire(0, "c").unwrap();
    assert_eq!(replacement.inner.control.lock().users, 1);
    assert!(!replacement.is_shutdown());
}

#[test]
fn releasing_a_user_leaves_the_other_users_tasks_running() {
    let (registry, _) = registry();
    let leaving = registry.acquire(1, "a").unwrap();
    let staying = registry.acquire(1, "b").unwrap();
    let (started, started_rx) = mpsc::channel();
    let (stop, stop_rx) = mpsc::channel::<()>();
    let kept = staying
        .submit(move || {
            started.send(()).unwrap();
            stop_rx.recv().unwrap();
            is_interrupted()
        })
        .unwrap();
    started_rx.recv().unwrap();
    leaving.release();
    stop.send(()).unwrap();
    assert!(
        !kept.join().unwrap(),
        "the other user's task was not interrupted"
    );
    staying.submit(|| {}).unwrap().join().unwrap();
}

#[test]
fn a_task_interrupt_reaches_its_own_task_only() {
    let (registry, _) = registry();
    let executor = registry.acquire(1, "a").unwrap();
    let (started, started_rx) = mpsc::channel();
    let spin = |started: mpsc::Sender<()>| {
        move || {
            started.send(()).unwrap();
            while !is_interrupted() {
                thread::park_timeout(Duration::from_millis(10));
            }
        }
    };
    let (mine, mine_interrupt) = executor
        .submit_interruptible(spin(started.clone()))
        .unwrap();
    let (other, other_interrupt) = executor.submit_interruptible(spin(started)).unwrap();
    started_rx.recv().unwrap();
    started_rx.recv().unwrap();
    mine_interrupt.interrupt();
    mine.join().unwrap();
    assert!(mine_interrupt.is_finished());
    assert!(!other_interrupt.is_finished());
    assert!(!other.is_finished(), "the other task is still running");
    assert_eq!(executor.active_tasks(), 1);
    // Interrupting a finished task is harmless.
    mine_interrupt.interrupt();
    other_interrupt.interrupt();
    other.join().unwrap();
}

#[test]
fn a_closed_executor_with_running_tasks_blocks_replacement() {
    let (registry, _) = registry();
    let executor = registry.acquire(3, "a").unwrap();
    let (started, started_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel::<()>();
    let handle = executor
        .submit(move || {
            started.send(()).unwrap();
            release_rx.recv().unwrap();
            is_interrupted()
        })
        .unwrap();
    started_rx.recv().unwrap();
    executor.close();
    assert_eq!(
        registry.acquire(3, "b").unwrap_err(),
        ExecutorError::ClosedWithActiveTasks(3)
    );
    release.send(()).unwrap();
    assert!(handle.join().unwrap(), "closing interrupts running tasks");
    assert!(executor.await_termination(Duration::from_secs(5)));
    assert_eq!(registry.entry_count(), 0);
    assert!(registry.acquire(3, "b").is_ok());
}

#[test]
fn acquiring_within_a_timeout_waits_for_a_closed_executors_tasks_to_end() {
    let (registry, _) = registry();
    let executor = registry.acquire(3, "a").unwrap();
    let (started, started_rx) = mpsc::channel();
    let handle = executor
        .submit(move || {
            started.send(()).unwrap();
            while !is_interrupted() {
                thread::park_timeout(Duration::from_millis(5));
            }
            // Winding down takes a while after the interrupt.
            thread::sleep(Duration::from_millis(80));
        })
        .unwrap();
    started_rx.recv().unwrap();
    executor.close();
    assert_eq!(
        registry.acquire(3, "b").unwrap_err(),
        ExecutorError::ClosedWithActiveTasks(3),
        "the plain acquire refuses at once"
    );
    let started = Instant::now();
    let again = registry
        .acquire_within(3, "b", Duration::from_secs(10))
        .expect("the closed executor's task ended, so the CPU is free");
    assert!(started.elapsed() >= Duration::from_millis(50));
    handle.join().unwrap();
    drop(again);
    // A task that does not end within the timeout is still refused.
    let held = registry.acquire(1, "a").unwrap();
    let (running, running_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel::<()>();
    let blocked = held
        .submit(move || {
            running.send(()).unwrap();
            release_rx.recv().unwrap();
        })
        .unwrap();
    running_rx.recv().unwrap();
    held.close();
    assert_eq!(
        registry
            .acquire_within(1, "b", Duration::from_millis(30))
            .unwrap_err(),
        ExecutorError::ClosedWithActiveTasks(1)
    );
    release.send(()).unwrap();
    blocked.join().unwrap();
}

#[test]
fn acquiring_within_a_timeout_returns_as_soon_as_the_closed_executors_tasks_end() {
    let (registry, _) = registry();
    let executor = registry.acquire(1, "a").unwrap();
    let (started, started_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel::<()>();
    let old = executor
        .submit(move || {
            started.send(()).unwrap();
            release_rx.recv().unwrap();
        })
        .unwrap();
    started_rx.recv().unwrap();
    executor.close();
    // The closed executor winds down in a moment; a replacement is running by the time the waiter looks again.
    let waiter = {
        let registry = &registry;
        thread::scope(|scope| {
            let waiting = scope.spawn(|| {
                let started = Instant::now();
                let got = registry.acquire_within(1, "b", Duration::from_secs(10));
                (got.is_ok(), started.elapsed())
            });
            thread::sleep(Duration::from_millis(30));
            release.send(()).unwrap();
            old.join().unwrap();
            waiting.join().unwrap()
        })
    };
    assert!(waiter.0, "the CPU was free once the old tasks ended");
    assert!(waiter.1 < Duration::from_secs(5));
}

#[test]
fn shutdown_now_interrupts_but_keeps_the_executor_restartable() {
    let (registry, _) = registry();
    let executor = registry.acquire(1, "a").unwrap();
    let (started, started_rx) = mpsc::channel();
    let handle = executor
        .submit(move || {
            started.send(()).unwrap();
            while !is_interrupted() {
                thread::park_timeout(Duration::from_millis(10));
            }
        })
        .unwrap();
    started_rx.recv().unwrap();
    assert!(!executor.await_termination(Duration::ZERO));
    executor.shutdown_now();
    handle.join().unwrap();
    assert!(executor.await_termination(Duration::from_secs(5)));
    assert!(executor.is_terminated());
    executor.start("b").unwrap();
    assert!(!executor.is_shutdown());
    assert!(!is_interrupted());
}

#[test]
fn a_panicking_task_still_releases_and_unregisters() {
    let (registry, binding) = registry();
    let executor = registry.acquire(0, "a").unwrap();
    let handle = executor.submit(|| panic!("task failure")).unwrap();
    assert!(handle.join().is_err());
    assert_eq!(executor.active_tasks(), 0);
    assert_eq!(
        lock(&binding.events).last().map(String::as_str),
        Some("release")
    );
}

#[test]
fn close_all_closes_every_executor_and_restart_is_refused() {
    let (registry, _) = registry();
    let zero = registry.acquire(0, "a").unwrap();
    let one = registry.acquire(1, "b").unwrap();
    registry.close_all();
    assert!(zero.is_closed() && one.is_closed());
    assert_eq!(zero.start("c").unwrap_err(), ExecutorError::Closed);
    assert_eq!(registry.entry_count(), 0);
    let fresh = registry.acquire(0, "d").unwrap();
    assert!(!Arc::ptr_eq(&fresh.inner, &zero.inner));
}

#[test]
fn untracked_threads_are_pinned_but_not_counted() {
    let (registry, binding) = registry();
    let executor = registry.acquire(3, "a").unwrap();
    executor.shutdown();
    let handle = executor.spawn_untracked(|| 7).unwrap();
    assert_eq!(handle.join().unwrap(), 7);
    assert!(executor.is_terminated());
    assert_eq!(*lock(&binding.events), ["bind 3", "pin 3", "release"]);
}
