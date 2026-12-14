//! An executor that runs each command on a fresh thread pinned to one logical CPU (upstream
//! `PinnedThreadExecutor`).
//!
//! Executors live in a registry with at most one live executor per CPU. Every handle is one *use* of
//! the executor: cloning a handle adds a use, and releasing or dropping a handle ends its own. The
//! executor closes when its last use ends, as upstream's `Cleaner` did when an executor became
//! unreachable, so a user that is done with a CPU's executor releases it without disturbing the
//! others that share it. [`close`](PinnedThreadExecutor::close) is different: it closes the executor
//! for every user.
//!
//! Divergences from upstream:
//! - No thread priority or daemon flag: std threads have neither, and a Rust process exits when
//!   `main` returns regardless of other threads.
//! - No JVM shutdown hook closing every executor at exit; process exit ends every thread.
//! - Interruption is cooperative: [`shutdown_now`](PinnedThreadExecutor::shutdown_now) and closing
//!   set a flag the task reads with [`is_interrupted`] and unpark the task's thread.
//! - A CPU that is a hole in a sparse topology is rejected up front.

use euhedral_data_structures::sync::LifecycleMutex;
use std::any::Any;
use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt;
use std::io;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
#[allow(clippy::disallowed_types, reason = "LIFECYCLE(H8)")]
use std::sync::{Arc, Condvar, MutexGuard, OnceLock, PoisonError, Weak};
use std::thread::{self, JoinHandle, Thread};
use std::time::{Duration, Instant};

thread_local! {
    static INTERRUPTED: RefCell<Option<Arc<AtomicBool>>> = const { RefCell::new(None) };
}

/// Whether the calling pinned task has been asked to stop, by
/// [`shutdown_now`](PinnedThreadExecutor::shutdown_now) or by closing its executor. Always `false`
/// outside a pinned task.
pub fn is_interrupted() -> bool {
    INTERRUPTED.with(|flag| {
        flag.borrow()
            .as_ref()
            .is_some_and(|flag| flag.load(Ordering::Acquire))
    })
}

/// Why a registry call failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecutorError {
    /// The CPU is not an active logical CPU.
    InvalidCpu(usize),
    /// The thread name contains a NUL byte.
    InvalidName,
    /// A closed executor for this CPU still has running tasks, so it cannot be replaced yet.
    ClosedWithActiveTasks(usize),
    /// The executor is closed and cannot restart.
    Closed,
}

impl fmt::Display for ExecutorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExecutorError::InvalidCpu(cpu) => write!(f, "cpu {cpu} is not an active logical CPU"),
            ExecutorError::InvalidName => f.write_str("thread names may not contain NUL bytes"),
            ExecutorError::ClosedWithActiveTasks(cpu) => {
                write!(f, "a closed executor still owns active tasks for CPU {cpu}")
            }
            ExecutorError::Closed => f.write_str("a closed executor cannot restart"),
        }
    }
}

impl std::error::Error for ExecutorError {}

/// Why a command was not accepted.
#[derive(Debug)]
pub enum Rejected {
    /// The executor is shut down or closed.
    NotRunning,
    /// The task thread could not be spawned.
    Spawn(io::Error),
}

impl fmt::Display for Rejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Rejected::NotRunning => f.write_str("the executor is not running"),
            Rejected::Spawn(error) => write!(f, "failed to spawn a pinned thread: {error}"),
        }
    }
}

impl std::error::Error for Rejected {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Rejected::Spawn(error) => Some(error),
            Rejected::NotRunning => None,
        }
    }
}

/// The affinity steps around each task, injectable for custom registries and tests.
pub trait TaskBinding: Send + Sync {
    /// Opens the managed-CPU scope on the task thread; the guard ends it.
    fn bind(&self, cpu: usize) -> Option<Box<dyn Any>>;
    fn set_affinity(&self, cpu: usize) -> bool;
    fn release_affinity(&self);
}

struct ControllerBinding;

impl TaskBinding for ControllerBinding {
    fn bind(&self, cpu: usize) -> Option<Box<dyn Any>> {
        super::controller()
            .bind_managed_cpu(cpu)
            .map(|binding| Box::new(binding) as Box<dyn Any>)
    }

    fn set_affinity(&self, cpu: usize) -> bool {
        super::controller().set_affinity(cpu)
    }

    fn release_affinity(&self) {
        super::controller().release_affinity();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Running,
    Shutdown,
    Closed,
}

/// Interrupts one task of an executor and no other: the flag [`is_interrupted`] reads on that
/// task's thread. Cheap to clone; valid after the task ends, when interrupting is a no-op.
#[derive(Clone, Debug)]
pub struct TaskInterrupt {
    flag: Arc<AtomicBool>,
    finished: Arc<AtomicBool>,
    thread: Thread,
}

impl TaskInterrupt {
    /// Asks the task to stop and wakes its thread if it is parked.
    pub fn interrupt(&self) {
        self.flag.store(true, Ordering::Release);
        self.thread.unpark();
    }

    /// Whether the task has ended and left its executor.
    pub fn is_finished(&self) -> bool {
        self.finished.load(Ordering::Acquire)
    }
}

struct ControlState {
    state: State,
    name: String,
    /// The live handles: the uses of this executor.
    users: usize,
    tasks: HashMap<u64, TaskInterrupt>,
    next_task: u64,
}

/// One executor's lifecycle and its running tasks (upstream `LifecycleControl`).
struct Control {
    state: LifecycleMutex<ControlState>,
    #[allow(clippy::disallowed_types, reason = "LIFECYCLE(H8)")]
    changed: Condvar,
}

impl Control {
    fn lock(&self) -> MutexGuard<'_, ControlState> {
        self.state.lock()
    }

    fn state(&self) -> State {
        self.lock().state
    }

    fn is_empty(&self) -> bool {
        self.lock().tasks.is_empty()
    }

    /// Waits until no task is left, or `deadline` (if any); returns whether none is left.
    fn wait_empty(&self, deadline: Option<Instant>) -> bool {
        let mut control = self.lock();
        while !control.tasks.is_empty() {
            match deadline {
                Some(deadline) => {
                    let remaining = deadline.saturating_duration_since(Instant::now());
                    if remaining.is_zero() {
                        return false;
                    }
                    control = self
                        .changed
                        .wait_timeout(control, remaining)
                        .unwrap_or_else(PoisonError::into_inner)
                        .0;
                }
                None => {
                    control = self
                        .changed
                        .wait(control)
                        .unwrap_or_else(PoisonError::into_inner);
                }
            }
        }
        true
    }

    /// Adds a use if the executor can still be had, restarting a shut-down one under `restart` when
    /// that is given. `false` for a closed executor, and for a shut-down one when not restarting.
    /// The check and the new use are one step, so a use never joins an executor that has just closed.
    fn join(&self, restart: Option<&str>) -> bool {
        let mut control = self.lock();
        match (control.state, restart) {
            (State::Running, _) => {}
            (State::Shutdown, Some(name)) => {
                control.state = State::Running;
                control.name = name.to_owned();
                self.changed.notify_all();
            }
            _ => return false,
        }
        control.users += 1;
        true
    }

    /// Ends one use; the last one closes the executor. Returns whether the executor is now closed
    /// with no task running.
    fn leave(&self) -> bool {
        let mut control = self.lock();
        debug_assert!(control.users > 0, "a use ended twice");
        control.users = control.users.saturating_sub(1);
        if control.users > 0 {
            return false;
        }
        Self::close_locked(&self.changed, &mut control)
    }

    /// Closes permanently and interrupts every task; returns whether no task is running.
    fn close(&self) -> bool {
        Self::close_locked(&self.changed, &mut self.lock())
    }

    #[allow(clippy::disallowed_types, reason = "LIFECYCLE(H8)")]
    fn close_locked(changed: &Condvar, control: &mut ControlState) -> bool {
        control.state = State::Closed;
        control.tasks.values().for_each(TaskInterrupt::interrupt);
        changed.notify_all();
        control.tasks.is_empty()
    }

    /// Removes a finished task; returns whether the executor is closed with no task left.
    fn remove_task(&self, id: u64) -> bool {
        let mut control = self.lock();
        control.tasks.remove(&id);
        self.changed.notify_all();
        control.state == State::Closed && control.tasks.is_empty()
    }
}

struct Entry {
    id: u64,
    executor: Weak<Inner>,
    control: Arc<Control>,
}

struct RegistryShared {
    entries: LifecycleMutex<HashMap<usize, Entry>>,
    binding: Arc<dyn TaskBinding>,
    validator: Box<dyn Fn(usize) -> bool + Send + Sync>,
}

impl RegistryShared {
    /// Removes the entry for `cpu` if it is still entry `id` and has no running task.
    fn remove_exact(&self, cpu: usize, id: u64) {
        let mut entries = self.entries.lock();
        if entries
            .get(&cpu)
            .is_some_and(|entry| entry.id == id && entry.control.is_empty())
        {
            entries.remove(&cpu);
        }
    }
}

/// A set of executors, at most one live per CPU (upstream `Registry`).
///
/// Thread safe. The process-wide registry backs [`PinnedThreadExecutor::get_or_create`]; callers
/// may build isolated registries with custom bindings and CPU validators.
pub struct Registry {
    shared: Arc<RegistryShared>,
}

static NEXT_ENTRY: AtomicU64 = AtomicU64::new(0);

impl Registry {
    /// Creates an isolated executor registry using `binding` for thread pinning and `validator` to
    /// decide which logical CPU ids are accepted.
    pub fn new(
        binding: Arc<dyn TaskBinding>,
        validator: impl Fn(usize) -> bool + Send + Sync + 'static,
    ) -> Self {
        Self {
            shared: Arc::new(RegistryShared {
                entries: LifecycleMutex::new(HashMap::new()),
                binding,
                validator: Box::new(validator),
            }),
        }
    }

    fn global() -> &'static Registry {
        static GLOBAL: OnceLock<Registry> = OnceLock::new();
        GLOBAL.get_or_init(|| {
            Registry::new(Arc::new(ControllerBinding), |cpu| {
                crate::topology::Topology::system().is_active_cpu(cpu)
            })
        })
    }

    fn validate(&self, cpu: usize) -> Result<(), ExecutorError> {
        if (self.shared.validator)(cpu) {
            Ok(())
        } else {
            Err(ExecutorError::InvalidCpu(cpu))
        }
    }

    /// A new use of the live executor for `cpu`: a running one as is, a shut-down one restarted under
    /// `name`, or a new one.
    pub fn acquire(&self, cpu: usize, name: &str) -> Result<PinnedThreadExecutor, ExecutorError> {
        self.validate(cpu)?;
        check_name(name)?;
        // An upgraded executor may be the last reference; drop it only after releasing the registry
        // lock.
        let mut stale = None;
        let result = {
            let mut entries = self.shared.entries.lock();
            let reuse = match entries.get(&cpu) {
                Some(entry) => match entry.executor.upgrade() {
                    Some(inner) if inner.control.join(Some(name)) => {
                        Some(Ok(PinnedThreadExecutor::of(inner)))
                    }
                    live => {
                        stale = live;
                        if entry.control.is_empty() {
                            entries.remove(&cpu);
                            None
                        } else {
                            Some(Err(ExecutorError::ClosedWithActiveTasks(cpu)))
                        }
                    }
                },
                None => None,
            };
            reuse.unwrap_or_else(|| {
                let id = NEXT_ENTRY.fetch_add(1, Ordering::Relaxed);
                #[allow(clippy::disallowed_types, reason = "LIFECYCLE(H8)")]
                let control = Arc::new(Control {
                    state: LifecycleMutex::new(ControlState {
                        state: State::Running,
                        name: name.to_owned(),
                        users: 1,
                        tasks: HashMap::new(),
                        next_task: 0,
                    }),
                    changed: Condvar::new(),
                });
                let inner = Arc::new(Inner {
                    cpu,
                    entry: id,
                    control: Arc::clone(&control),
                    registry: Arc::downgrade(&self.shared),
                    binding: Arc::clone(&self.shared.binding),
                });
                entries.insert(
                    cpu,
                    Entry {
                        id,
                        executor: Arc::downgrade(&inner),
                        control,
                    },
                );
                Ok(PinnedThreadExecutor::of(inner))
            })
        };
        drop(stale);
        result
    }

    /// Like [`acquire`](Self::acquire), but a closed executor whose tasks are still winding down is waited for, up to
    /// `timeout`, instead of refused at once.
    pub fn acquire_within(
        &self,
        cpu: usize,
        name: &str,
        timeout: Duration,
    ) -> Result<PinnedThreadExecutor, ExecutorError> {
        let deadline = Instant::now().checked_add(timeout);
        loop {
            match self.acquire(cpu, name) {
                Err(ExecutorError::ClosedWithActiveTasks(busy)) => {
                    let control = self
                        .shared
                        .entries
                        .lock()
                        .get(&cpu)
                        .map(|entry| entry.control.clone());
                    match control {
                        // Wait only for the closed executor `acquire` refused. If another executor has replaced it
                        // since, or it ended, the next `acquire` decides; do not wait on a running one's tasks.
                        Some(control) if control.state() == State::Closed => {
                            if !control.wait_empty(deadline) {
                                return Err(ExecutorError::ClosedWithActiveTasks(busy));
                            }
                        }
                        _ if deadline.is_some_and(|d| Instant::now() >= d) => {
                            return Err(ExecutorError::ClosedWithActiveTasks(busy));
                        }
                        _ => {}
                    }
                }
                other => return other,
            }
        }
    }

    /// A new use of the running executor for `cpu`, if any; never restarts one.
    pub fn get(&self, cpu: usize) -> Result<Option<PinnedThreadExecutor>, ExecutorError> {
        self.validate(cpu)?;
        let live;
        let found = {
            let mut entries = self.shared.entries.lock();
            let Some(entry) = entries.get(&cpu) else {
                return Ok(None);
            };
            live = entry.executor.upgrade();
            match &live {
                Some(inner) if inner.control.join(None) => {
                    Some(PinnedThreadExecutor::of(Arc::clone(inner)))
                }
                _ => {
                    if (live.is_none() || entry.control.state() == State::Closed)
                        && entry.control.is_empty()
                    {
                        entries.remove(&cpu);
                    }
                    None
                }
            }
        };
        drop(live);
        Ok(found)
    }

    /// Closes every executor; later acquisitions create new ones.
    pub fn close_all(&self) {
        // An executor with running tasks keeps its entry until the last task exits.
        self.shared
            .entries
            .lock()
            .retain(|_, entry| !entry.control.close());
    }

    /// Number of CPU entries currently tracked in this registry.
    pub fn entry_count(&self) -> usize {
        self.shared.entries.lock().len()
    }
}

fn check_name(name: &str) -> Result<(), ExecutorError> {
    if name.contains('\0') {
        Err(ExecutorError::InvalidName)
    } else {
        Ok(())
    }
}

struct Inner {
    cpu: usize,
    entry: u64,
    control: Arc<Control>,
    registry: Weak<RegistryShared>,
    binding: Arc<dyn TaskBinding>,
}

impl Drop for Inner {
    fn drop(&mut self) {
        // The registry entry is removed by the last task or the next registry access: this may run
        // under the registry lock.
        self.control.close();
    }
}

/// Runs each command on a fresh thread pinned to one logical CPU.
///
/// A handle is one use of its CPU's executor, which is shared by everyone who asks for that CPU. The
/// executor closes when its last use ends: when the last handle is dropped or
/// [released](Self::release). A user that only wants to stop its own work releases its handle and
/// interrupts its own tasks ([`submit_interruptible`](Self::submit_interruptible)); it does not call
/// [`close`](Self::close), which closes the executor for everyone.
pub struct PinnedThreadExecutor {
    inner: Arc<Inner>,
    released: AtomicBool,
}

impl Clone for PinnedThreadExecutor {
    /// Another use of the same executor.
    fn clone(&self) -> Self {
        self.inner.control.lock().users += 1;
        Self::of(Arc::clone(&self.inner))
    }
}

impl Drop for PinnedThreadExecutor {
    fn drop(&mut self) {
        self.release();
    }
}

impl fmt::Debug for PinnedThreadExecutor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let control = self.inner.control.lock();
        f.debug_struct("PinnedThreadExecutor")
            .field("cpu", &self.inner.cpu)
            .field("state", &control.state)
            .field("name", &control.name)
            .field("active_tasks", &control.tasks.len())
            .finish()
    }
}

impl PinnedThreadExecutor {
    /// A handle for a use the caller has already counted.
    fn of(inner: Arc<Inner>) -> Self {
        Self {
            inner,
            released: AtomicBool::new(false),
        }
    }

    /// A new use of the one live executor for `cpu`, creating it, or restarting a shut-down one, with
    /// thread name `name` (upstream `getOrSetIfAbsent`).
    pub fn get_or_create(cpu: usize, name: &str) -> Result<Self, ExecutorError> {
        Registry::global().acquire(cpu, name)
    }

    /// Like [`get_or_create`](Self::get_or_create), but a closed executor whose tasks are still winding down is waited
    /// for, up to `timeout`, instead of refused at once: closing an executor returns before its tasks have ended, and
    /// a build on the same CPU right after would otherwise fail with
    /// [`ClosedWithActiveTasks`](ExecutorError::ClosedWithActiveTasks).
    pub fn get_or_create_within(
        cpu: usize,
        name: &str,
        timeout: Duration,
    ) -> Result<Self, ExecutorError> {
        Registry::global().acquire_within(cpu, name, timeout)
    }

    /// A new use of the running executor for `cpu`, if one exists.
    pub fn get(cpu: usize) -> Result<Option<Self>, ExecutorError> {
        Registry::global().get(cpu)
    }

    /// Permanently closes every executor in the process-wide registry.
    pub fn close_all() {
        Registry::global().close_all();
    }

    pub fn cpu(&self) -> usize {
        self.inner.cpu
    }

    /// Restarts a shut-down executor under a new thread name; a no-op while running.
    pub fn start(&self, name: &str) -> Result<(), ExecutorError> {
        check_name(name)?;
        let mut control = self.inner.control.lock();
        match control.state {
            State::Running => Ok(()),
            State::Closed => Err(ExecutorError::Closed),
            State::Shutdown => {
                control.state = State::Running;
                control.name = name.to_owned();
                self.inner.control.changed.notify_all();
                Ok(())
            }
        }
    }

    /// Runs `command` on a new pinned thread.
    pub fn execute(&self, command: impl FnOnce() + Send + 'static) -> Result<(), Rejected> {
        self.submit(command).map(drop)
    }

    /// Runs `task` on a new pinned thread and returns its handle.
    pub fn submit<T: Send + 'static>(
        &self,
        task: impl FnOnce() -> T + Send + 'static,
    ) -> Result<JoinHandle<T>, Rejected> {
        self.submit_interruptible(task).map(|(join, _)| join)
    }

    /// Like [`submit`](Self::submit), and also returns the means to interrupt this task alone. The
    /// executor's other tasks, and their users, are untouched.
    pub fn submit_interruptible<T: Send + 'static>(
        &self,
        task: impl FnOnce() -> T + Send + 'static,
    ) -> Result<(JoinHandle<T>, TaskInterrupt), Rejected> {
        let control = &self.inner.control;
        let mut state = control.lock();
        if state.state != State::Running {
            return Err(Rejected::NotRunning);
        }
        let id = state.next_task;
        state.next_task += 1;
        let interrupted = Arc::new(AtomicBool::new(false));
        let finished = Arc::new(AtomicBool::new(false));
        let finish = TaskFinish {
            finished: Arc::clone(&finished),
            id,
            cpu: self.inner.cpu,
            entry: self.inner.entry,
            control: Arc::clone(control),
            registry: Weak::clone(&self.inner.registry),
        };
        let binding = Arc::clone(&self.inner.binding);
        let (cpu, flag) = (self.inner.cpu, Arc::clone(&interrupted));
        // The task removes itself under this lock, so it cannot finish before it is registered.
        let spawned = thread::Builder::new()
            .name(state.name.clone())
            .spawn(move || {
                let _finish = finish;
                run_pinned(&*binding, cpu, Some(flag), task)
            })
            .map_err(Rejected::Spawn)?;
        let interrupt = TaskInterrupt {
            flag: interrupted,
            finished,
            thread: spawned.thread().clone(),
        };
        state.tasks.insert(id, interrupt.clone());
        Ok((spawned, interrupt))
    }

    /// Spawns a pinned thread outside the lifecycle: it is not counted, not interrupted, and allowed in
    /// any state (upstream's `pinnedFactory`).
    pub fn spawn_untracked<T: Send + 'static>(
        &self,
        task: impl FnOnce() -> T + Send + 'static,
    ) -> io::Result<JoinHandle<T>> {
        let binding = Arc::clone(&self.inner.binding);
        let cpu = self.inner.cpu;
        let name = self.inner.control.lock().name.clone();
        thread::Builder::new()
            .name(name)
            .spawn(move || run_pinned(&*binding, cpu, None, task))
    }

    /// Stops accepting commands; running tasks continue.
    pub fn shutdown(&self) {
        let mut control = self.inner.control.lock();
        if control.state == State::Running {
            control.state = State::Shutdown;
            self.inner.control.changed.notify_all();
        }
    }

    /// Stops accepting commands and interrupts every running task.
    pub fn shutdown_now(&self) {
        let mut control = self.inner.control.lock();
        if control.state == State::Running {
            control.state = State::Shutdown;
        }
        control.tasks.values().for_each(TaskInterrupt::interrupt);
        self.inner.control.changed.notify_all();
    }

    /// Closes permanently for every user and interrupts every running task, whoever submitted it.
    /// Other handles see it closed. A user that only wants to leave calls [`release`](Self::release).
    pub fn close(&self) {
        if self.inner.control.close() {
            self.unregister();
        }
    }

    /// Ends this handle's use of the executor. Other users keep it, running, with their tasks
    /// untouched; the last use to end closes it, as [`close`](Self::close) does. Idempotent, and done
    /// when the handle is dropped. The handle still answers queries afterwards, but no longer keeps
    /// the executor alive.
    pub fn release(&self) {
        if !self.released.swap(true, Ordering::AcqRel) && self.inner.control.leave() {
            self.unregister();
        }
    }

    /// Frees the CPU's registry slot once the executor is closed with no task left.
    fn unregister(&self) {
        if let Some(registry) = self.inner.registry.upgrade() {
            registry.remove_exact(self.inner.cpu, self.inner.entry);
        }
    }

    pub fn is_shutdown(&self) -> bool {
        self.inner.control.state() != State::Running
    }

    pub fn is_closed(&self) -> bool {
        self.inner.control.state() == State::Closed
    }

    /// Not running and no task left.
    pub fn is_terminated(&self) -> bool {
        let control = self.inner.control.lock();
        control.state != State::Running && control.tasks.is_empty()
    }

    /// Waits until terminated; `false` on timeout, or at once while running.
    pub fn await_termination(&self, timeout: Duration) -> bool {
        let deadline = Instant::now().checked_add(timeout);
        let mut control = self.inner.control.lock();
        loop {
            if control.state == State::Running {
                return false;
            }
            if control.tasks.is_empty() {
                return true;
            }
            let remaining = match deadline {
                Some(deadline) => deadline.saturating_duration_since(Instant::now()),
                None => Duration::MAX,
            };
            if remaining.is_zero() {
                return false;
            }
            control = self
                .inner
                .control
                .changed
                .wait_timeout(control, remaining)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
    }

    #[cfg(test)]
    fn active_tasks(&self) -> usize {
        self.inner.control.lock().tasks.len()
    }
}

/// Removes a task from its executor when the task thread ends, panicking or not.
struct TaskFinish {
    finished: Arc<AtomicBool>,
    id: u64,
    cpu: usize,
    entry: u64,
    control: Arc<Control>,
    registry: Weak<RegistryShared>,
}

impl Drop for TaskFinish {
    fn drop(&mut self) {
        let closed = self.control.remove_task(self.id);
        self.finished.store(true, Ordering::Release);
        if closed && let Some(registry) = self.registry.upgrade() {
            registry.remove_exact(self.cpu, self.entry);
        }
    }
}

/// Runs `task` inside the managed binding and affinity, undoing both even if it panics.
fn run_pinned<T>(
    binding: &dyn TaskBinding,
    cpu: usize,
    interrupted: Option<Arc<AtomicBool>>,
    task: impl FnOnce() -> T,
) -> T {
    struct Undo<'a> {
        binding: &'a dyn TaskBinding,
        managed: Option<Box<dyn Any>>,
    }
    impl Drop for Undo<'_> {
        fn drop(&mut self) {
            self.binding.release_affinity();
            drop(self.managed.take());
            INTERRUPTED.with(|flag| flag.borrow_mut().take());
        }
    }
    INTERRUPTED.with(|flag| *flag.borrow_mut() = interrupted);
    let managed = binding.bind(cpu);
    if managed.is_none() {
        log::debug!("no managed binding for logical CPU {cpu}");
    }
    let _undo = Undo { binding, managed };
    if !binding.set_affinity(cpu) {
        log::debug!("could not pin a task to logical CPU {cpu}");
    }
    task()
}

#[cfg(test)]
#[path = "../../tests/unit/affinity/executor.rs"]
mod tests;
