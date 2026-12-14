//! Delivers published values to listeners on a dedicated thread (upstream `LatestValueDispatcher`).
//!
//! At most one value is pending: a newer offer replaces an undelivered one, so a slow listener sees
//! the latest value rather than a backlog. One value is delivered to every listener before the next
//! is taken.
//!
//! The offer path takes no lock and waits for nothing. A pointer cell holds the pending value: the
//! offerer swaps its box in and drops what it swapped out; the dispatch thread swaps the cell empty
//! and owns what it took, so every box has one owner at a time. The listener list is the dispatch
//! thread's own: registration edits a master list under a lifecycle lock (cold) and hands the new
//! list over through a second pointer cell, which the dispatch thread takes before each delivery.
//! An idle dispatch thread parks; an offer or a close unparks it, and the park token is sticky, so
//! a wake-up that comes before the park is not lost.

use euhedral_data_structures::sync::{LifecycleMutex, Mailbox};
use std::io;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{self, Thread, ThreadId};

/// Identifies a registered listener, for
/// [`ResourceMonitor::remove_listener`](super::ResourceMonitor::remove_listener).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ListenerId(u64);

type Listener<T> = Arc<dyn Fn(&T) + Send + Sync>;
type Listeners<T> = Arc<[(ListenerId, Listener<T>)]>;
/// Callback invoked once on the dispatch thread after shutdown completes.
pub type CloseHook = Box<dyn FnOnce() + Send>;

/// The cold state: the master listener list and the close hook.
struct Registry<T> {
    listeners: Listeners<T>,
    next_id: u64,
    close_hook: Option<CloseHook>,
}

struct Shared<T> {
    /// The pending value; latest offer replaces any undelivered one.
    mailbox: Mailbox<T>,
    /// The latest listener list the dispatch thread has not taken yet.
    next_listeners: Mailbox<Listeners<T>>,
    closing: AtomicBool,
    closed: AtomicBool,
    registry: LifecycleMutex<Registry<T>>,
}

/// Delivers the latest offered value to registered listeners on a dedicated thread.
///
/// Thread safe. [`offer`](Self::offer) and [`close_detached`](Self::close_detached) take no lock;
/// listener registration and hooked close take a cold lifecycle lock.
pub struct LatestValueDispatcher<T> {
    shared: Arc<Shared<T>>,
    thread: Thread,
}

impl<T: Send + 'static> LatestValueDispatcher<T> {
    /// Starts the dispatch thread.
    ///
    /// Returns [`io::ErrorKind::InvalidInput`] if `name` contains a NUL byte, or any spawn error.
    pub fn new(name: &str) -> io::Result<Self> {
        if name.contains('\0') {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "dispatcher thread name may not contain NUL bytes",
            ));
        }
        let shared = Arc::new(Shared {
            mailbox: Mailbox::new(),
            next_listeners: Mailbox::new(),
            closing: AtomicBool::new(false),
            closed: AtomicBool::new(false),
            registry: LifecycleMutex::new(Registry {
                listeners: Arc::from([]),
                next_id: 0,
                close_hook: None,
            }),
        });
        let worker = Arc::clone(&shared);
        let handle = thread::Builder::new()
            .name(name.to_owned())
            .spawn(move || dispatch_loop(&worker))?;
        Ok(Self {
            shared,
            thread: handle.thread().clone(),
        })
    }

    /// Registers a listener; ignored (but still given an id) once closing has begun.
    pub fn add_listener(&self, listener: impl Fn(&T) + Send + Sync + 'static) -> ListenerId {
        let mut registry = self.shared.registry.lock();
        let id = ListenerId(registry.next_id);
        registry.next_id += 1;
        if !self.shared.closing.load(Ordering::SeqCst) {
            let mut listeners = registry.listeners.to_vec();
            listeners.push((id, Arc::new(listener)));
            registry.listeners = listeners.into();
            self.shared
                .next_listeners
                .replace(Arc::clone(&registry.listeners));
            self.thread.unpark();
        }
        id
    }

    /// Unregisters a listener. A delivery already in progress may still reach it once.
    pub fn remove_listener(&self, id: ListenerId) -> bool {
        let mut registry = self.shared.registry.lock();
        let before = registry.listeners.len();
        let listeners: Vec<_> = registry
            .listeners
            .iter()
            .filter(|(existing, _)| *existing != id)
            .cloned()
            .collect();
        registry.listeners = listeners.into();
        let removed = registry.listeners.len() != before;
        if removed {
            self.shared
                .next_listeners
                .replace(Arc::clone(&registry.listeners));
            // An idle dispatch thread takes the list now, so a removed listener is freed here and
            // not at the next value.
            self.thread.unpark();
        }
        removed
    }

    /// Replaces the pending value; dropped once closing has begun.
    pub fn offer(&self, value: T) {
        if self.shared.closing.load(Ordering::SeqCst) {
            return;
        }
        self.shared.mailbox.replace(value);
        self.thread.unpark();
    }

    /// Starts shutdown. The first call's hook runs on the dispatch thread after the last delivery,
    /// once [`is_closed`](Self::is_closed) reports true.
    pub fn begin_close(&self, hook: Option<CloseHook>) {
        self.close(hook);
    }

    /// Whether the dispatch thread has finished.
    pub fn is_closed(&self) -> bool {
        self.shared.closed.load(Ordering::SeqCst)
    }

    /// Whether the caller is the dispatch thread, that is, inside a listener.
    pub fn is_dispatch_thread(&self) -> bool {
        thread::current().id() == self.thread_id()
    }

    fn thread_id(&self) -> ThreadId {
        self.thread.id()
    }
}

impl<T> LatestValueDispatcher<T> {
    /// Starts shutdown with no hook, taking no lock. Only for a caller that is the sole user of
    /// the dispatcher, so no hooked close can race it.
    pub fn close_detached(&self) {
        if !self.shared.closing.swap(true, Ordering::SeqCst) {
            self.thread.unpark();
        }
    }

    fn close(&self, hook: Option<CloseHook>) {
        {
            // The hook is stored before `closing` is set, so the dispatch thread finds it.
            let mut registry = self.shared.registry.lock();
            if self.shared.closing.load(Ordering::SeqCst) {
                return;
            }
            registry.close_hook = hook;
            self.shared.closing.store(true, Ordering::SeqCst);
        }
        self.thread.unpark();
    }
}

impl<T> Drop for LatestValueDispatcher<T> {
    fn drop(&mut self) {
        self.close_detached();
    }
}

fn dispatch_loop<T>(shared: &Shared<T>) {
    let mut listeners: Listeners<T> = Arc::from([]);
    loop {
        if shared.closing.load(Ordering::SeqCst) {
            break;
        }
        // The order is load-bearing: the value first, then the list, so a listener added before an
        // offer (on the offering thread) sees that offer.
        if let Some(value) = shared.mailbox.take() {
            if let Some(next) = shared.next_listeners.take() {
                listeners = next;
            }
            for (_, listener) in listeners.iter() {
                // One listener's panic must not stop delivery to the others or kill the thread.
                if catch_unwind(AssertUnwindSafe(|| listener(&value))).is_err() {
                    log::warn!("a resource monitor listener panicked");
                }
            }
        } else {
            // Take a handed-over list before parking, so a removed listener is dropped now. An
            // offer, a close or a registration change unparks this thread, and the token is
            // sticky, so a wake-up between the takes above and this park is not lost. A spurious
            // return loops.
            //
            // Dropping the replaced list runs listener destructors, which may block on this
            // thread's park token; the state is looked at again before parking.
            if let Some(next) = shared.next_listeners.take() {
                listeners = next;
                continue;
            }
            #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
            thread::park();
        }
    }
    drop(shared.mailbox.take());
    drop(listeners);
    // Every publisher holds the registry lock, so emptying the cell inside it leaves nothing
    // behind that a racing `remove_listener` published after this point.
    let (hook, registered, handed_over) = {
        let mut registry = shared.registry.lock();
        (
            registry.close_hook.take(),
            std::mem::replace(&mut registry.listeners, Arc::from([])),
            shared.next_listeners.take(),
        )
    };
    drop(registered);
    drop(handed_over);
    shared.closed.store(true, Ordering::SeqCst);
    if let Some(hook) = hook
        && catch_unwind(AssertUnwindSafe(hook)).is_err()
    {
        log::warn!("a resource monitor close hook panicked");
    }
}

#[cfg(test)]
#[path = "../../tests/unit/monitor/dispatcher.rs"]
mod tests;
