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

use euhedral_data_structures::sync::LifecycleMutex;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};
use std::thread::{self, Thread, ThreadId};

/// Identifies a registered listener, for
/// [`ResourceMonitor::remove_listener`](super::ResourceMonitor::remove_listener).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ListenerId(u64);

type Listener<T> = Arc<dyn Fn(&T) + Send + Sync>;
type Listeners<T> = Arc<[(ListenerId, Listener<T>)]>;
type CloseHook = Box<dyn FnOnce() + Send>;

/// The cold state: the master listener list and the close hook.
struct Registry<T> {
    listeners: Listeners<T>,
    next_id: u64,
    close_hook: Option<CloseHook>,
}

struct Shared<T> {
    /// The pending value; a null pointer when there is none. Whoever swaps a pointer out owns it.
    mailbox: AtomicPtr<T>,
    /// The latest listener list the dispatch thread has not taken yet, or null.
    next_listeners: AtomicPtr<Listeners<T>>,
    closing: AtomicBool,
    closed: AtomicBool,
    registry: LifecycleMutex<Registry<T>>,
}

impl<T> Shared<T> {
    /// Takes the pending value, if any.
    fn take_value(&self) -> Option<Box<T>> {
        let raw = self.mailbox.swap(ptr::null_mut(), Ordering::AcqRel);
        // SAFETY: a non-null pointer in the cell came from `Box::into_raw` in `offer`, and the swap
        // made this thread its only owner.
        (!raw.is_null()).then(|| unsafe { Box::from_raw(raw) })
    }

    /// Takes the handed-over listener list, if any.
    fn take_listeners(&self) -> Option<Listeners<T>> {
        let raw = self.next_listeners.swap(ptr::null_mut(), Ordering::AcqRel);
        // SAFETY: as for `take_value`, with the pointer made in `publish_listeners`.
        (!raw.is_null()).then(|| *unsafe { Box::from_raw(raw) })
    }

    /// Hands a new list over, dropping one the dispatch thread never took: the new list holds
    /// everything the old one did. Called with the registry held, so lists arrive in order.
    fn publish_listeners(&self, listeners: Listeners<T>) {
        let raw = Box::into_raw(Box::new(listeners));
        let old = self.next_listeners.swap(raw, Ordering::AcqRel);
        if !old.is_null() {
            // SAFETY: the swap made this thread the owner of the superseded box.
            drop(unsafe { Box::from_raw(old) });
        }
    }
}

impl<T> Drop for Shared<T> {
    fn drop(&mut self) {
        drop(self.take_value());
        drop(self.take_listeners());
    }
}

pub(crate) struct LatestValueDispatcher<T> {
    shared: Arc<Shared<T>>,
    thread: Thread,
}

impl<T: Send + 'static> LatestValueDispatcher<T> {
    /// Starts the dispatch thread.
    pub(crate) fn new(name: &str) -> std::io::Result<Self> {
        let shared = Arc::new(Shared {
            mailbox: AtomicPtr::new(ptr::null_mut()),
            next_listeners: AtomicPtr::new(ptr::null_mut()),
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
    pub(crate) fn add_listener(&self, listener: impl Fn(&T) + Send + Sync + 'static) -> ListenerId {
        let mut registry = self.shared.registry.lock();
        let id = ListenerId(registry.next_id);
        registry.next_id += 1;
        if !self.shared.closing.load(Ordering::SeqCst) {
            let mut listeners = registry.listeners.to_vec();
            listeners.push((id, Arc::new(listener)));
            registry.listeners = listeners.into();
            self.shared
                .publish_listeners(Arc::clone(&registry.listeners));
            self.thread.unpark();
        }
        id
    }

    /// Unregisters a listener. A delivery already in progress may still reach it once.
    pub(crate) fn remove_listener(&self, id: ListenerId) -> bool {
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
                .publish_listeners(Arc::clone(&registry.listeners));
            // An idle dispatch thread takes the list now, so a removed listener is freed here and
            // not at the next value.
            self.thread.unpark();
        }
        removed
    }

    /// Replaces the pending value; dropped once closing has begun.
    pub(crate) fn offer(&self, value: T) {
        if self.shared.closing.load(Ordering::SeqCst) {
            return;
        }
        let raw = Box::into_raw(Box::new(value));
        let old = self.shared.mailbox.swap(raw, Ordering::AcqRel);
        if !old.is_null() {
            // SAFETY: the swap made this thread the owner of the replaced value.
            drop(unsafe { Box::from_raw(old) });
        }
        self.thread.unpark();
    }

    /// Starts shutdown. The first call's hook runs on the dispatch thread after the last delivery,
    /// once [`is_closed`](Self::is_closed) reports true.
    pub(crate) fn begin_close(&self, hook: Option<CloseHook>) {
        self.close(hook);
    }

    /// Whether the dispatch thread has finished.
    pub(crate) fn is_closed(&self) -> bool {
        self.shared.closed.load(Ordering::SeqCst)
    }

    /// Whether the caller is the dispatch thread, that is, inside a listener.
    pub(crate) fn is_dispatch_thread(&self) -> bool {
        thread::current().id() == self.thread_id()
    }

    fn thread_id(&self) -> ThreadId {
        self.thread.id()
    }
}

impl<T> LatestValueDispatcher<T> {
    /// Starts shutdown with no hook, taking no lock. Only for a caller that is the sole user of
    /// the dispatcher, so no hooked close can race it.
    pub(crate) fn close_detached(&self) {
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
        if let Some(value) = shared.take_value() {
            if let Some(next) = shared.take_listeners() {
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
            if let Some(next) = shared.take_listeners() {
                listeners = next;
                continue;
            }
            #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
            thread::park();
        }
    }
    drop(shared.take_value());
    drop(listeners);
    // Every publisher holds the registry lock, so emptying the cell inside it leaves nothing
    // behind that a racing `remove_listener` published after this point.
    let (hook, registered, handed_over) = {
        let mut registry = shared.registry.lock();
        (
            registry.close_hook.take(),
            std::mem::replace(&mut registry.listeners, Arc::from([])),
            shared.take_listeners(),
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
