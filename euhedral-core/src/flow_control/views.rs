//! Values the lattice's workers read on every frame, handed to them through queues.
//!
//! A *cell* is a slot of lattice-wide state that changes only when the lattice is rebuilt: a vertex's routing
//! generation, an edge's parent, a CPU's cache. The writer ([`set_cell`](UpstreamRegistry::set_cell), lifecycle work)
//! keeps the current value under a lifecycle lock and sends it, through a queue, to the mailbox of every registered
//! reader. A reader drains its mailbox in one batch at the start of each cycle and applies the values to a **view**
//! only it reads. A frame reads the view: no lock, no atomic read-modify-write, no shared line, no reference count. The
//! value a view replaced is dropped by its reader; the last `Arc` to go ends the generation. Nothing is reclaimed by an
//! epoch or a barrier.
//!
//! There are three reader states, and no reader ever takes the lock on its steady-state read path:
//! - A **worker** (or any thread that calls [`register_reader`](UpstreamRegistry::register_reader)) is a *full* reader:
//!   its view holds `Arc`s and direct typed pointers, so a read costs no lock, no atomic RMW, and no `Any` downcast.
//!   A worker drains at the start of every cycle, and its parks are timed, so a replaced generation waits at most one
//!   park.
//! - Any other thread starts as a *light* reader on its first read, with a mailbox and view that hold `Weak`s: a read
//!   upgrades each accessed cell for the length of the call, so a thread that reads a few times and goes idle never
//!   keeps a replaced generation alive.
//! - After [`PROMOTE_THRESHOLD`] consecutive reads, an unregistered thread promotes in place (with zero allocations) to
//!   an *auto-full* reader (`ReaderKind::AutoFull`), gaining the same zero-RMW full-reader fast path as a worker.
//!   Same-thread cell updates drain its view immediately, thread exit withdraws its mailbox and drops held values, and
//!   if the thread goes idle while updates pile up past [`LIGHT_BACKLOG`], `Store::replace` evicts it just like a light
//!   reader so it recovers cleanly on its next read.

use super::registry::UpstreamRegistry;
use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
use euhedral_data_structures::sync::{HotScope, LifecycleMutex};
use std::any::Any;
use std::cell::RefCell;
use std::marker::PhantomData;
use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering, fence};
use std::sync::{Arc, Weak};

/// Process-wide monotonic cell epoch generator starting at 1 (0 is reserved for `Entry::EMPTY`),
/// ensuring no two `Cell<T>` instances across any registries can share an epoch.
static NEXT_CELL_EPOCH: AtomicU64 = AtomicU64::new(1);

type Value = Arc<dyn Any + Send + Sync>;
type WeakValue = Weak<dyn Any + Send + Sync>;

/// A slot of lattice state of type `T`, made by [`UpstreamRegistry::cell`].
pub struct Cell<T> {
    id: usize,
    /// How many times the id was freed before this cell got it: a view whose entry for the id has another epoch holds
    /// a dead cell's value, not this one's.
    epoch: u64,
    views: Arc<Views>,
    _marker: PhantomData<fn() -> T>,
}

impl<T> Drop for Cell<T> {
    /// The cell's id goes back to the registry for the next cell, after every reader let go of what it held for it.
    fn drop(&mut self) {
        self.views.free(self.id);
    }
}

impl<T> std::fmt::Debug for Cell<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Cell").field("id", &self.id).finish()
    }
}

/// What a reader holds for one cell: nothing, the value, or (for a light reader) a weak reference to it.
#[derive(Clone)]
enum Slot {
    Empty,
    Full(Value),
    Light(WeakValue),
}

/// One value sent to a reader.
struct Update {
    cell: usize,
    epoch: u64,
    slot: Slot,
}

/// What a view holds for one cell id: the value, a direct data pointer for `Slot::Full` reads,
/// and the epoch of the cell that value belongs to.
#[derive(Clone)]
struct Entry {
    epoch: u64,
    /// Data pointer derived from `Arc::as_ptr(&value).cast::<()>()` when `slot` is `Slot::Full`,
    /// or null for `Slot::Empty` and `Slot::Light`.
    raw_ptr: *const (),
    slot: Slot,
}

impl Entry {
    const EMPTY: Entry = Entry {
        epoch: 0,
        raw_ptr: std::ptr::null(),
        slot: Slot::Empty,
    };

    #[inline]
    fn from_slot(epoch: u64, slot: Slot) -> Self {
        let raw_ptr = match &slot {
            Slot::Full(value) => Arc::as_ptr(value).cast::<()>(),
            Slot::Empty | Slot::Light(_) => std::ptr::null(),
        };
        Self {
            epoch,
            raw_ptr,
            slot,
        }
    }
}

struct Reader {
    id: u64,
    kind: ReaderKind,
    mailbox: Producer<Update, Multi>,
    /// Shared view state carrying inline `dirty` and `evicted` atomic flags.
    state: Arc<ViewState>,
}

/// How many updates a light reader's mailbox may hold before the writer drops the reader. A light reader that stops
/// reading (a thread that pushed once and went elsewhere) would otherwise collect an update for every change of the
/// lattice for as long as it lives.
const LIGHT_BACKLOG: u64 = 1024;

/// How many consecutive reads an unregistered thread performs as a light reader before
/// automatically promoting to a full reader (eliminating per-read `Weak::upgrade` and `Arc::drop`
/// atomic RMWs for sustained external pushers).
const PROMOTE_THRESHOLD: u32 = 64;

/// The authoritative values, and the mailboxes to keep up to date. Changed under the lock only.
#[derive(Default)]
struct Store {
    values: Vec<Option<Value>>,
    /// The epoch of each id: how many cells have freed it.
    epochs: Vec<u64>,
    /// Ids of the cells that were dropped, for the next cell.
    free: Vec<usize>,
    readers: Vec<Reader>,
    next_reader: u64,
}

impl Store {
    /// What a reader of the given kind holds for `value`.
    fn slot(value: &Option<Value>, light: bool) -> Slot {
        match value {
            None => Slot::Empty,
            Some(value) if light => Slot::Light(Arc::downgrade(value)),
            Some(value) => Slot::Full(value.clone()),
        }
    }

    fn slots(&self, light: bool) -> Vec<Entry> {
        self.values
            .iter()
            .zip(&self.epochs)
            .map(|(value, &epoch)| Entry::from_slot(epoch, Self::slot(value, light)))
            .collect()
    }

    /// Stores `value` and sends it to every reader. Returns the value replaced.
    fn replace(&mut self, cell: usize, value: Option<Value>) -> Option<Value> {
        let replaced = std::mem::replace(&mut self.values[cell], value.clone());
        let epoch = self.epochs[cell];
        let mut evicted = false;
        for reader in &self.readers {
            if reader.kind.is_evictable() && reader.mailbox.size_long() > LIGHT_BACKLOG {
                reader.state.evicted.store(true, Ordering::Release);
                reader.state.dirty.store(true, Ordering::Release);
                evicted = true;
                continue;
            }
            let _ = reader.mailbox.offer(Update {
                cell,
                epoch,
                slot: Self::slot(&value, reader.kind.is_light()),
            });
            reader.state.dirty.store(true, Ordering::Release);
        }
        if evicted {
            self.readers
                .retain(|reader| !reader.state.evicted.load(Ordering::Relaxed));
        }
        replaced
    }
}

/// The lattice's cells and its readers.
pub(crate) struct Views {
    store: LifecycleMutex<Store>,
}

impl Views {
    pub(crate) fn new() -> Self {
        Self {
            store: LifecycleMutex::new(Store {
                next_reader: 1,
                ..Store::default()
            }),
        }
    }

    /// An id for a new cell, and its globally unique nonzero epoch: a dropped cell's id or a new
    /// slot.
    fn allocate(&self) -> (usize, u64) {
        let _cold = HotScope::leave();
        let mut store = self.store.lock();
        match store.free.pop() {
            Some(id) => (id, store.epochs[id]),
            None => {
                let epoch = NEXT_CELL_EPOCH.fetch_add(1, Ordering::Relaxed);
                store.values.push(None);
                store.epochs.push(epoch);
                let id = store.values.len() - 1;
                // Readers get an (empty) entry for the new id at their next drain, so that a read of a cell nobody has
                // set yet finds one; a read that began before the drain finds none and reads under the lock.
                drop(store.replace(id, None));
                (id, epoch)
            }
        }
    }

    /// The current value of cell `id` if it is still the cell of `epoch`, read under the lock.
    fn value(&self, id: usize, epoch: u64) -> Option<Value> {
        let _cold = HotScope::leave();
        let store = self.store.lock();
        if store.epochs.get(id) != Some(&epoch) {
            return None;
        }
        store.values.get(id)?.clone()
    }

    /// Empties the cell `id` for every reader, and keeps the id for the next cell.
    fn free(&self, id: usize) {
        let _cold = HotScope::leave();
        let replaced = {
            let mut store = self.store.lock();
            // The next cell of this id gets a fresh process-wide epoch: a view that still holds
            // the dead cell's value for the id (it cannot drain inside a read) sees that the epoch
            // is not the new cell's.
            store.epochs[id] = NEXT_CELL_EPOCH.fetch_add(1, Ordering::Relaxed);
            let replaced = store.replace(id, None);
            store.free.push(id);
            replaced
        };
        // Outside the lock: dropping the last holder of a generation may take lifecycle locks of its own.
        drop(replaced);
    }
}

/// How a thread is registered as a reader of a registry.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ReaderKind {
    /// Explicitly registered via [`UpstreamRegistry::register_reader`] (workers).
    Full,
    /// Automatically promoted from [`Self::Light`] after sustained reading.
    AutoFull,
    /// Unregistered thread before reaching [`PROMOTE_THRESHOLD`].
    Light,
}

impl ReaderKind {
    #[inline]
    const fn is_light(self) -> bool {
        matches!(self, Self::Light)
    }

    #[inline]
    const fn is_evictable(self) -> bool {
        matches!(self, Self::Light | Self::AutoFull)
    }
}

/// This thread's view for one registry.
struct ThreadView {
    registry: Weak<UpstreamRegistry>,
    registry_id: u64,
    reader_id: u64,
    kind: ReaderKind,
    view: Arc<ViewState>,
}

/// 1-entry fast TLS cache for the most recently read full-reader view on this thread.
struct FastView {
    registry_id: u64,
    state: Arc<ViewState>,
}

struct ViewState {
    /// Set by the writer after offering to `mailbox`; cleared when `drain_slow` drains it.
    dirty: AtomicBool,
    /// Whether the writer dropped this (light) reader for a mailbox that backed up.
    evicted: AtomicBool,
    /// Number of reads completed while light; promotes to [`ReaderKind::AutoFull`] at
    /// [`PROMOTE_THRESHOLD`]. Only touched by the owning reader thread.
    light_reads: std::cell::Cell<u32>,
    /// Reader-thread-only cell values; never touched by writers.
    values: RefCell<Vec<Entry>>,
    /// Reader-thread-only mailbox consumer; never touched by writers.
    mailbox: RefCell<Consumer<Update, Single>>,
}

// SAFETY: Writers only ever access the atomic fields `dirty` and `evicted`.
// `light_reads`, `values`, and `mailbox` are only ever accessed by the single owning reader thread.
// `ThreadView::drop` removes the `Reader` from `Store::readers` and clears `values` and `mailbox`
// on the owning thread before `ThreadView` drops its `Arc<ViewState>`.
unsafe impl Send for ViewState {}
unsafe impl Sync for ViewState {}

/// Thread-bound handle to a worker's full-reader view, resolved once at worker startup so
/// `run_cycle` refreshes the view without TLS or `THREAD_VIEWS` lookups.
pub(crate) struct ViewHandle {
    state: Arc<ViewState>,
    _not_send_sync: PhantomData<*const ()>,
}

impl ViewHandle {
    /// Applies any queued cell updates to the worker's view. One `Acquire` load when clean.
    #[inline]
    pub(crate) fn refresh(&self) {
        self.state.drain();
    }
}

impl Drop for ThreadView {
    fn drop(&mut self) {
        // First stop the writer from offering to this mailbox.
        if let Some(registry) = self.registry.upgrade() {
            let _cold = HotScope::leave();
            let mut store = registry.views().store.lock();
            store.readers.retain(|reader| reader.id != self.reader_id);
        }
        // The thread's last holds on generations go here, as a reader: the values of the view and the updates still in
        // the mailbox. A retirement a release runs must not wait on this thread (this may be a worker's thread-local
        // destructor).
        let _reader = ReaderContext::enter();
        if let Ok(mut values) = self.view.values.try_borrow_mut() {
            let old = std::mem::take(&mut *values);
            drop(values);
            drop(old);
        }
        if let Ok(mut mailbox) = self.view.mailbox.try_borrow_mut() {
            while let Some(update) = mailbox.poll() {
                drop(update);
            }
        }
    }
}

thread_local! {
    static THREAD_VIEWS: RefCell<Vec<ThreadView>> = const { RefCell::new(Vec::new()) };
    static FAST_VIEW: RefCell<Option<FastView>> = const { RefCell::new(None) };
    static FAST_VIEW_STALE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static READER_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Clears `FAST_VIEW` immediately if unborrowed, otherwise marks it stale so the active
/// `with_view` clears it upon exit.
fn invalidate_fast_view() {
    let _ = FAST_VIEW.try_with(|fast| match fast.try_borrow_mut() {
        Ok(mut slot) => {
            *slot = None;
            let _ = FAST_VIEW_STALE.try_with(|stale| stale.set(false));
        }
        Err(_) => {
            let _ = FAST_VIEW_STALE.try_with(|stale| stale.set(true));
        }
    });
}

#[cold]
#[inline(never)]
fn clear_fast_view_if_stale() {
    let _ = FAST_VIEW.try_with(|fast| {
        if let Ok(mut slot) = fast.try_borrow_mut() {
            *slot = None;
            let _ = FAST_VIEW_STALE.try_with(|stale| stale.set(false));
        }
    });
}

/// Ensures `FAST_VIEW` is cleared on scope exit (including unwind) if invalidated during a read.
struct FastViewCleanup;

impl Drop for FastViewCleanup {
    #[inline]
    fn drop(&mut self) {
        if FAST_VIEW_STALE.try_with(|s| s.get()).unwrap_or(false) {
            clear_fast_view_if_stale();
        }
    }
}

/// Marks the code a reader runs while it lets go of values it held: the last holder of a replaced generation releases
/// it there, and that release must not wait.
struct ReaderContext;

impl ReaderContext {
    #[inline]
    fn enter() -> Self {
        let _ = READER_DEPTH.try_with(|depth| depth.set(depth.get() + 1));
        Self
    }
}

impl Drop for ReaderContext {
    #[inline]
    fn drop(&mut self) {
        let _ = READER_DEPTH.try_with(|depth| depth.set(depth.get() - 1));
    }
}

impl ViewState {
    /// Applies what the mailbox holds. Does nothing when no update was offered since the last
    /// drain, or when a read of this view is in progress further up the stack, which keeps a
    /// reference it handed out valid.
    #[inline]
    fn drain(&self) {
        if !self.dirty.load(Ordering::Acquire) {
            return;
        }
        self.drain_slow();
    }

    #[cold]
    #[inline(never)]
    fn drain_slow(&self) {
        let mut replaced = Vec::new();
        {
            let Ok(mut values) = self.values.try_borrow_mut() else {
                return;
            };
            let Ok(mut mailbox) = self.mailbox.try_borrow_mut() else {
                return;
            };
            // Clear `dirty` only once we hold exclusive access to `values` and `mailbox`. Any
            // offer published after this swap sets `dirty` back to true for the next drain.
            self.dirty.swap(false, Ordering::SeqCst);
            while let Some(update) = mailbox.poll() {
                if values.len() <= update.cell {
                    values.resize(update.cell + 1, Entry::EMPTY);
                }
                let entry = Entry::from_slot(update.epoch, update.slot);
                replaced.push(std::mem::replace(&mut values[update.cell], entry).slot);
            }
            if self.evicted.load(Ordering::Acquire) {
                // Keep `dirty` set so the next `with_view` notices eviction and re-registers.
                self.dirty.store(true, Ordering::Release);
            }
        }
        if !replaced.is_empty() {
            // The replaced values drop with no borrow held: the last holder of a generation ends
            // it, and that may read this view again. It does so as a reader: whatever that release
            // runs must not wait here.
            let _reader = ReaderContext::enter();
            drop(replaced);
        }
    }
}

impl UpstreamRegistry {
    /// A cell for a value of type `T`, holding nothing.
    pub fn cell<T: Send + Sync + 'static>(&self) -> Cell<T> {
        let (id, epoch) = self.views().allocate();
        Cell {
            id,
            epoch,
            views: self.views().clone(),
            _marker: PhantomData,
        }
    }

    /// Stores `value` in `cell` and sends it to every registered reader. Lifecycle work, off the frame path. A
    /// replaced value is dropped once the store and every full reader have let go of it.
    ///
    /// # Panics
    ///
    /// Panics if `cell` was created by a different [`UpstreamRegistry`].
    pub fn set_cell<T: Send + Sync + 'static>(&self, cell: &Cell<T>, value: Option<Arc<T>>) {
        assert!(
            Arc::ptr_eq(&cell.views, self.views()),
            "cell does not belong to this registry"
        );
        let _cold = HotScope::leave();
        let value: Option<Value> = value.map(|value| value as Value);
        let replaced = self.views().store.lock().replace(cell.id, value);
        // Outside the lock: dropping the last holder of a generation may take lifecycle locks of its own.
        drop(replaced);
        self.drain_auto_full();
    }

    /// Stores `value` in `cell` if `expected` accepts the value it holds now (decided under the lock), and sends it to
    /// the readers; returns whether it did. Java's compare-and-set of a reference to null, where the comparison is made
    /// on the value and not on an address that could be reused.
    ///
    /// # Panics
    ///
    /// Panics if `cell` was created by a different [`UpstreamRegistry`].
    pub fn set_cell_if<T: Send + Sync + 'static>(
        &self,
        cell: &Cell<T>,
        expected: impl FnOnce(Option<&T>) -> bool,
        value: Option<Arc<T>>,
    ) -> bool {
        assert!(
            Arc::ptr_eq(&cell.views, self.views()),
            "cell does not belong to this registry"
        );
        let _cold = HotScope::leave();
        let value: Option<Value> = value.map(|value| value as Value);
        let replaced = {
            let mut store = self.views().store.lock();
            let held = store.values[cell.id]
                .as_ref()
                .and_then(|held| held.downcast_ref::<T>());
            if !expected(held) {
                return false;
            }
            store.replace(cell.id, value)
        };
        drop(replaced);
        self.drain_auto_full();
        true
    }

    /// Drains this thread's view if it was auto-promoted to full, so a thread that pushed many
    /// frames and then updates or closes a cell sees the replaced generation drop immediately.
    fn drain_auto_full(&self) {
        let state = THREAD_VIEWS
            .try_with(|views| {
                views
                    .borrow()
                    .iter()
                    .find(|v| v.registry_id == self.id() && v.kind == ReaderKind::AutoFull)
                    .map(|v| v.view.clone())
            })
            .ok()
            .flatten();
        if let Some(state) = state {
            state.drain();
        }
    }

    /// The current value of `cell`, read under the lock. For lifecycle code; a frame reads its view.
    ///
    /// # Panics
    ///
    /// Panics if `cell` was created by a different [`UpstreamRegistry`].
    pub fn cell_value<T: Send + Sync + 'static>(&self, cell: &Cell<T>) -> Option<Arc<T>> {
        assert!(
            Arc::ptr_eq(&cell.views, self.views()),
            "cell does not belong to this registry"
        );
        let _cold = HotScope::leave();
        let store = self.views().store.lock();
        let value = store.values.get(cell.id)?.clone()?;
        value.downcast::<T>().ok()
    }

    /// Makes the calling thread a full reader: it gets a mailbox and a view that holds the values, and reads the cells
    /// with no lock and no reference-count update. A thread that already reads as a light reader is made a full one.
    /// A reader drains its mailbox when it starts a cycle ([`refresh_view`](Self::refresh_view)) and when it starts a
    /// read.
    pub fn register_reader(self: &Arc<Self>) {
        self.register_as(ReaderKind::Full);
    }

    fn register_as(self: &Arc<Self>, kind: ReaderKind) {
        let light = kind.is_light();
        // Views dropped here are dropped after the thread's list is released: their last values may read it.
        let mut doomed: Vec<ThreadView> = Vec::new();
        let mut cache_state: Option<Arc<ViewState>> = None;
        let _ = THREAD_VIEWS.try_with(|views| {
            let mut views = views.borrow_mut();
            let (dead, alive): (Vec<_>, Vec<_>) = views.drain(..).partition(|v| {
                v.registry.strong_count() == 0
                    || (v.registry_id == self.id()
                        && (v.view.evicted.load(Ordering::Acquire)
                            || (v.kind.is_light() && !light)))
            });
            *views = alive;
            doomed = dead;
            if let Some(existing) = views.iter_mut().find(|v| v.registry_id == self.id()) {
                if kind == ReaderKind::Full && existing.kind == ReaderKind::AutoFull {
                    let _cold = HotScope::leave();
                    let mut store = self.views().store.lock();
                    if let Some(reader) = store
                        .readers
                        .iter_mut()
                        .find(|r| r.id == existing.reader_id)
                    {
                        reader.kind = ReaderKind::Full;
                        existing.kind = ReaderKind::Full;
                    }
                }
                if !existing.kind.is_light() {
                    cache_state = Some(existing.view.clone());
                }
                return;
            }
            let _cold = HotScope::leave();
            let queue = MpscQueue::new(64);
            let mut store = self.views().store.lock();
            let reader_id = store.next_reader;
            store.next_reader += 1;
            let slots = store.slots(light);
            let state = Arc::new(ViewState {
                dirty: AtomicBool::new(false),
                evicted: AtomicBool::new(false),
                light_reads: std::cell::Cell::new(0),
                values: RefCell::new(slots),
                mailbox: RefCell::new(queue.consumer()),
            });
            store.readers.push(Reader {
                id: reader_id,
                kind,
                mailbox: queue.producer(),
                state: state.clone(),
            });
            drop(store);
            if !light {
                cache_state = Some(state.clone());
            }
            views.push(ThreadView {
                registry: Arc::downgrade(self),
                registry_id: self.id(),
                reader_id,
                kind,
                view: state,
            });
        });
        if !doomed.is_empty() {
            invalidate_fast_view();
        }
        if let Some(state) = cache_state {
            self.cache_fast_view(state);
        }
        drop(doomed);
    }

    #[inline]
    fn cache_fast_view(&self, state: Arc<ViewState>) {
        let _ = FAST_VIEW.try_with(|fast| {
            if let Ok(mut slot) = fast.try_borrow_mut() {
                *slot = Some(FastView {
                    registry_id: self.id(),
                    state,
                });
                let _ = FAST_VIEW_STALE.try_with(|stale| stale.set(false));
            }
        });
    }

    /// Withdraws the calling thread as a reader: its mailbox and view go, and the values it held are let go of.
    pub fn remove_reader(&self) {
        invalidate_fast_view();
        let removed: Vec<ThreadView> = THREAD_VIEWS
            .try_with(|views| {
                let mut views = views.borrow_mut();
                let (removed, kept) = views.drain(..).partition(|v| v.registry_id == self.id());
                *views = kept;
                removed
            })
            .unwrap_or_default();
        drop(removed);
    }

    /// Whether the calling thread is letting go of values it read as a reader: draining its mailbox, or ending a light
    /// read. A release that runs there is on a frame path (a worker's, or a producer's) and must not wait or run
    /// lifecycle work; the writer's own drop of a replaced value is not.
    pub(crate) fn in_reader_context() -> bool {
        READER_DEPTH
            .try_with(|depth| depth.get() > 0)
            .unwrap_or(false)
    }

    /// Whether the calling thread is a reader of this registry.
    pub fn is_reader(&self) -> bool {
        self.local_view().is_some()
    }

    /// Resolves and returns a thread-bound handle to the calling worker's full-reader view.
    pub(crate) fn view_handle(&self) -> Option<ViewHandle> {
        let (state, kind) = self.local_view_kind()?;
        if kind.is_light() {
            return None;
        }
        Some(ViewHandle {
            state,
            _not_send_sync: PhantomData,
        })
    }

    /// Applies what the calling reader's mailbox holds. A worker calls it at the start of each cycle, so a generation
    /// it no longer routes by is let go of promptly, also when it reads nothing.
    pub fn refresh_view(self: &Arc<Self>) {
        let refreshed = FAST_VIEW
            .try_with(|fast| {
                let borrow = fast.borrow();
                if let Some(cached) = borrow.as_ref()
                    && cached.registry_id == self.id()
                {
                    cached.state.drain();
                    return true;
                }
                false
            })
            .unwrap_or(false);
        if !refreshed
            && let Some((view, kind)) = self.local_view_kind()
            && !kind.is_light()
        {
            view.drain();
        }
    }

    /// The calling thread's view and its kind, if it is a reader of this registry.
    #[inline]
    fn local_view_kind(&self) -> Option<(Arc<ViewState>, ReaderKind)> {
        THREAD_VIEWS
            .try_with(|views| {
                views
                    .borrow()
                    .iter()
                    .find(|v| v.registry_id == self.id())
                    .map(|v| (v.view.clone(), v.kind))
            })
            .ok()
            .flatten()
    }

    fn local_view(&self) -> Option<Arc<ViewState>> {
        self.local_view_kind().map(|(view, _)| view)
    }

    /// Runs `f` with the calling thread's view of the cells. A thread that is not yet a reader becomes a light one
    /// first (its first read takes the lock once to register; every later read is lock-free), and promotes to a full
    /// reader after [`PROMOTE_THRESHOLD`] consecutive reads so sustained external pushers incur zero per-read atomic
    /// RMWs.
    #[inline]
    pub fn with_view<R>(self: &Arc<Self>, f: impl FnOnce(&View<'_>) -> R) -> R {
        let mut f = Some(f);
        let fast = FAST_VIEW.try_with(|fast| {
            if FAST_VIEW_STALE.try_with(|s| s.get()).unwrap_or(false) {
                return None;
            }
            let _cleanup = FastViewCleanup;
            let borrow = fast.borrow();
            if let Some(cached) = borrow.as_ref()
                && cached.registry_id == self.id()
            {
                let state = &cached.state;
                if state.dirty.load(Ordering::Acquire) {
                    if state.evicted.load(Ordering::Acquire) {
                        return None;
                    }
                    state.drain_slow();
                }
                let values = state.values.borrow();
                let result = (f.take().expect("closure runs once"))(&View {
                    source: Source::Full(&values),
                    views: self.views(),
                    cold: std::cell::Cell::new(None),
                });
                return Some(result);
            }
            None
        });
        match fast {
            Ok(Some(result)) => result,
            Ok(None) => self.with_view_slow(f.take().expect("closure not yet run")),
            Err(_) => self.with_view_exiting(f.take().expect("closure not yet run")),
        }
    }

    /// Promotes an existing light reader on this thread to [`ReaderKind::AutoFull`] in place,
    /// reusing its mailbox, `ViewState`, and `values` buffer with zero heap allocations.
    /// Returns `true` if promotion succeeded.
    fn promote_light_in_place(&self, state: &Arc<ViewState>) -> bool {
        let Ok(mut values) = state.values.try_borrow_mut() else {
            return false;
        };
        let Ok(mut mailbox) = state.mailbox.try_borrow_mut() else {
            return false;
        };
        let reader_id = THREAD_VIEWS
            .try_with(|views| {
                views
                    .borrow()
                    .iter()
                    .find(|v| v.registry_id == self.id() && v.kind == ReaderKind::Light)
                    .map(|v| v.reader_id)
            })
            .ok()
            .flatten();
        let Some(reader_id) = reader_id else {
            return false;
        };
        {
            let _cold = HotScope::leave();
            let mut store = self.views().store.lock();
            let Some(reader) = store.readers.iter_mut().find(|r| r.id == reader_id) else {
                return false;
            };
            reader.kind = ReaderKind::AutoFull;
            while mailbox.poll().is_some() {}
            state.dirty.store(false, Ordering::Release);
            if values.len() < store.values.len() {
                values.resize(store.values.len(), Entry::EMPTY);
            }
            for (entry, (val, &epoch)) in values
                .iter_mut()
                .zip(store.values.iter().zip(&store.epochs))
            {
                *entry = Entry::from_slot(epoch, Store::slot(val, false));
            }
        }
        drop(mailbox);
        drop(values);
        let _ = THREAD_VIEWS.try_with(|views| {
            if let Ok(mut views) = views.try_borrow_mut()
                && let Some(tv) = views.iter_mut().find(|v| v.registry_id == self.id())
            {
                tv.kind = ReaderKind::AutoFull;
            }
        });
        self.cache_fast_view(state.clone());
        true
    }

    #[cold]
    #[inline(never)]
    fn with_view_slow<R>(self: &Arc<Self>, f: impl FnOnce(&View<'_>) -> R) -> R {
        let local = match self.local_view_kind() {
            Some((state, ReaderKind::Light | ReaderKind::AutoFull))
                if state.evicted.load(Ordering::Acquire) =>
            {
                // The writer dropped this reader because it had stopped reading: register again, from the current
                // values.
                self.remove_reader();
                self.register_as(ReaderKind::Light);
                self.local_view_kind()
            }
            Some((state, ReaderKind::Light)) => {
                let reads = state.light_reads.get().saturating_add(1);
                state.light_reads.set(reads);
                if reads >= PROMOTE_THRESHOLD && self.promote_light_in_place(&state) {
                    Some((state, ReaderKind::AutoFull))
                } else {
                    Some((state, ReaderKind::Light))
                }
            }
            Some(local) => Some(local),
            None => {
                self.register_as(ReaderKind::Light);
                self.local_view_kind()
            }
        };
        match local {
            Some((state, ReaderKind::Full | ReaderKind::AutoFull)) => {
                self.cache_fast_view(state.clone());
                state.drain();
                let values = state.values.borrow();
                f(&View {
                    source: Source::Full(&values),
                    views: self.views(),
                    cold: std::cell::Cell::new(None),
                })
            }
            Some((state, ReaderKind::Light)) => with_light_view(&state, self.views(), f),
            None => self.with_view_exiting(f),
        }
    }

    #[cold]
    #[inline(never)]
    fn with_view_exiting<R>(self: &Arc<Self>, f: impl FnOnce(&View<'_>) -> R) -> R {
        // The thread's local storage is already gone (the thread is exiting): read a snapshot, under the lock.
        let snapshot = {
            let _cold = HotScope::leave();
            self.views().store.lock().slots(false)
        };
        f(&View {
            source: Source::Full(&snapshot),
            views: self.views(),
            cold: std::cell::Cell::new(None),
        })
    }
}

/// Out-of-line light-reader execution so full-reader frames never allocate [`Held`] on their stack.
#[cold]
#[inline(never)]
fn with_light_view<R>(state: &ViewState, views: &Views, f: impl FnOnce(&View<'_>) -> R) -> R {
    state.drain();
    // Declared first, so it ends after the view: the values this read upgraded are let go of in a reader
    // context.
    let _reader = ReaderContext::enter();
    let held = RefCell::new(Held::new());
    f(&View {
        source: Source::Light { state, held: &held },
        views,
        cold: std::cell::Cell::new(None),
    })
}

enum Source<'a> {
    Full(&'a [Entry]),
    /// A light reader's view: values upgraded during this call, kept until it ends.
    Light {
        state: &'a ViewState,
        held: &'a RefCell<Held>,
    },
}

/// The values a light read has upgraded: a handful, kept inline so that the read allocates nothing; a read of more
/// cells than that spills to a vector.
const HELD_INLINE: usize = 8;

struct Held {
    /// Initialized in `0..used`; uninitialized in `used..HELD_INLINE`.
    inline: [MaybeUninit<(usize, Value)>; HELD_INLINE],
    used: usize,
    spill: Vec<(usize, Value)>,
}

impl Held {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [const { MaybeUninit::uninit() }; HELD_INLINE],
            used: 0,
            spill: Vec::new(),
        }
    }

    #[inline]
    fn find(&self, id: usize) -> Option<*const (dyn Any + Send + Sync)> {
        for slot in &self.inline[..self.used] {
            // SAFETY: `0..self.used` are initialized by `push` and dropped only in `Drop`.
            let (held, value) = unsafe { slot.assume_init_ref() };
            if *held == id {
                return Some(Arc::as_ptr(value));
            }
        }
        if !self.spill.is_empty() {
            return self
                .spill
                .iter()
                .find(|(held, _)| *held == id)
                .map(|(_, value)| Arc::as_ptr(value));
        }
        None
    }

    #[inline]
    fn push(&mut self, id: usize, value: Value) {
        if self.used < HELD_INLINE {
            self.inline[self.used].write((id, value));
            self.used += 1;
        } else {
            self.spill.push((id, value));
        }
    }
}

impl Drop for Held {
    #[inline]
    fn drop(&mut self) {
        for slot in &mut self.inline[..self.used] {
            // SAFETY: `0..self.used` are initialized and dropped once here.
            unsafe { slot.assume_init_drop() };
        }
    }
}

/// The calling thread's view of the cells for one call of [`UpstreamRegistry::with_view`].
pub struct View<'a> {
    source: Source<'a>,
    /// The registry store this view belongs to, checked only on [`cold_get`](Self::cold_get) so
    /// foreign-registry cells return `None` with zero hot-path overhead.
    views: &'a Views,
    /// Values read under the lock for this call, where the view could not answer (see [`get`](Self::get)). One null
    /// word, and nothing allocated, on every read that stays on the view.
    cold: std::cell::Cell<Option<ColdValues>>,
}

/// Values a read took under the lock; boxed so that the view holds one word for them.
type ColdValues = Box<Vec<(usize, Value)>>;

/// What a light read found for a cell.
enum Found {
    Value(Value),
    /// The view cannot tell: read the cell under the lock.
    Cold,
    Nothing,
}

impl View<'_> {
    /// The value in `cell` as of the reader's last drain. Where the view cannot answer, the value is read under the
    /// lock instead: the id was freed and given to this cell after the view's last drain (a read in progress does not
    /// drain, and the view still holds the dead cell's value), or the writer dropped this light reader for a mailbox
    /// that backed up and skipped the offer that this read needs.
    #[inline]
    pub fn get<T: Send + Sync + 'static>(&self, cell: &Cell<T>) -> Option<&T> {
        match &self.source {
            Source::Full(entries) => match entries.get(cell.id) {
                Some(entry) if entry.epoch == cell.epoch => {
                    if entry.raw_ptr.is_null() {
                        None
                    } else {
                        // SAFETY: `entry.epoch == cell.epoch` guarantees this slot was written
                        // exclusively through a `Cell<T>` (every freed cell id increments its
                        // epoch), `entry.raw_ptr` came from `Arc::as_ptr(&value).cast::<()>()` on
                        // the `Arc` stored in `entry.slot` (`Slot::Full`), and `entries` is
                        // borrowed for the lifetime of `self`, keeping that `Arc` and its shared
                        // provenance alive.
                        Some(unsafe { &*entry.raw_ptr.cast::<T>() })
                    }
                }
                _ => self.cold_get(cell),
            },
            Source::Light { state, held } => self.light_get(state, held, cell),
        }
    }

    #[cold]
    #[inline(never)]
    fn light_get<T: Send + Sync + 'static>(
        &self,
        state: &ViewState,
        held: &RefCell<Held>,
        cell: &Cell<T>,
    ) -> Option<&T> {
        let existing = held.borrow().find(cell.id);
        let pointer = match existing {
            Some(pointer) => pointer,
            None => match Self::upgrade(state, cell) {
                Found::Value(value) => {
                    let pointer = Arc::as_ptr(&value);
                    held.borrow_mut().push(cell.id, value);
                    pointer
                }
                Found::Cold => return self.cold_get(cell),
                Found::Nothing => return None,
            },
        };
        // SAFETY: `held` keeps a clone of the `Arc` for the whole call, so the value lives as long as `self`;
        // an entry is only ever added, and a value is an `Arc` allocation, which does not move.
        let value: &(dyn Any + Send + Sync) = unsafe { &*pointer };
        value.downcast_ref::<T>()
    }

    /// The cell's current value under the lock, kept for the rest of the call.
    #[cold]
    #[inline(never)]
    fn cold_get<T: Send + Sync + 'static>(&self, cell: &Cell<T>) -> Option<&T> {
        if !std::ptr::eq(Arc::as_ptr(&cell.views), self.views) {
            return None;
        }
        let mut cold = self.cold.take().unwrap_or_default();
        let existing = cold
            .iter()
            .find(|(id, _)| *id == cell.id)
            .map(|(_, value)| Arc::as_ptr(value));
        let pointer = match existing {
            Some(pointer) => Some(pointer),
            None => cell.views.value(cell.id, cell.epoch).map(|value| {
                let pointer = Arc::as_ptr(&value);
                cold.push((cell.id, value));
                pointer
            }),
        };
        self.cold.set(Some(cold));
        // SAFETY: `cold` keeps a clone of the `Arc` for the whole call, so the value lives as long as `self`; an entry
        // is only ever added, and a value is an `Arc` allocation, which does not move (the vector may).
        let value: &(dyn Any + Send + Sync) = unsafe { &*pointer? };
        value.downcast_ref::<T>()
    }

    /// Upgrades the light reader's reference to a cell's value (one reference-count update, and no copy of the weak
    /// reference). A reference that has died was replaced after the last drain: the update that replaced it was queued
    /// before it died, so draining again finds the newer value.
    fn upgrade<T>(state: &ViewState, cell: &Cell<T>) -> Found {
        loop {
            let dead = match state.values.borrow().get(cell.id) {
                Some(entry) if entry.epoch == cell.epoch => match &entry.slot {
                    Slot::Empty | Slot::Full(_) => return Found::Nothing,
                    Slot::Light(weak) => match weak.upgrade() {
                        Some(value) => return Found::Value(value),
                        None => weak.clone(),
                    },
                },
                _ => return Found::Cold,
            };
            // A failed upgrade is a relaxed load of a count that reached zero. The thread that dropped the last
            // reference queued the replacement before it did; this fence makes that offer visible to the drain.
            fence(Ordering::Acquire);
            state.drain_slow();
            let newer = state.values.borrow().get(cell.id).cloned();
            match newer {
                Some(Entry {
                    epoch,
                    slot: Slot::Light(now),
                    ..
                }) if epoch == cell.epoch && !Weak::ptr_eq(&now, &dead) => {}
                _ if state.evicted.load(Ordering::Acquire) => {
                    // The writer dropped this reader and skipped the offer that replaced the value.
                    return Found::Cold;
                }
                Some(entry) if entry.epoch != cell.epoch => return Found::Cold,
                _ => return Found::Nothing,
            }
        }
    }
}

const _: () = {
    assert!(size_of::<View<'_>>() <= 40);
};

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;
    use std::thread;

    fn registry() -> Arc<UpstreamRegistry> {
        UpstreamRegistry::with_topology(4, euhedral_hardware_utils::util::CpuSet::new())
    }

    /// A value that counts its drops.
    struct Counted(u64, Arc<AtomicUsize>);

    impl Drop for Counted {
        fn drop(&mut self) {
            self.1.fetch_add(1, Ordering::SeqCst);
        }
    }

    #[test]
    fn a_thread_that_reads_without_registering_becomes_a_light_reader_on_its_first_read() {
        let registry = registry();
        let cell = registry.cell::<u64>();
        assert!(!registry.is_reader());
        assert!(registry.with_view(|view| view.get(&cell).is_none()));
        assert!(registry.is_reader(), "the first read registered the thread");
        registry.set_cell(&cell, Some(Arc::new(7)));
        assert_eq!(registry.with_view(|view| view.get(&cell).copied()), Some(7));
        registry.set_cell(&cell, None);
        assert!(registry.with_view(|view| view.get(&cell).is_none()));
        registry.remove_reader();
        assert!(!registry.is_reader());
    }

    #[test]
    #[allow(clippy::disallowed_methods)] // The test's own thread stands for a pusher that exits.
    fn a_thread_that_exits_withdraws_its_mailbox() {
        let registry = registry();
        let drops = Arc::new(AtomicUsize::new(0));
        let cell = Arc::new(registry.cell::<Counted>());
        registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));
        {
            let (registry, cell) = (registry.clone(), cell.clone());
            thread::spawn(move || {
                assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));
            })
            .join()
            .unwrap();
        }
        registry.set_cell(&cell, None);
        assert_eq!(
            drops.load(Ordering::SeqCst),
            1,
            "the exited thread no longer holds the value"
        );
        assert_eq!(
            registry.views().store.lock().readers.len(),
            0,
            "its mailbox is gone"
        );
    }

    #[test]
    fn a_light_reader_keeps_a_generation_only_for_the_length_of_its_read() {
        let registry = registry();
        let drops = Arc::new(AtomicUsize::new(0));
        let cell = registry.cell::<Counted>();
        registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));
        registry.with_view(|v| {
            assert_eq!(v.get(&cell).map(|c| c.0), Some(1));
            // Replaced during the read: the read keeps what it began with.
            registry.set_cell(&cell, Some(Arc::new(Counted(2, drops.clone()))));
            assert_eq!(drops.load(Ordering::SeqCst), 0);
            assert_eq!(v.get(&cell).map(|c| c.0), Some(1));
        });
        assert_eq!(
            drops.load(Ordering::SeqCst),
            1,
            "let go when the read ended, with no further read by the thread"
        );
        assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(2));
        registry.set_cell(&cell, None);
        assert_eq!(drops.load(Ordering::SeqCst), 2);
        assert!(registry.with_view(|v| v.get(&cell).is_none()));
    }

    #[test]
    fn a_dropped_cell_gives_its_id_to_the_next_and_the_readers_forget_what_it_held() {
        let registry = registry();
        let first = registry.cell::<u64>();
        registry.set_cell(&first, Some(Arc::new(5)));
        registry.register_reader();
        assert_eq!(registry.with_view(|v| v.get(&first).copied()), Some(5));
        let id = first.id;
        drop(first);
        let second = registry.cell::<u64>();
        assert_eq!(second.id, id, "the id came back");
        assert_eq!(
            registry.with_view(|v| v.get(&second).copied()),
            None,
            "the new cell starts empty, not with the old one's value"
        );
        // Churn: cells made and dropped do not grow the store.
        for _ in 0..1_000 {
            let cell = registry.cell::<u64>();
            registry.set_cell(&cell, Some(Arc::new(1)));
        }
        assert!(registry.views().store.lock().values.len() <= 3);
        registry.remove_reader();
    }

    #[test]
    fn a_light_reader_that_stops_reading_is_dropped_when_its_mailbox_backs_up() {
        let registry = registry();
        let cell = registry.cell::<u64>();
        registry.set_cell(&cell, Some(Arc::new(0)));
        assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(0));
        assert_eq!(registry.views().store.lock().readers.len(), 1);
        for value in 1..=(LIGHT_BACKLOG + 10) {
            registry.set_cell(&cell, Some(Arc::new(value)));
        }
        assert_eq!(
            registry.views().store.lock().readers.len(),
            0,
            "the writer stopped feeding a reader that never drains"
        );
        // The thread reads again: it registers again and sees the current value.
        assert_eq!(
            registry.with_view(|v| v.get(&cell).copied()),
            Some(LIGHT_BACKLOG + 10)
        );
        assert_eq!(registry.views().store.lock().readers.len(), 1);
        registry.remove_reader();
    }

    /// A read in progress does not drain, so its view still holds the value of a cell that was dropped; a cell that
    /// took the dropped one's id must not be given that value. Run by
    /// `a_full_readers_nested_read_does_not_see_a_dropped_cells_value_in_a_reused_id` and
    /// `a_light_readers_nested_read_does_not_see_a_dropped_cells_value_in_a_reused_id`.
    fn check_nested_read_of_a_reused_id(full: bool) {
        let registry = registry();
        let old = registry.cell::<u64>();
        registry.set_cell(&old, Some(Arc::new(7)));
        if full {
            registry.register_reader();
        }
        assert_eq!(registry.with_view(|v| v.get(&old).copied()), Some(7));
        registry.with_view(|outer| {
            let id = old.id;
            drop(old);
            let new = registry.cell::<u64>();
            assert_eq!(new.id, id, "the id was reused");
            registry.set_cell(&new, Some(Arc::new(9)));
            assert_eq!(
                registry.with_view(|nested| nested.get(&new).copied()),
                Some(9),
                "a nested read cannot drain, and must still not see the dead cell's 7"
            );
            assert_eq!(outer.get(&new).copied(), Some(9));
        });
        registry.remove_reader();
    }

    #[test]
    fn a_full_readers_nested_read_does_not_see_a_dropped_cells_value_in_a_reused_id() {
        check_nested_read_of_a_reused_id(true);
    }

    #[test]
    fn a_light_readers_nested_read_does_not_see_a_dropped_cells_value_in_a_reused_id() {
        check_nested_read_of_a_reused_id(false);
    }

    /// The writer drops a light reader whose mailbox backed up and skips the offers after that; a read that was
    /// already under way must still find the current value.
    #[test]
    fn a_light_read_that_is_evicted_while_it_runs_still_finds_the_current_value() {
        let registry = registry();
        let cell = registry.cell::<u64>();
        registry.set_cell(&cell, Some(Arc::new(0)));
        assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(0));
        let seen = registry.with_view(|v| {
            for value in 1..=(LIGHT_BACKLOG + 10) {
                registry.set_cell(&cell, Some(Arc::new(value)));
            }
            v.get(&cell).copied()
        });
        assert_eq!(seen, Some(LIGHT_BACKLOG + 10));
        registry.remove_reader();
    }

    /// A cell made while a read is in progress is unknown to the view of that read: a nested read of it finds the value
    /// under the lock instead of nothing. Run by `a_full_readers_nested_read_of_a_new_cell_finds_its_value` and
    /// `a_light_readers_nested_read_of_a_new_cell_finds_its_value`.
    fn check_nested_read_of_a_new_cell(full: bool) {
        let registry = registry();
        if full {
            registry.register_reader();
        }
        registry.with_view(|_| {
            let cell = registry.cell::<u64>();
            registry.set_cell(&cell, Some(Arc::new(5)));
            assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(5));
        });
        registry.remove_reader();
    }

    #[test]
    fn a_full_readers_nested_read_of_a_new_cell_finds_its_value() {
        check_nested_read_of_a_new_cell(true);
    }

    #[test]
    fn a_light_readers_nested_read_of_a_new_cell_finds_its_value() {
        check_nested_read_of_a_new_cell(false);
    }

    #[test]
    fn registering_a_light_reader_makes_it_a_full_one() {
        let registry = registry();
        let drops = Arc::new(AtomicUsize::new(0));
        let cell = registry.cell::<Counted>();
        registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));
        assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));
        registry.register_reader();
        assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));
        registry.set_cell(&cell, Some(Arc::new(Counted(2, drops.clone()))));
        assert_eq!(drops.load(Ordering::SeqCst), 0, "a full reader holds it");
        registry.remove_reader();
        assert_eq!(drops.load(Ordering::SeqCst), 1);
        registry.set_cell(&cell, None);
    }

    #[test]
    fn a_reader_sees_a_change_at_its_next_read_and_the_replaced_value_is_dropped_by_the_last_holder()
     {
        let registry = registry();
        let drops = Arc::new(AtomicUsize::new(0));
        let cell = registry.cell::<Counted>();
        registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));
        registry.register_reader();
        assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));

        registry.set_cell(&cell, Some(Arc::new(Counted(2, drops.clone()))));
        // The store let go of the first; the reader's view still holds it until it drains.
        assert_eq!(drops.load(Ordering::SeqCst), 0);
        assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(2));
        assert_eq!(
            drops.load(Ordering::SeqCst),
            1,
            "dropped by the reader that held it last"
        );

        registry.remove_reader();
        registry.set_cell(&cell, None);
        assert_eq!(drops.load(Ordering::SeqCst), 2);
    }

    #[test]
    fn a_read_in_progress_keeps_its_reference_valid_when_an_update_arrives() {
        let registry = registry();
        let cell = registry.cell::<u64>();
        registry.set_cell(&cell, Some(Arc::new(1)));
        registry.register_reader();
        registry.with_view(|view| {
            let held = view.get(&cell).unwrap();
            registry.set_cell(&cell, Some(Arc::new(2)));
            // A nested read does not drain: `held` stays what it was and `dirty` stays set.
            assert_eq!(
                registry.with_view(|inner| inner.get(&cell).copied()),
                Some(1)
            );
            assert_eq!(
                registry.with_view(|inner| inner.get(&cell).copied()),
                Some(1)
            );
            assert_eq!(*held, 1);
        });
        assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(2));
        // A clean read leaves the view drained; a later write wakes it again.
        assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(2));
        registry.set_cell(&cell, Some(Arc::new(3)));
        assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(3));
        registry.remove_reader();
    }

    #[test]
    fn a_light_reader_handles_more_than_inline_held_cells_and_drops_them() {
        let registry = registry();
        let drops = Arc::new(AtomicUsize::new(0));
        let count = HELD_INLINE + 4;
        let cells: Vec<_> = (0..count)
            .map(|i| {
                let cell = registry.cell::<Counted>();
                registry.set_cell(&cell, Some(Arc::new(Counted(i as u64, drops.clone()))));
                cell
            })
            .collect();
        registry.with_view(|view| {
            for (i, cell) in cells.iter().enumerate() {
                assert_eq!(view.get(cell).map(|c| c.0), Some(i as u64));
            }
            // Re-reading already-held cells hits both inline and spilled entries.
            for (i, cell) in cells.iter().enumerate() {
                assert_eq!(view.get(cell).map(|c| c.0), Some(i as u64));
            }
            for cell in &cells {
                registry.set_cell(cell, None);
            }
            assert_eq!(drops.load(Ordering::SeqCst), 0);
        });
        assert_eq!(drops.load(Ordering::SeqCst), count);
        registry.remove_reader();
    }

    #[test]
    fn set_cell_if_compares_under_the_lock() {
        let registry = registry();
        let cell = registry.cell::<u64>();
        registry.set_cell(&cell, Some(Arc::new(5)));
        assert!(!registry.set_cell_if(&cell, |held| held == Some(&6), None));
        assert_eq!(registry.cell_value(&cell).as_deref(), Some(&5));
        assert!(registry.set_cell_if(&cell, |held| held == Some(&5), Some(Arc::new(9))));
        assert_eq!(registry.cell_value(&cell).as_deref(), Some(&9));
    }

    #[test]
    #[allow(clippy::disallowed_methods)] // The test's own threads stand for workers and a remapper.
    fn readers_see_every_generation_in_order_and_each_is_dropped_once() {
        const READERS: usize = if cfg!(miri) { 2 } else { 6 };
        const GENERATIONS: u64 = if cfg!(miri) { 20 } else { 2_000 };
        let registry = registry();
        let drops = Arc::new(AtomicUsize::new(0));
        let cell = Arc::new(registry.cell::<Counted>());
        registry.set_cell(&cell, Some(Arc::new(Counted(0, drops.clone()))));
        let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let readers: Vec<_> = (0..READERS)
            .map(|_| {
                let (registry, cell, stop) = (registry.clone(), cell.clone(), stop.clone());
                thread::spawn(move || {
                    registry.register_reader();
                    let mut last = 0;
                    while !stop.load(Ordering::Acquire) {
                        let now = registry.with_view(|v| v.get(&cell).map(|c| c.0)).unwrap();
                        assert!(
                            now >= last,
                            "a reader never goes back to an older generation"
                        );
                        last = now;
                    }
                    last
                })
            })
            .collect();
        for generation in 1..=GENERATIONS {
            registry.set_cell(&cell, Some(Arc::new(Counted(generation, drops.clone()))));
        }
        stop.store(true, Ordering::Release);
        for reader in readers {
            reader.join().unwrap();
        }
        registry.set_cell(&cell, None);
        assert_eq!(
            drops.load(Ordering::SeqCst) as u64,
            GENERATIONS + 1,
            "every generation dropped exactly once"
        );
    }

    #[test]
    fn raw_ptr_full_read_handles_type_change_on_reused_cell_id_and_empty_cells() {
        let registry = registry();
        registry.register_reader();
        let first = registry.cell::<u64>();
        assert_eq!(registry.with_view(|v| v.get(&first).copied()), None);
        registry.set_cell(&first, Some(Arc::new(42)));
        assert_eq!(registry.with_view(|v| v.get(&first).copied()), Some(42));
        let reused_id = first.id;
        drop(first);

        let second = registry.cell::<String>();
        assert_eq!(second.id, reused_id);
        assert_eq!(registry.with_view(|v| v.get(&second).cloned()), None);
        registry.set_cell(&second, Some(Arc::new("reused".to_owned())));
        assert_eq!(
            registry.with_view(|v| v.get(&second).cloned()),
            Some("reused".to_owned())
        );
        registry.remove_reader();
    }

    #[test]
    #[allow(clippy::disallowed_methods)] // Spawns a peer thread to test external-pusher promotion and exit reclamation.
    fn sustained_external_pusher_promotes_in_place_and_reclaims_on_update_and_exit() {
        let registry = registry();
        let drops = Arc::new(AtomicUsize::new(0));
        let cell = Arc::new(registry.cell::<Counted>());
        registry.set_cell(&cell, Some(Arc::new(Counted(1, drops.clone()))));

        // Spawned external pusher exceeds PROMOTE_THRESHOLD, promotes to full in place, sees updates,
        // and releases its mailbox and held generation on thread exit.
        {
            let (registry, cell) = (registry.clone(), cell.clone());
            thread::spawn(move || {
                for _ in 0..=(PROMOTE_THRESHOLD + 4) {
                    assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(1));
                }
                let readers = registry.views().store.lock();
                assert_eq!(readers.readers.len(), 1);
                assert!(
                    readers.readers[0].kind == ReaderKind::AutoFull,
                    "sustained external pusher promoted in place to auto-full reader"
                );
            })
            .join()
            .unwrap();
        }
        assert_eq!(registry.views().store.lock().readers.len(), 0);
        registry.set_cell(&cell, Some(Arc::new(Counted(2, drops.clone()))));
        assert_eq!(drops.load(Ordering::SeqCst), 1);

        // Same-thread promoted reader reclaims immediately when this thread updates the cell.
        for _ in 0..=(PROMOTE_THRESHOLD + 4) {
            assert_eq!(registry.with_view(|v| v.get(&cell).map(|c| c.0)), Some(2));
        }
        registry.set_cell(&cell, None);
        assert_eq!(
            drops.load(Ordering::SeqCst),
            2,
            "same-thread update drains auto-promoted reader immediately"
        );
        registry.remove_reader();
        assert_eq!(registry.views().store.lock().readers.len(), 0);
    }

    #[test]
    fn remove_reader_inside_with_view_clears_fast_view_on_exit() {
        let registry = registry();
        let cell = registry.cell::<u64>();
        registry.set_cell(&cell, Some(Arc::new(99)));
        registry.register_reader();
        // Prime FAST_VIEW.
        assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(99));
        registry.with_view(|v| {
            let held = v.get(&cell).unwrap();
            registry.remove_reader();
            assert_eq!(*held, 99);
        });
        assert!(!registry.is_reader());
        assert_eq!(registry.views().store.lock().readers.len(), 0);
    }

    #[test]
    fn cross_registry_view_get_returns_none_without_type_confusion() {
        let reg_a = registry();
        let reg_b = registry();
        let cell_a = reg_a.cell::<u64>();
        let cell_b = reg_b.cell::<String>();
        reg_a.set_cell(&cell_a, Some(Arc::new(0xdead_beef_u64)));
        reg_b.set_cell(&cell_b, Some(Arc::new("hello".to_owned())));

        reg_a.register_reader();
        assert_eq!(
            reg_a.with_view(|v| v.get(&cell_a).copied()),
            Some(0xdead_beef_u64)
        );
        assert_eq!(reg_a.with_view(|v| v.get(&cell_b).cloned()), None);
        reg_a.remove_reader();

        // Also check from a light reader on reg_a.
        assert_eq!(reg_a.with_view(|v| v.get(&cell_b).cloned()), None);
        reg_a.remove_reader();
    }

    #[test]
    #[should_panic(expected = "cell does not belong to this registry")]
    fn set_cell_panics_on_foreign_registry_cell() {
        let reg_a = registry();
        let reg_b = registry();
        let cell_b = reg_b.cell::<u64>();
        reg_a.set_cell(&cell_b, Some(Arc::new(1)));
    }

    #[test]
    #[allow(clippy::disallowed_methods)] // Spawns a peer thread to test idle AutoFull eviction.
    fn idle_auto_full_reader_is_evicted_on_mailbox_backlog_and_recovers() {
        let registry = registry();
        let cell = Arc::new(registry.cell::<u64>());
        registry.set_cell(&cell, Some(Arc::new(0)));

        let (promoted_tx, promoted_rx) = std::sync::mpsc::channel::<()>();
        let (resume_tx, resume_rx) = std::sync::mpsc::channel::<()>();
        let reader_thread = {
            let (registry, cell) = (registry.clone(), cell.clone());
            thread::spawn(move || {
                for _ in 0..=(PROMOTE_THRESHOLD + 4) {
                    assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(0));
                }
                promoted_tx.send(()).unwrap();
                resume_rx.recv().unwrap();
                // After eviction while idle, the next read recovers cleanly with the latest value.
                assert_eq!(
                    registry.with_view(|v| v.get(&cell).copied()),
                    Some(LIGHT_BACKLOG + 10)
                );
            })
        };

        promoted_rx.recv().unwrap();
        assert_eq!(registry.views().store.lock().readers.len(), 1);
        for value in 1..=(LIGHT_BACKLOG + 10) {
            registry.set_cell(&cell, Some(Arc::new(value)));
        }
        assert_eq!(
            registry.views().store.lock().readers.len(),
            0,
            "idle AutoFull reader is evicted once its mailbox exceeds LIGHT_BACKLOG"
        );
        resume_tx.send(()).unwrap();
        reader_thread.join().unwrap();
        assert_eq!(registry.views().store.lock().readers.len(), 0);
    }

    #[test]
    fn nested_with_view_after_remove_reader_does_not_hit_stale_fast_view() {
        let registry = registry();
        let cell = registry.cell::<u64>();
        registry.set_cell(&cell, Some(Arc::new(10)));
        registry.register_reader();
        assert_eq!(registry.with_view(|v| v.get(&cell).copied()), Some(10));

        registry.with_view(|outer| {
            let held = outer.get(&cell).unwrap();
            registry.remove_reader();
            registry.set_cell(&cell, Some(Arc::new(20)));
            // Nested read must not hit the stale FAST_VIEW holding 10; it re-registers and sees 20.
            assert_eq!(
                registry.with_view(|inner| inner.get(&cell).copied()),
                Some(20)
            );
            assert_eq!(*held, 10);
        });
        registry.remove_reader();
    }
}
