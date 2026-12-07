//! The home of a source's key frame.
//!
//! `request` and `pull` run at every visit of a worker, so they do no heavy or high-frequency work: a small
//! continuation (O(1) bookkeeping, handing out a result that is ready) may run there, but anything that costs more or
//! recurs at the rate of the visits would hide from the workers, which measure what a frame costs and learn the shape
//! of the workload only from the frames they execute. A source that has such work (polling a device or the operating
//! system, finishing copies, detaching a set of sinks) therefore hands out a *key frame* whose `execute` does it.
//!
//! The source owns one reusable frame, the key. A worker that is run the frame does the work, and the frame's
//! [`recycle`](crate::frames::Frame::recycle) sends it home. While the key is out the source has no second one, so at most
//! one worker is ever in that work.
//!
//! **A key leaves a source only through `request`, which pushes it** to the downstream; the downstream routes it to a
//! worker (it is unordered, so any worker). A `pull` never pushes, and it never hands the key to its consumer either: the
//! pulling worker would run the frame through its executor while it still holds the source's handle, so that nothing
//! else could take ready work from the source until the work is done, and the work behind a key is long (a poll of every
//! registration, a system call, a device query per copy, a lock and the completion of every sink).
//!
//! [`KeySlot`] is the home: one atomic reference to the key. Taking it ([`KeySlot::take`]) is one swap with `Acquire`
//! and a null result means the key is away (there is no flag to read first); homing it is a swap (`AcqRel`, so that a
//! key found at home is dropped and never leaked). A key that is dropped without having run is replaced by a new one
//! ([`KeySlot::home_replacement`]), which never displaces what is there.
//!
//! A key that **polls** (asks a device or the operating system whether something ended) must not be pushed at
//! every visit while nothing ends: a pushed key reads as a productive handle and counts as work the worker ran, so
//! the worker would never park. [`KeyPacing`] is the back-off a polling source keeps beside its key. A request that
//! pushes the key shows the handle productive for that service only; the next request, which pushes nothing, shows it
//! empty again, because a request's only evidence of productivity is that it issued frames.

use crate::frames::{Frame, FrameBox, FrameHead, TypedFrame};
use euhedral_data_structures::queues::CompactPointer;
use std::error::Error;
use std::fmt;
use std::marker::PhantomData;
use std::ptr;
use std::sync::atomic::{AtomicPtr, AtomicU32, AtomicU64, Ordering};
use std::time::{Duration, Instant};

/// The home of one key: empty while the key is away.
///
/// The slot owns the key it holds and frees it when it drops. A key that is away is owned by whoever
/// took it, and its holder either homes it again or drops it.
pub struct KeySlot<K> {
    home: AtomicPtr<FrameHead>,
    /// The slot owns a `TypedFrame<K>` while it holds a key.
    owns: PhantomData<TypedFrame<K>>,
}

impl<K: Frame> KeySlot<K> {
    /// A slot with no key: the key is away from the start, or there is none.
    pub const fn empty() -> Self {
        Self {
            home: AtomicPtr::new(ptr::null_mut()),
            owns: PhantomData,
        }
    }

    /// A slot with `key` at home.
    pub fn with_key(key: TypedFrame<K>) -> Self {
        Self {
            home: AtomicPtr::new(key.into_raw()),
            owns: PhantomData,
        }
    }

    /// Takes the key out for a `request`, which pushes it to the downstream, or `None` if it is away. One swap, and
    /// nothing read before it: a null result is the key being away.
    pub fn take(&self) -> Option<TypedFrame<K>> {
        let key = self.home.swap(ptr::null_mut(), Ordering::Acquire);
        // SAFETY: a non-null pointer in the slot was made by `TypedFrame::into_raw` in `with_key`, `home` or
        // `home_replacement`, and the swap took it out, so this call alone owns the allocation now.
        (!key.is_null()).then(|| unsafe { TypedFrame::from_raw(key) })
    }

    /// Sends the key home. The slot must be empty: there is one key, and only its holder homes it. (A second key,
    /// a bug, displaces the key found there, which is dropped, in every build, and fails a debug build; nothing is
    /// leaked.)
    pub fn home(&self, key: TypedFrame<K>) {
        let previous = self.home.swap(key.into_raw(), Ordering::AcqRel);
        debug_assert!(
            previous.is_null(),
            "a key was homed while the slot already held one"
        );
        if !previous.is_null() {
            // SAFETY: a non-null pointer in the slot is a `TypedFrame::into_raw` from `with_key`, `home` or
            // `home_replacement`, and the swap took it out, so this call alone owns the allocation now.
            drop(unsafe { TypedFrame::<K>::from_raw(previous) });
        }
    }

    /// Homes the replacement of a key that was dropped without having run, only if the slot is empty (one
    /// compare-exchange; it is a cold path). If the slot already holds a key (the dropped one was a stray, or a second
    /// key was homed over it), the replacement is not wanted: `disarm` makes it inert, so that its own drop does not
    /// make another replacement, and it is dropped. A chain of replacements therefore ends at once.
    pub fn home_replacement(&self, key: TypedFrame<K>, disarm: impl FnOnce(&mut K)) {
        let raw = key.into_raw();
        if self
            .home
            .compare_exchange(ptr::null_mut(), raw, Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            // SAFETY: the exchange failed, so `raw` was not stored and this call still owns the allocation.
            let mut key = unsafe { TypedFrame::<K>::from_raw(raw) };
            disarm(&mut key);
            drop(key);
        }
    }
}

/// Error returned when [`KeyPacing::with_windows`] receives invalid backoff windows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyPacingError {
    base_window: Duration,
    max_window: Duration,
}

impl KeyPacingError {
    /// The `base_window` argument passed to [`KeyPacing::with_windows`].
    pub const fn base_window(&self) -> Duration {
        self.base_window
    }

    /// The `max_window` argument passed to [`KeyPacing::with_windows`].
    pub const fn max_window(&self) -> Duration {
        self.max_window
    }
}

impl fmt::Display for KeyPacingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.base_window.is_zero() && self.max_window.is_zero() {
            write!(
                f,
                "key pacing base_window ({:?}) and max_window ({:?}) must be non-zero",
                self.base_window, self.max_window
            )
        } else if self.base_window.is_zero() {
            write!(
                f,
                "key pacing base_window must be non-zero, got {:?}",
                self.base_window
            )
        } else if self.max_window.is_zero() {
            write!(
                f,
                "key pacing max_window must be non-zero, got {:?}",
                self.max_window
            )
        } else {
            write!(
                f,
                "key pacing base_window ({:?}) must not exceed max_window ({:?})",
                self.base_window, self.max_window
            )
        }
    }
}

impl Error for KeyPacingError {}

/// The back-off of a key that polls blind: one that asks a device or the operating system whether something ended, with
/// nothing to say when it does.
///
/// A key pushed at every visit while nothing ends would keep a worker busy for ever. After a poll that found nothing the
/// source pushes the key again only after a **time** window: [`base_window`](Self::base_window) (default
/// [`BASE_WINDOW`](Self::BASE_WINDOW)), twice as long after each further empty poll, up to
/// [`max_window`](Self::max_window) (default [`MAX_WINDOW`](Self::MAX_WINDOW)), configurable via
/// [`with_windows`](Self::with_windows). Between pushes a visit pushes nothing, so the request
/// issued no frame and the handle reads unproductive (a request that issues no frame shows its handle empty, as a pull
/// that finds none does), and the worker parks. The window is time, not a count of visits, because a visit's interval varies by
/// two orders of magnitude with the load: the latency a poll adds stays within the window, whatever the load. The
/// default window is small on purpose (tens of microseconds).
///
/// Two things end the wait at once, and a source must not leave them to the window:
/// - **Events.** The source keeps a counter of the things that give the key something new to look at (a registration, a
///   submission, a move, a bell that rang). The key records the count before it polls ([`polling`](Self::polling)); a
///   poll that found nothing backs off only if the count did not move since ([`empty`](Self::empty)), and a visit
///   finds the count moved ([`fresh`](Self::fresh)). A counter, not a flag that the registering thread resets, so a
///   registration that races a poll is never lost.
/// - **A known time.** A wait that has a deadline (a timer) needs no polling before it: the source compares the
///   deadline with the clock itself.
///
/// The key's `execute` calls [`polling`](Self::polling) first, then [`found`](Self::found) or [`empty`](Self::empty).
/// The source's visits call [`fresh`](Self::fresh) and [`ready`](Self::ready), which the lattice serializes. The fields
/// are atomics only because the key runs on another thread; each is written by the key alone and a stale read costs one
/// visit. Nothing here loops or takes a lock; the clock is read only while a window is open.
#[derive(Debug)]
pub struct KeyPacing {
    epoch: Instant,
    base_window: Duration,
    max_window: Duration,
    /// Nanoseconds since `epoch`, plus one, before which a blind poll is not due; 0 when none is waited for.
    not_before: AtomicU64,
    /// Empty polls in a row, capped where the window reaches the maximum.
    step: AtomicU32,
    /// The event count the last poll started from.
    polled: AtomicU64,
}

impl KeyPacing {
    /// Default wait after the first empty poll (`16 us`).
    pub const BASE_WINDOW: Duration = Duration::from_micros(16);
    /// Default longest wait between two blind polls (`100 us`).
    pub const MAX_WINDOW: Duration = Duration::from_micros(100);

    /// Creates pacing with the default [`BASE_WINDOW`](Self::BASE_WINDOW) and
    /// [`MAX_WINDOW`](Self::MAX_WINDOW) backoff bounds.
    pub fn new() -> Self {
        Self::with_windows(Self::BASE_WINDOW, Self::MAX_WINDOW)
            .expect("BASE_WINDOW and MAX_WINDOW are valid non-zero bounds")
    }

    /// Creates pacing with caller-supplied backoff bounds.
    ///
    /// # Errors
    ///
    /// Returns [`KeyPacingError`] if `base_window` is zero, `max_window` is zero, or
    /// `base_window > max_window`.
    pub fn with_windows(
        base_window: Duration,
        max_window: Duration,
    ) -> Result<Self, KeyPacingError> {
        if base_window.is_zero() || max_window.is_zero() || base_window > max_window {
            return Err(KeyPacingError {
                base_window,
                max_window,
            });
        }
        Ok(Self {
            epoch: Instant::now(),
            base_window,
            max_window,
            not_before: AtomicU64::new(0),
            step: AtomicU32::new(0),
            polled: AtomicU64::new(0),
        })
    }

    /// The wait after the first empty poll.
    pub const fn base_window(&self) -> Duration {
        self.base_window
    }

    /// The longest wait between two blind polls.
    pub const fn max_window(&self) -> Duration {
        self.max_window
    }

    fn nanos(&self, at: Instant) -> u64 {
        u64::try_from(at.saturating_duration_since(self.epoch).as_nanos()).unwrap_or(u64::MAX)
    }

    /// The key starts a poll that will have seen `events`.
    pub fn polling(&self, events: u64) {
        self.polled.store(events, Ordering::Relaxed);
    }

    /// Whether `events` moved since the last poll started: something new to look at, whatever the window.
    pub fn fresh(&self, events: u64) -> bool {
        events != self.polled.load(Ordering::Relaxed)
    }

    /// Whether the window of the last empty poll is over. Reads the clock only while a window is open.
    pub fn ready(&self) -> bool {
        self.ready_at(Instant::now())
    }

    /// [`ready`](Self::ready) at `now`.
    pub fn ready_at(&self, now: Instant) -> bool {
        let not_before = self.not_before.load(Ordering::Relaxed);
        not_before == 0 || self.nanos(now).saturating_add(1) >= not_before
    }

    /// Whether a blind poll is due: something new, or the window is over.
    pub fn due(&self, events: u64) -> bool {
        self.fresh(events) || self.ready()
    }

    /// The poll found something: poll again at the next visit.
    pub fn found(&self) {
        if self.not_before.load(Ordering::Relaxed) != 0 || self.step.load(Ordering::Relaxed) != 0 {
            self.step.store(0, Ordering::Relaxed);
            self.not_before.store(0, Ordering::Relaxed);
        }
    }

    /// The poll found nothing, with `events` counted at its end: if the count moved since it started, something new
    /// arrived meanwhile and may not have been seen, so there is no back-off; otherwise the next window opens.
    pub fn empty(&self, events: u64) {
        self.empty_at(events, Instant::now());
    }

    /// [`empty`](Self::empty) at `now`.
    pub fn empty_at(&self, events: u64, now: Instant) {
        if self.fresh(events) {
            self.found();
            return;
        }
        let step = self.step.load(Ordering::Relaxed);
        let base_ns = self.base_window.as_nanos();
        let max_ns = self.max_window.as_nanos();
        // `Duration::MAX.as_nanos() < 2^94 < 2^127`, so shifting by `>= leading_zeros()` always
        // exceeds `max_ns` and caps cleanly without overflow.
        let window_ns = if step < base_ns.leading_zeros() {
            (base_ns << step).min(max_ns)
        } else {
            max_ns
        };
        if window_ns < max_ns {
            self.step.store(step + 1, Ordering::Relaxed);
        }
        let wait_ns = u64::try_from(window_ns).unwrap_or(u64::MAX);
        let until = self.nanos(now).saturating_add(wait_ns).saturating_add(1);
        self.not_before.store(until, Ordering::Relaxed);
    }
}

impl Default for KeyPacing {
    fn default() -> Self {
        Self::new()
    }
}

impl<K> Drop for KeySlot<K> {
    fn drop(&mut self) {
        let key = *self.home.get_mut();
        if !key.is_null() {
            // SAFETY: the slot owns what it holds (a `TypedFrame::into_raw` allocation), and `&mut self` means no other
            // thread can take it.
            drop(unsafe { <FrameBox as CompactPointer>::from_raw(key.cast()) });
        }
    }
}

impl<K: Frame> Default for KeySlot<K> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<K: Frame> std::fmt::Debug for KeySlot<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("KeySlot")
            .field("home", &!self.home.load(Ordering::Relaxed).is_null())
            .finish()
    }
}

// SAFETY: the slot hands a `TypedFrame<K>` from the thread that homes it to the thread that takes it, which
// `K: Send` allows; no shared reference to a `K` ever exists, so `K` needs no `Sync`.
unsafe impl<K: Send> Sync for KeySlot<K> {}

#[cfg(test)]
#[path = "../../tests/unit/generics/key_slot.rs"]
mod tests;
