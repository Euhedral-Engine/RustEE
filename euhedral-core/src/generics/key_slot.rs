//! A reusable key should leave through a push from `request`. Keep `pull` synchronous.
//! Home the key after use. A polling source can use [`KeyPacing`] to space out empty polls.

mod home;
mod pacing;

use crate::frames::{Frame, FrameBox, FrameHead, TypedFrame};
use euhedral_data_structures::queues::CompactPointer;
use home::Home;
use pacing::Pacing;
use std::error::Error;
use std::fmt;
use std::marker::PhantomData;
use std::time::{Duration, Instant};

/// The home of one key: empty while the key is away.
///
/// The slot owns the key it holds and frees it when it drops. A key that is away is owned by whoever
/// took it, and its holder either homes it again or drops it.
pub struct KeySlot<K> {
    home: Home<FrameHead>,
    /// The slot owns a `TypedFrame<K>` while it holds a key.
    owns: PhantomData<TypedFrame<K>>,
}

impl<K: Frame> KeySlot<K> {
    /// A slot with no key: the key is away from the start, or there is none.
    pub const fn empty() -> Self {
        Self {
            home: Home::empty().0,
            owns: PhantomData,
        }
    }

    /// A slot with `key` at home.
    pub fn with_key(key: TypedFrame<K>) -> Self {
        Self {
            home: Home::new(key.into_raw()),
            owns: PhantomData,
        }
    }

    /// Takes the key if it is home.
    pub fn take(&self) -> Option<TypedFrame<K>> {
        let key = self.home.take();
        // SAFETY: the swap removed the sole owner previously stored by TypedFrame::into_raw.
        (!key.is_null()).then(|| unsafe { TypedFrame::from_raw(key) })
    }

    /// Returns the key to an empty slot. A second key displaces and drops the first.
    ///
    /// # Panics
    ///
    /// Debug builds panic after replacing an occupied slot.
    pub fn home(&self, key: TypedFrame<K>) {
        let previous = self.home.put(key.into_raw());
        if !previous.is_null() {
            // SAFETY: the swap transferred the displaced key to this call.
            drop(unsafe { TypedFrame::<K>::from_raw(previous) });
        }
        debug_assert!(
            previous.is_null(),
            "a key was homed while the slot already held one"
        );
    }

    /// Installs a replacement only if the slot is empty. Otherwise `disarm` should prevent
    /// the rejected key from making another replacement when dropped.
    pub fn home_replacement(&self, key: TypedFrame<K>, disarm: impl FnOnce(&mut K)) {
        let raw = key.into_raw();
        if !self.home.replace(raw) {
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

/// Spaces out empty polls by doubling a time window up to a configured maximum.
/// Record the event count before polling. A changed count makes a new poll due immediately.
///
/// Thread safe. The polling key should be the sole writer. Readers may see a stale sample.
pub struct KeyPacing {
    epoch: Instant,
    base_window: Duration,
    max_window: Duration,
    state: Pacing,
}

impl fmt::Debug for KeyPacing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyPacing")
            .field("epoch", &self.epoch)
            .field("base_window", &self.base_window)
            .field("max_window", &self.max_window)
            .field("not_before", &self.state.not_before())
            .field("step", &self.state.step())
            .field("polled", &self.state.polled())
            .finish()
    }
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
        if !pacing::valid(base_window.as_nanos(), max_window.as_nanos()) {
            return Err(KeyPacingError {
                base_window,
                max_window,
            });
        }
        Ok(Self {
            epoch: Instant::now(),
            base_window,
            max_window,
            state: Pacing::new().0,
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
        pacing::nanos(at.saturating_duration_since(self.epoch).as_nanos())
    }

    /// The key starts a poll that will have seen `events`.
    pub fn polling(&self, events: u64) {
        self.state.record(events);
    }

    /// Whether `events` moved since the last poll started: something new to look at, whatever the window.
    pub fn fresh(&self, events: u64) -> bool {
        self.state.fresh(events)
    }

    /// Whether the window of the last empty poll is over.
    pub fn ready(&self) -> bool {
        self.ready_at(Instant::now())
    }

    /// [`ready`](Self::ready) at `now`.
    pub fn ready_at(&self, now: Instant) -> bool {
        let not_before = self.state.not_before();
        not_before == 0 || pacing::ready(not_before, self.nanos(now))
    }

    /// Whether a blind poll is due: something new, or the window is over.
    pub fn due(&self, events: u64) -> bool {
        self.fresh(events) || self.ready()
    }

    /// The poll found something: poll again at the next visit.
    pub fn found(&self) {
        self.state.reset();
    }

    /// A changed event count resets the backoff. Otherwise start the next window.
    pub fn empty(&self, events: u64) {
        self.empty_at(events, Instant::now());
    }

    /// [`empty`](Self::empty) at `now`.
    pub fn empty_at(&self, events: u64, now: Instant) {
        if self.fresh(events) {
            self.found();
            return;
        }
        self.state.delay(
            self.base_window.as_nanos(),
            self.max_window.as_nanos(),
            self.nanos(now),
        );
    }
}

impl Default for KeyPacing {
    fn default() -> Self {
        Self::new()
    }
}

impl<K> Drop for KeySlot<K> {
    fn drop(&mut self) {
        let key = self.home.take_for_drop();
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
            .field("home", &self.home.occupied())
            .finish()
    }
}

// SAFETY: the slot hands a `TypedFrame<K>` from the thread that homes it to the thread that takes it, which
// `K: Send` allows; no shared reference to a `K` ever exists, so `K` needs no `Sync`.
unsafe impl<K: Send> Sync for KeySlot<K> {}

#[cfg(test)]
#[path = "../../tests/unit/generics/key_slot.rs"]
mod tests;
