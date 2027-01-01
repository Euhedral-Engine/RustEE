use super::*;
use crate::frames::{Frame, FrameHeader, TypedFrame};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::thread;

/// A key that counts its drops and what it was told.
struct Key {
    drops: Arc<AtomicUsize>,
    /// Plain state of whoever holds the key.
    turns: u64,
}

impl Key {
    fn boxed(drops: &Arc<AtomicUsize>) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(1),
            Self {
                drops: drops.clone(),
                turns: 0,
            },
        )
    }
}

impl Frame for Key {}

impl Drop for Key {
    fn drop(&mut self) {
        self.drops.fetch_add(1, SeqCst);
    }
}

#[test]
fn the_key_is_taken_once_and_comes_back_when_homed() {
    let drops = Arc::new(AtomicUsize::new(0));
    let slot = KeySlot::with_key(Key::boxed(&drops));
    let key = slot.take().expect("at home");
    assert!(slot.take().is_none(), "away: nothing to take");
    slot.home(key);
    assert!(slot.take().is_some(), "home again");
    assert_eq!(
        drops.load(SeqCst),
        1,
        "only the take that was dropped here freed it"
    );
}

#[test]
fn an_empty_slot_has_no_key_and_takes_one_home() {
    let drops = Arc::new(AtomicUsize::new(0));
    let slot = KeySlot::<Key>::empty();
    assert!(slot.take().is_none());
    slot.home(Key::boxed(&drops));
    assert!(slot.take().is_some(), "the key was dropped by the take");
    assert_eq!(drops.load(SeqCst), 1);
}

#[test]
fn the_slot_frees_the_key_it_holds_and_not_one_that_is_away() {
    let drops = Arc::new(AtomicUsize::new(0));
    let slot = KeySlot::with_key(Key::boxed(&drops));
    drop(slot);
    assert_eq!(drops.load(SeqCst), 1, "a key at home goes with the slot");
    let slot = KeySlot::with_key(Key::boxed(&drops));
    let away = slot.take().expect("at home");
    drop(slot);
    assert_eq!(drops.load(SeqCst), 1, "a key that is away is its holder's");
    drop(away);
    assert_eq!(drops.load(SeqCst), 2);
}

#[test]
fn a_replacement_homes_only_into_an_empty_slot_and_a_chain_of_them_ends() {
    let drops = Arc::new(AtomicUsize::new(0));
    let slot = KeySlot::<Key>::empty();
    slot.home_replacement(Key::boxed(&drops), |_| panic!("homed: not disarmed"));
    assert_eq!(drops.load(SeqCst), 0, "the replacement is at home");
    // The slot holds a key: the replacement is disarmed and dropped, the key at home stays.
    let disarmed = Arc::new(AtomicUsize::new(0));
    slot.home_replacement(Key::boxed(&drops), |k| {
        disarmed.fetch_add(1, SeqCst);
        k.turns = 99;
    });
    assert_eq!(disarmed.load(SeqCst), 1);
    assert_eq!(drops.load(SeqCst), 1, "the refused replacement was dropped");
    assert_eq!(slot.take().expect("the first stays").turns, 0);
}

/// A key whose drop replaces it, as a source's keys do, and whose replacement is disarmed when it is refused.
struct Replacing {
    slot: std::sync::Weak<KeySlot<Replacing>>,
    made: Arc<AtomicUsize>,
}

impl Replacing {
    fn boxed(slot: &Arc<KeySlot<Replacing>>, made: &Arc<AtomicUsize>) -> TypedFrame<Self> {
        TypedFrame::new(
            FrameHeader::new(1),
            Self {
                slot: Arc::downgrade(slot),
                made: made.clone(),
            },
        )
    }
}

impl Frame for Replacing {}

impl Drop for Replacing {
    fn drop(&mut self) {
        if let Some(slot) = self.slot.upgrade() {
            self.made.fetch_add(1, SeqCst);
            let replacement = TypedFrame::new(
                FrameHeader::new(1),
                Replacing {
                    slot: self.slot.clone(),
                    made: self.made.clone(),
                },
            );
            slot.home_replacement(replacement, |k| k.slot = std::sync::Weak::new());
        }
    }
}

#[test]
fn a_stray_key_that_is_dropped_does_not_start_a_chain_of_replacements() {
    let made = Arc::new(AtomicUsize::new(0));
    let slot = Arc::new(KeySlot::<Replacing>::empty());
    slot.home(Replacing::boxed(&slot, &made));
    // A second key that is not in the slot (the bug the debug assertion of `home` catches) is dropped: it makes one
    // replacement, which the full slot refuses, and the refused one makes none: it ends there, not at a stack overflow.
    drop(Replacing::boxed(&slot, &made));
    assert_eq!(made.load(SeqCst), 1, "one replacement, refused, inert");
    // (A key taken out of the slot by the test is made inert before it is dropped, or its drop would replace it.)
    let take_inert = || {
        let mut key = slot.take().expect("a key at home");
        key.slot = std::sync::Weak::new();
    };
    take_inert();
    // Dropped with the slot empty: its replacement goes home.
    drop(Replacing::boxed(&slot, &made));
    assert_eq!(made.load(SeqCst), 2);
    take_inert();
    assert!(slot.take().is_none(), "and no chain left a third");
}

#[test]
fn eight_threads_never_hold_the_key_at_once() {
    const ROUNDS: usize = if cfg!(miri) { 20 } else { 20_000 };
    // The key holds a counter that only its holder touches, as a source's state would be.
    let drops = Arc::new(AtomicUsize::new(0));
    let slot = Arc::new(KeySlot::with_key(Key::boxed(&drops)));
    let threads: Vec<_> = (0..8)
        .map(|_| {
            let slot = slot.clone();
            thread::spawn(move || {
                let mut held = 0_u64;
                for _ in 0..ROUNDS {
                    if let Some(mut key) = slot.take() {
                        // A plain read-modify-write: a second holder would lose updates.
                        let v = key.turns;
                        key.turns = v + 1;
                        held += 1;
                        slot.home(key);
                    }
                }
                held
            })
        })
        .collect();
    let total: u64 = threads.into_iter().map(|t| t.join().unwrap()).sum();
    assert_eq!(slot.take().expect("home at the end").turns, total);
}

#[test]
fn the_window_doubles_after_each_empty_poll_up_to_the_cap_and_a_find_ends_it() {
    let pacing = KeyPacing::new();
    let t0 = Instant::now();
    assert!(pacing.ready_at(t0), "nothing was empty yet");
    let us = Duration::from_micros;
    let mut windows = Vec::new();
    for _ in 0..8 {
        pacing.polling(0);
        pacing.empty_at(0, t0);
        // The window is the time until the poll is due: probe it.
        let mut waited = 0;
        while !pacing.ready_at(t0 + us(waited)) {
            waited += 1;
        }
        windows.push(waited);
    }
    assert_eq!(windows, [16, 32, 64, 100, 100, 100, 100, 100]);
    pacing.empty_at(0, t0);
    assert!(!pacing.ready_at(t0 + us(99)));
    pacing.found();
    assert!(pacing.ready_at(t0), "a find polls at the next visit");
    pacing.empty_at(0, t0);
    assert!(!pacing.ready_at(t0 + us(15)));
    assert!(pacing.ready_at(t0 + us(16)), "and the window starts again");
}

#[test]
fn an_event_that_races_a_poll_is_never_lost() {
    let pacing = KeyPacing::new();
    let t0 = Instant::now();
    // The poll starts having seen 3 events; a fourth arrives while it runs; it finds nothing.
    pacing.polling(3);
    pacing.empty_at(4, t0);
    assert!(
        pacing.ready_at(t0),
        "no back-off: the fourth may not have been seen"
    );
    assert!(pacing.fresh(4), "and the next visit sees it");
    // The next poll sees all 4 and finds nothing: now it backs off.
    pacing.polling(4);
    pacing.empty_at(4, t0);
    assert!(!pacing.fresh(4));
    assert!(!pacing.ready_at(t0));
    // A fifth event ends the wait at once, whatever the window.
    assert!(pacing.fresh(5));
    assert!(pacing.due(5));
}

#[test]
fn new_and_default_preserve_documented_default_windows() {
    let from_new = KeyPacing::new();
    let from_default = KeyPacing::default();
    assert_eq!(from_new.base_window(), KeyPacing::BASE_WINDOW);
    assert_eq!(from_new.max_window(), KeyPacing::MAX_WINDOW);
    assert_eq!(from_default.base_window(), KeyPacing::BASE_WINDOW);
    assert_eq!(from_default.max_window(), KeyPacing::MAX_WINDOW);
    assert_eq!(KeyPacing::BASE_WINDOW, Duration::from_micros(16));
    assert_eq!(KeyPacing::MAX_WINDOW, Duration::from_micros(100));
}

#[test]
fn with_windows_uses_custom_backoff_sequence_and_resets_on_find() {
    let base = Duration::from_micros(5);
    let max = Duration::from_micros(25);
    let pacing = KeyPacing::with_windows(base, max).expect("valid custom windows");
    assert_eq!(pacing.base_window(), base);
    assert_eq!(pacing.max_window(), max);

    let t0 = Instant::now();
    assert!(pacing.ready_at(t0), "ready before any empty poll");
    let us = Duration::from_micros;
    let mut windows = Vec::new();
    for _ in 0..6 {
        pacing.polling(0);
        pacing.empty_at(0, t0);
        let mut waited = 0;
        while !pacing.ready_at(t0 + us(waited)) {
            waited += 1;
        }
        windows.push(waited);
    }
    assert_eq!(windows, [5, 10, 20, 25, 25, 25]);

    pacing.found();
    assert!(pacing.ready_at(t0), "find resets backoff immediately");
    pacing.empty_at(0, t0);
    assert!(!pacing.ready_at(t0 + us(4)));
    assert!(pacing.ready_at(t0 + us(5)));
}

#[test]
fn with_windows_equal_base_and_max_stays_constant_without_advancing_step() {
    let window = Duration::from_micros(10);
    let pacing = KeyPacing::with_windows(window, window).expect("equal non-zero windows are valid");
    assert_eq!(pacing.base_window(), window);
    assert_eq!(pacing.max_window(), window);

    let t0 = Instant::now();
    let ns = Duration::from_nanos;
    for _ in 0..10 {
        pacing.polling(0);
        pacing.empty_at(0, t0);
        assert!(!pacing.ready_at(t0 + window - ns(1)));
        assert!(pacing.ready_at(t0 + window));
        assert_eq!(pacing.step.load(Ordering::Relaxed), 0);
    }
}

#[test]
fn with_windows_rejects_zero_and_inverted_bounds_with_descriptive_error() {
    use crate::generics::KeyPacingError as PublicKeyPacingError;

    let zero_base = KeyPacing::with_windows(Duration::ZERO, Duration::from_micros(100))
        .expect_err("zero base_window must be rejected");
    let err_reexport: PublicKeyPacingError = zero_base;
    assert_eq!(err_reexport, zero_base);
    let _: &dyn Error = &zero_base;
    assert_eq!(zero_base.base_window(), Duration::ZERO);
    assert_eq!(zero_base.max_window(), Duration::from_micros(100));
    let msg = zero_base.to_string();
    assert!(msg.contains("base_window"), "unexpected message: {msg}");
    assert!(
        msg.contains(&format!("{:?}", Duration::ZERO)),
        "unexpected message: {msg}"
    );

    let zero_max = KeyPacing::with_windows(Duration::from_micros(16), Duration::ZERO)
        .expect_err("zero max_window must be rejected");
    assert_eq!(zero_max.base_window(), Duration::from_micros(16));
    assert_eq!(zero_max.max_window(), Duration::ZERO);
    let msg = zero_max.to_string();
    assert!(msg.contains("max_window"), "unexpected message: {msg}");
    assert!(
        msg.contains(&format!("{:?}", Duration::ZERO)),
        "unexpected message: {msg}"
    );

    let both_zero = KeyPacing::with_windows(Duration::ZERO, Duration::ZERO)
        .expect_err("both zero windows must be rejected");
    assert_eq!(both_zero.base_window(), Duration::ZERO);
    assert_eq!(both_zero.max_window(), Duration::ZERO);
    let msg = both_zero.to_string();
    assert!(msg.contains("base_window"), "unexpected message: {msg}");
    assert!(msg.contains("max_window"), "unexpected message: {msg}");
    assert!(
        msg.contains(&format!("{:?}", Duration::ZERO)),
        "unexpected message: {msg}"
    );

    let base = Duration::from_micros(200);
    let max = Duration::from_micros(100);
    let inverted =
        KeyPacing::with_windows(base, max).expect_err("base_window > max_window must be rejected");
    assert_eq!(inverted.base_window(), base);
    assert_eq!(inverted.max_window(), max);
    let msg = inverted.to_string();
    assert!(msg.contains("base_window"), "unexpected message: {msg}");
    assert!(msg.contains("max_window"), "unexpected message: {msg}");
    assert!(
        msg.contains(&format!("{base:?}")),
        "unexpected message: {msg}"
    );
    assert!(
        msg.contains(&format!("{max:?}")),
        "unexpected message: {msg}"
    );
}

#[test]
fn with_windows_handles_wide_ratio_and_large_cap_without_overflow() {
    let base = Duration::from_nanos(1);
    let max = Duration::from_secs(10);
    let pacing = KeyPacing::with_windows(base, max).expect("wide ratio is valid");
    let t0 = Instant::now();
    let max_ns = max.as_nanos();
    for step in 0..36_u32 {
        pacing.polling(0);
        pacing.empty_at(0, t0);
        let expected_ns = (1_u128 << step).min(max_ns) as u64;
        let expected = Duration::from_nanos(expected_ns);
        assert!(!pacing.ready_at(t0 + expected - Duration::from_nanos(1)));
        assert!(pacing.ready_at(t0 + expected));
    }
    assert_eq!(pacing.step.load(Ordering::Relaxed), 34);

    let unbounded = KeyPacing::with_windows(Duration::from_nanos(1), Duration::MAX)
        .expect("Duration::MAX cap is valid");
    for _ in 0..100 {
        unbounded.polling(0);
        unbounded.empty_at(0, t0);
        assert!(!unbounded.ready_at(t0));
    }
    assert!(unbounded.step.load(Ordering::Relaxed) < 128);
}

#[test]
fn empty_at_and_ready_at_saturate_at_u64_max_nanoseconds_without_overflow() {
    let pacing = KeyPacing::with_windows(Duration::from_micros(5), Duration::from_micros(25))
        .expect("valid custom windows");
    let epoch = pacing.epoch;
    let max_dur = Duration::from_nanos(u64::MAX);

    pacing.polling(0);
    pacing.empty_at(0, epoch);
    assert!(!pacing.ready_at(epoch));

    if let Some(at_max_minus_1) = epoch.checked_add(Duration::from_nanos(u64::MAX - 1)) {
        assert_eq!(pacing.nanos(at_max_minus_1), u64::MAX - 1);
        assert!(pacing.ready_at(at_max_minus_1));
        pacing.empty_at(0, at_max_minus_1);
        assert_eq!(pacing.not_before.load(Ordering::Relaxed), u64::MAX);
        assert!(pacing.ready_at(at_max_minus_1));
    }

    pacing.found();
    pacing.polling(0);
    pacing.empty_at(0, epoch);

    if let Some(at_max) = epoch.checked_add(max_dur) {
        assert_eq!(pacing.nanos(at_max), u64::MAX);
        assert!(pacing.ready_at(at_max));
        pacing.empty_at(0, at_max);
        assert_eq!(pacing.not_before.load(Ordering::Relaxed), u64::MAX);
        assert!(pacing.ready_at(at_max));
    }

    if let Some(at_max_plus_1) = epoch.checked_add(max_dur + Duration::from_nanos(1)) {
        assert_eq!(pacing.nanos(at_max_plus_1), u64::MAX);
        assert!(pacing.ready_at(at_max_plus_1));
        pacing.empty_at(0, at_max_plus_1);
        assert_eq!(pacing.not_before.load(Ordering::Relaxed), u64::MAX);
        assert!(pacing.ready_at(at_max_plus_1));
    }
}

#[test]
#[cfg(not(debug_assertions))]
fn a_second_key_is_dropped_not_leaked_in_a_release_build() {
    let drops = Arc::new(AtomicUsize::new(0));
    let slot = KeySlot::with_key(Key::boxed(&drops));
    slot.home(Key::boxed(&drops));
    assert_eq!(drops.load(SeqCst), 1, "the first was dropped");
    drop(slot);
    assert_eq!(drops.load(SeqCst), 2);
}

#[test]
#[cfg(debug_assertions)]
fn a_displaced_key_is_dropped_and_the_incoming_key_stays_home() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let first = Arc::new(AtomicUsize::new(0));
    let incoming = Arc::new(AtomicUsize::new(0));
    let slot = KeySlot::with_key(Key::boxed(&first));

    let result = catch_unwind(AssertUnwindSafe(|| slot.home(Key::boxed(&incoming))));
    assert!(result.is_err());
    assert_eq!(first.load(SeqCst), 1);
    assert_eq!(incoming.load(SeqCst), 0);
    let key = slot.take().expect("the incoming key stays home");
    assert!(Arc::ptr_eq(&key.drops, &incoming));
    drop(key);
    drop(slot);
    assert_eq!(first.load(SeqCst), 1);
    assert_eq!(incoming.load(SeqCst), 1);
}
