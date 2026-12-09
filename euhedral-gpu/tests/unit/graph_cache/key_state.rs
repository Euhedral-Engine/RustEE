use super::*;

const KEY: (u16, u32, u64) = (1, 0, 7);

/// A success clears the count of consecutive failures; a key with no entry gets none.
#[test]
fn a_recording_that_succeeds_clears_the_keys_count() {
    let mut states = KeyStates::new(16, DEFAULT_FAILED_AGE_OUT_USES);
    states.note_recorded(KEY);
    assert_eq!(states.record_failure(KEY, 1).count, 1);
    assert_eq!(states.record_failure(KEY, 2).count, 2);
    states.note_recorded(KEY);
    assert_eq!(states.record_failure(KEY, 3).count, 1);
    assert_eq!(states.record_failure(KEY, 4).count, 2);
}

/// The counts of failed recordings are per key, and survive other keys' failures.
#[test]
fn failed_recordings_are_counted_per_key() {
    let mut states = KeyStates::new(16, DEFAULT_FAILED_AGE_OUT_USES);
    let (a, b) = ((1u16, 1u32, 1u64), (2u16, 2u32, 2u64));
    assert_eq!(states.record_failure(a, 1).count, 1);
    assert_eq!(states.record_failure(b, 1).count, 1);
    assert_eq!(states.record_failure(a, 1).count, 2);
    let third = states.record_failure(a, 1);
    assert_eq!(third.count, 3);
    assert!(third.newly_unrecordable, "reaching the bound marks once");
    let sat = states.record_failure(a, 1);
    assert_eq!(sat.count, 3, "saturates");
    assert!(!sat.newly_unrecordable, "already marked");
    assert_eq!(states.record_failure(b, 1).count, 2);
    assert!(!states.mark_unrecordable(a, 1).newly_unrecordable);
    assert!(states.mark_unrecordable(b, 1).newly_unrecordable);
    assert!(
        !states.mark_unrecordable(b, 1).newly_unrecordable,
        "marked once"
    );
}

/// An unrecordable mark is not forgotten by a crowd of other keys' sightings, and key-state memory stays bounded.
#[test]
fn a_crowd_of_sightings_does_not_forget_an_unrecordable_key() {
    let mut states = KeyStates::new(4, DEFAULT_FAILED_AGE_OUT_USES);
    let bad = (9u16, 9u32, 9u64);
    states.mark_unrecordable(bad, 1);
    let crowd = if cfg!(miri) { 200 } else { 50_000u64 };
    for key in 0..crowd {
        let out = states.see((1u16, 1u32, key), 1);
        assert!(!out.unrecordable);
    }
    assert!(
        states.see(bad, 1).unrecordable,
        "unrecordable key must survive plain sightings churn"
    );
    assert!(
        states.states.len() <= states.seen_limit + states.failed_limit,
        "key-state map must stay bounded: len={} limit={}",
        states.states.len(),
        states.seen_limit + states.failed_limit
    );
    assert!(
        states.seen_order.len() <= states.seen_limit.saturating_mul(2),
        "seen queue must stay bounded"
    );
}

/// Repeated `Seen -> Failed -> Seen` cycles never break FIFO order or grow `seen_order` past `2 * seen_limit`.
#[test]
fn seen_failed_seen_cycles_preserve_fifo_order_and_bound_seen_queue() {
    let mut states = KeyStates::new(2, DEFAULT_FAILED_AGE_OUT_USES); // seen_limit = 8
    let cycling = (1u16, 0u32, 0u64);
    assert!(!states.see(cycling, 1).seen);

    for round in 0..40u64 {
        assert_eq!(states.record_failure(cycling, round + 1).count, 1);
        states.note_recorded(cycling);
        assert!(
            states.seen_order.len() <= states.seen_limit.saturating_mul(2),
            "round {round}: seen_order exceeded bound: {}",
            states.seen_order.len()
        );
    }

    for k in 1..states.seen_limit as u64 {
        assert!(!states.see((1, 0, k), 100).seen);
    }
    assert_eq!(states.record_failure(cycling, 100).count, 1);
    states.note_recorded(cycling);
    // Insert one more new key: key 1 (oldest) must be evicted, not `cycling` (newest).
    assert!(!states.see((1, 0, 999), 100).seen);
    assert!(
        states.see(cycling, 100).seen,
        "re-inserted cycling key must not be prematurely evicted by stale queue entries"
    );
    assert!(
        !states.see((1, 0, 1), 100).seen,
        "true oldest key 1 should have been evicted in FIFO order"
    );
    assert!(states.seen_order.len() <= states.seen_limit.saturating_mul(2));
}

/// Cleared failure entries are reused across many more keys than the table bound.
#[test]
fn cleared_failed_entries_are_reused_across_more_keys_than_the_bound() {
    let mut states = KeyStates::new(2, 100);
    for key in 0..64u64 {
        let k = (1u16, 0u32, key);
        assert_eq!(states.record_failure(k, 1).count, 1);
        assert_eq!(states.record_failure(k, 1).count, 2);
        states.note_recorded(k);
    }
}
