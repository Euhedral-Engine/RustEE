use super::*;

fn ok(_: usize) -> Result<(), GpuError> {
    Ok(())
}

#[test]
fn markers_are_numbered_in_order_and_complete_in_order() {
    let ring = MarkerRing::new(4);
    for expected in 1..=3 {
        assert_eq!(ring.mark(|| {}, ok).unwrap(), expected);
    }
    assert_eq!((ring.claimed(), ring.done()), (3, 0));
    assert_eq!(ring.scan(|_| Query::Done), None);
    assert_eq!(ring.done(), 3);
}

#[test]
fn a_full_ring_is_busy_until_a_scan_finds_a_completion() {
    let ring = MarkerRing::new(2);
    ring.mark(|| {}, ok).unwrap();
    ring.mark(|| {}, ok).unwrap();
    let mut scanned = 0;
    let refused = ring.mark(|| scanned += 1, ok);
    assert_eq!(refused, Err(GpuError::Busy));
    assert_eq!(scanned, 1, "it looked once before it refused");
    ring.scan(|slot| {
        if slot == 1 {
            Query::Done
        } else {
            Query::Pending
        }
    });
    assert_eq!(
        ring.done(),
        1,
        "the walk stops at the first marker still to run"
    );
    assert_eq!(
        ring.mark(|| {}, ok).unwrap(),
        3,
        "marker 1's slot is free again"
    );
}

#[test]
fn a_walk_reports_a_failed_query_and_stops() {
    let ring = MarkerRing::new(4);
    for _ in 0..3 {
        ring.mark(|| {}, ok).unwrap();
    }
    let mut seen = 0;
    let failed = ring.scan(|_| {
        seen += 1;
        if seen == 2 {
            Query::Failed(101)
        } else {
            Query::Done
        }
    });
    assert_eq!((failed, ring.done()), (Some(101), 1));
}

#[test]
fn a_refused_record_skips_its_number_and_the_ring_goes_on() {
    let ring = MarkerRing::new(4);
    ring.mark(|| {}, ok).unwrap();
    let refused = ring.mark(|| {}, |_| Err(GpuError::Invalid("refused".into())));
    assert!(matches!(refused, Err(GpuError::Invalid(_))));
    assert_eq!(ring.mark(|| {}, ok).unwrap(), 3);
    // The skipped number has no event: it is complete once the one before it is.
    let mut queried = Vec::new();
    ring.scan(|slot| {
        queried.push(slot);
        Query::Done
    });
    assert_eq!(queried, [1, 3], "no query for the skipped number 2");
    assert_eq!(ring.done(), 3);
}

#[test]
fn a_pinned_slot_is_refused_before_a_number_is_claimed() {
    let ring = MarkerRing::new(1);
    ring.mark(|| {}, ok).unwrap();
    let pin = ring.pin(1).expect("nothing past marker 1 yet");
    ring.scan(|_| Query::Done);
    // Marker 2 reuses the only slot, which an awaiter holds: refused at the claim, nothing claimed.
    assert!(matches!(ring.reserve(|| {}), Err(GpuError::Busy)));
    assert_eq!(ring.claimed(), 1);
    drop(pin);
    assert_eq!(
        ring.mark(|| {}, ok).unwrap(),
        2,
        "the same number, once the pin dropped"
    );
}

#[test]
fn a_claim_is_recorded_after_the_claims_that_followed_it_and_nothing_is_vouched_for_early() {
    let ring = MarkerRing::new(4);
    let first = ring.reserve(|| {}).unwrap();
    let second = ring.reserve(|| {}).unwrap();
    assert_eq!((first.value(), second.value()), (1, 2));
    second.record(ok).unwrap();
    let mut asked = Vec::new();
    ring.scan(|slot| {
        asked.push(slot);
        Query::Done
    });
    assert!(
        asked.is_empty(),
        "number 1 is not recorded: the scan stops before it"
    );
    assert_eq!(ring.done(), 0);
    first.record(ok).unwrap();
    ring.scan(|_| Query::Done);
    assert_eq!(ring.done(), 2);
}

#[test]
fn a_claim_dropped_before_its_work_is_a_hole_that_completes_without_an_event() {
    let ring = MarkerRing::new(4);
    drop(ring.reserve(|| {}).unwrap());
    assert_eq!(ring.mark(|| {}, ok).unwrap(), 2);
    let mut asked = Vec::new();
    ring.scan(|slot| {
        asked.push(slot);
        Query::Done
    });
    assert_eq!(asked, [2], "no event for the hole");
    assert_eq!(ring.done(), 2);
}

#[test]
fn busy_is_the_claims_alone() {
    let ring = MarkerRing::new(1);
    let claim = ring.reserve(|| {}).unwrap();
    assert_eq!(claim.record(ok), Ok(1), "a claim records");
    assert!(
        matches!(ring.reserve(|| {}), Err(GpuError::Busy)),
        "the next is refused, before any work"
    );
}

#[test]
fn an_awaiter_that_arrives_after_the_claimant_moved_on_skips_the_wait() {
    let ring = MarkerRing::new(2);
    ring.mark(|| {}, ok).unwrap();
    ring.mark(|| {}, ok).unwrap();
    ring.scan(|_| Query::Done);
    // Marker 3 claims marker 1's slot.
    ring.mark(|| {}, ok).unwrap();
    assert!(
        ring.pin(1).is_none(),
        "the slot no longer holds marker 1, which is complete: no wait"
    );
    assert_eq!(
        ring.mark(|| {}, ok).unwrap(),
        4,
        "the refused pin left nothing raised"
    );
}

/// Eight threads make markers on a ring of 16 while another scans: every number is handed out once, each slot is
/// recorded by one thread at a time, and every number completes.
#[test]
#[allow(
    clippy::disallowed_methods,
    reason = "threads stand in for the workers that submit to one lane"
)]
fn many_threads_make_distinct_markers_and_all_complete() {
    use std::sync::atomic::AtomicBool;
    const SLOTS: usize = 16;
    const PER_THREAD: u64 = if cfg!(miri) { 20 } else { 5_000 };
    let ring = MarkerRing::new(SLOTS);
    let in_slot: Vec<AtomicU32> = (0..SLOTS).map(|_| AtomicU32::new(0)).collect();
    let seen: Vec<AtomicU32> = (0..8 * PER_THREAD as usize + 1)
        .map(|_| AtomicU32::new(0))
        .collect();
    let stop = AtomicBool::new(false);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            while !stop.load(Ordering::Acquire) {
                ring.scan(|_| Query::Done);
            }
        });
        let workers: Vec<_> = (0..8)
            .map(|_| {
                scope.spawn(|| {
                    for _ in 0..PER_THREAD {
                        let value = loop {
                            let made = ring.mark(
                                || {
                                    ring.scan(|_| Query::Done);
                                },
                                |slot| {
                                    assert_eq!(
                                        in_slot[slot].fetch_add(1, Ordering::SeqCst),
                                        0,
                                        "two threads record one slot at once"
                                    );
                                    in_slot[slot].fetch_sub(1, Ordering::SeqCst);
                                    Ok(())
                                },
                            );
                            match made {
                                Ok(value) => break value,
                                Err(GpuError::Busy) => {}
                                Err(other) => panic!("{other}"),
                            }
                        };
                        seen[value as usize].fetch_add(1, Ordering::Relaxed);
                    }
                })
            })
            .collect();
        for worker in workers {
            worker.join().unwrap();
        }
        stop.store(true, Ordering::Release);
    });
    ring.scan(|_| Query::Done);
    let made = (1..seen.len())
        .filter(|&v| seen[v].load(Ordering::Relaxed) == 1)
        .count() as u64;
    assert!(
        (1..seen.len()).all(|v| seen[v].load(Ordering::Relaxed) <= 1),
        "a number handed out twice"
    );
    assert_eq!(made, 8 * PER_THREAD, "every call ended in a marker");
    assert_eq!(ring.done(), ring.claimed());
}
