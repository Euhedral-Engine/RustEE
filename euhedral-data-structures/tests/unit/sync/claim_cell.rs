use super::*;
use std::sync::atomic::{AtomicBool as StdAtomicBool, AtomicUsize, Ordering as StdOrdering};
use std::sync::{Arc, Barrier};
use std::thread;

#[cfg(not(miri))]
const ATTEMPTS: usize = 10_000;
#[cfg(miri)]
const ATTEMPTS: usize = 50;

#[test]
fn a_second_claim_fails_while_the_first_is_held() {
    let cell = ClaimCell::new(1u32);
    let first = cell.try_claim().expect("free");
    assert!(cell.is_claimed());
    assert!(
        cell.try_claim().is_none(),
        "nested: refused, never two guards"
    );
    let elsewhere = thread::scope(|scope| scope.spawn(|| cell.try_claim().is_none()).join());
    assert!(elsewhere.unwrap(), "another thread is refused too");
    assert_eq!(*first, 1);
}

#[test]
fn a_released_claim_can_be_taken_again() {
    let cell = ClaimCell::new(String::from("a"));
    let mut guard = cell.try_claim().expect("free");
    guard.push('b');
    drop(guard);
    assert!(!cell.is_claimed());
    let mut guard = cell.try_claim().expect("freed by the drop");
    assert_eq!(*guard, "ab");
    guard.push('c');
    guard.release_seq_cst();
    assert!(!cell.is_claimed());
    assert_eq!(*cell.try_claim().expect("freed by release_seq_cst"), "abc");
}

#[test]
fn claims_from_8_threads_never_overlap() {
    let cell = Arc::new(ClaimCell::new(()));
    let inside = Arc::new(StdAtomicBool::new(false));
    let claimed = Arc::new(AtomicUsize::new(0));
    let threads: Vec<_> = (0..8)
        .map(|_| {
            let (cell, inside, claimed) = (cell.clone(), inside.clone(), claimed.clone());
            thread::spawn(move || {
                for _ in 0..ATTEMPTS {
                    if let Some(guard) = cell.try_claim() {
                        assert!(!inside.swap(true, StdOrdering::SeqCst), "two holders");
                        claimed.fetch_add(1, StdOrdering::Relaxed);
                        inside.store(false, StdOrdering::SeqCst);
                        drop(guard);
                    }
                }
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
    assert!(claimed.load(StdOrdering::Relaxed) > 0);
}

#[test]
fn writes_under_one_claim_are_seen_by_the_next() {
    let cell = Arc::new(ClaimCell::new(0u64));
    let barrier = Arc::new(Barrier::new(4));
    let each = ATTEMPTS / 10;
    let threads: Vec<_> = (0..4)
        .map(|id| {
            let (cell, barrier) = (cell.clone(), barrier.clone());
            thread::spawn(move || {
                barrier.wait();
                let mut done = 0;
                while done < each {
                    if let Some(mut guard) = cell.try_claim() {
                        // A plain read-modify-write: a lost handoff loses an update.
                        let seen = *guard;
                        *guard = seen + 1;
                        done += 1;
                        if id % 2 == 0 {
                            guard.release_seq_cst();
                        }
                    }
                }
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
    assert_eq!(*cell.try_claim().unwrap(), 4 * each as u64);
}

#[test]
fn get_mut_and_into_inner_need_no_claim() {
    let mut cell = ClaimCell::new(String::from("a"));
    cell.get_mut().push('b');
    assert_eq!(cell.into_inner(), "ab");
    assert_eq!(*ClaimCell::<u8>::default().try_claim().unwrap(), 0);
    assert_eq!(
        format!("{:?}", ClaimCell::new(0)),
        "ClaimCell { claimed: false, .. }"
    );
}

/// The loser of a claim is told so, and the holder's release is what the loser's wakeup meets: a
/// "pending" flag set before a failed claim is read by the holder after `release_seq_cst`.
#[test]
fn a_wakeup_set_before_a_failed_claim_is_seen_after_the_holders_release() {
    let rounds = ATTEMPTS / 10;
    for _ in 0..rounds {
        let cell = Arc::new(ClaimCell::new(()));
        let pending = Arc::new(StdAtomicBool::new(false));
        let served = Arc::new(AtomicUsize::new(0));
        let barrier = Arc::new(Barrier::new(2));
        let requester = {
            let (cell, pending, served, barrier) = (
                cell.clone(),
                pending.clone(),
                served.clone(),
                barrier.clone(),
            );
            thread::spawn(move || {
                barrier.wait();
                pending.store(true, StdOrdering::SeqCst);
                if let Some(guard) = cell.try_claim() {
                    if pending.swap(false, StdOrdering::SeqCst) {
                        served.fetch_add(1, StdOrdering::SeqCst);
                    }
                    guard.release_seq_cst();
                    // The holder side of the same protocol.
                    while pending.load(StdOrdering::SeqCst) {
                        let Some(guard) = cell.try_claim() else {
                            return;
                        };
                        if pending.swap(false, StdOrdering::SeqCst) {
                            served.fetch_add(1, StdOrdering::SeqCst);
                        }
                        guard.release_seq_cst();
                    }
                }
            })
        };
        let holder = {
            let (cell, pending, served, barrier) = (
                cell.clone(),
                pending.clone(),
                served.clone(),
                barrier.clone(),
            );
            thread::spawn(move || {
                barrier.wait();
                if let Some(guard) = cell.try_claim() {
                    guard.release_seq_cst();
                    while pending.load(StdOrdering::SeqCst) {
                        let Some(guard) = cell.try_claim() else {
                            return;
                        };
                        if pending.swap(false, StdOrdering::SeqCst) {
                            served.fetch_add(1, StdOrdering::SeqCst);
                        }
                        guard.release_seq_cst();
                    }
                }
            })
        };
        requester.join().unwrap();
        holder.join().unwrap();
        assert_eq!(served.load(StdOrdering::SeqCst), 1, "the wakeup was lost");
    }
}

#[test]
fn a_moved_guard_hands_off_its_writes_when_released() {
    let cell = ClaimCell::new(String::from("claimed"));
    let mut guard = cell.try_claim().expect("free");
    guard.push_str(" here");
    thread::scope(|scope| {
        scope
            .spawn(move || {
                assert_eq!(*guard, "claimed here");
                guard.push_str(" and released there");
                guard.release_seq_cst();
            })
            .join()
            .unwrap();
    });
    assert_eq!(
        *cell.try_claim().expect("released"),
        "claimed here and released there"
    );
}

#[test]
fn dropping_a_moved_guard_hands_its_payload_to_the_next_claim() {
    let cell = ClaimCell::new(String::from("first"));
    let guard = cell.try_claim().expect("first claim");
    thread::scope(|scope| {
        scope
            .spawn(move || {
                let mut guard = guard;
                guard.push_str(" then moved");
                drop(guard);
            })
            .join()
            .unwrap();
    });
    let mut next = cell.try_claim().expect("released by the moved guard");
    assert_eq!(*next, "first then moved");
    next.push_str(" then reclaimed");
    drop(next);
    assert_eq!(cell.into_inner(), "first then moved then reclaimed");
}
