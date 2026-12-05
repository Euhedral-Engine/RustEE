use super::*;
use std::sync::atomic::AtomicUsize as Count;

fn stocked(slots: usize, handles: &[usize]) -> HandlePool {
    let pool = HandlePool::new(slots);
    for &h in handles {
        pool.created();
        pool.give(h).unwrap();
    }
    pool
}

#[test]
fn a_handle_is_taken_once_and_given_back_to_a_free_slot() {
    let pool = stocked(2, &[7, 9]);
    let a = pool.take().unwrap();
    let b = pool.take().unwrap();
    assert_eq!(
        {
            let mut v = [a, b];
            v.sort_unstable();
            v
        },
        [7, 9]
    );
    assert_eq!(pool.take(), None, "nothing stocked");
    pool.give(a).unwrap();
    assert_eq!(pool.take(), Some(a));
}

#[test]
fn a_handle_beyond_the_slots_goes_to_the_overflow_list_and_is_drained_with_the_rest() {
    let pool = stocked(2, &[7, 9]);
    pool.created(); // a third handle exists: more than the slots
    assert_eq!(pool.give(11), Err(11), "no slot for it");
    pool.overflow(11);
    pool.created();
    assert_eq!(pool.give(13), Err(13));
    pool.overflow(13);
    let mut all: Vec<usize> = pool.drain().collect();
    all.sort_unstable();
    assert_eq!(all, [7, 9, 11, 13]);
    assert_eq!(pool.drain().count(), 0);
}

#[test]
fn threads_never_hold_one_handle_at_once() {
    let pool = stocked(4, &[1, 2, 3, 4]);
    let in_use: Vec<Count> = (0..5).map(|_| Count::new(0)).collect();
    let (threads, rounds) = if cfg!(miri) { (3, 6) } else { (8, 3_000) };
    std::thread::scope(|scope| {
        for _ in 0..threads {
            let (pool, in_use) = (&pool, &in_use);
            scope.spawn(move || {
                for _ in 0..rounds {
                    if let Some(h) = pool.take() {
                        let users = in_use[h].fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        assert_eq!(users, 0, "two threads hold handle {h}");
                        in_use[h].fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
                        pool.give(h).unwrap();
                    }
                }
            });
        }
    });
}

/// With as many slots as handles and fewer threads than handles, a handle is always stocked and a slot is always empty
/// for a give: a take never misses and a give is never refused, however the scans interleave.
#[test]
fn a_take_never_misses_and_a_give_is_never_refused_while_a_handle_is_stocked_and_the_population_fits()
 {
    let pool = stocked(8, &[1, 2, 3, 4, 5, 6, 7, 8]);
    let (misses, refusals) = (Count::new(0), Count::new(0));
    let rounds = if cfg!(miri) { 20 } else { 3_000_000 };
    std::thread::scope(|scope| {
        for _ in 0..7 {
            let (pool, misses, refusals) = (&pool, &misses, &refusals);
            scope.spawn(move || {
                for _ in 0..rounds {
                    let Some(mut h) = pool.take() else {
                        misses.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        continue;
                    };
                    while let Err(back) = pool.give(h) {
                        refusals.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        h = back;
                    }
                }
            });
        }
    });
    assert_eq!((misses.into_inner(), refusals.into_inner()), (0, 0));
}
