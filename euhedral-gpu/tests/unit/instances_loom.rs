use super::*;
use loom::sync::Arc;
use loom::sync::atomic::AtomicUsize;
use loom::thread;

// Two threads take the one instance of a key: at most one gets it.
#[test]
fn loom_one_instance_is_taken_by_one_thread() {
    loom::model(|| {
        let pool = Arc::new(InstancePool::<u32, u32>::new(2));
        pool.reserve(5).unwrap().fill(5, 0);
        let taken = Arc::new(AtomicUsize::new(0));
        let worker = {
            let (pool, taken) = (pool.clone(), taken.clone());
            thread::spawn(move || {
                if let Some(mut lease) = pool.take(&5, 5) {
                    taken.fetch_add(1, loom::sync::atomic::Ordering::SeqCst);
                    *lease.get() += 1;
                }
            })
        };
        if let Some(mut lease) = pool.take(&5, 5) {
            taken.fetch_add(1, loom::sync::atomic::Ordering::SeqCst);
            *lease.get() += 1;
        }
        worker.join().unwrap();
        // Whoever took it gave it back: it is takeable again, and the count shows its users in turn.
        let mut again = pool.take(&5, 5).expect("the instance is back");
        assert_eq!(
            *again.get() as usize,
            taken.load(loom::sync::atomic::Ordering::SeqCst)
        );
    });
}

// The instance is used by one thread and given back (the lease drops): the next taker, whichever thread it is, sees
// what the first user wrote, and never sees the instance before.
#[test]
fn loom_a_given_back_instance_hands_over_its_contents() {
    loom::model(|| {
        let pool = Arc::new(InstancePool::<u32, u32>::new(2));
        pool.reserve(7).unwrap().fill(7, 0);
        let user = {
            let pool = pool.clone();
            thread::spawn(move || {
                let Some(mut lease) = pool.take(&7, 7) else {
                    return;
                };
                *lease.get() = 42;
            })
        };
        // Either the instance is in use, or it is back with the first user's write.
        if let Some(mut again) = pool.take(&7, 7) {
            let seen = *again.get();
            assert!(seen == 0 || seen == 42);
        }
        user.join().unwrap();
        assert!(matches!(
            *pool.take(&7, 7).expect("given back").get(),
            0 | 42
        ));
    });
}

// A thread that finds the key's instance taken reserves a slot of its own and fills it: the two instances are
// different slots, and the table never loses one.
#[test]
fn loom_a_thread_that_finds_the_instance_in_use_records_another() {
    loom::model(|| {
        let pool = Arc::new(InstancePool::<u32, u32>::new(2));
        pool.reserve(9).unwrap().fill(9, 1);
        let worker = {
            let pool = pool.clone();
            thread::spawn(move || {
                if pool.take(&9, 9).is_none()
                    && let Some(slot) = pool.reserve(9)
                {
                    slot.fill(9, 2);
                }
            })
        };
        let mine = pool.take(&9, 9);
        drop(mine);
        worker.join().unwrap();
        assert!(pool.len() >= 1 && pool.len() <= 2);
        assert!(
            pool.take(&9, 9).is_some(),
            "an instance of the key is there"
        );
    });
}

// Concurrent take+discard and reserve (evicting FREE or claiming EMPTY) + fill keep `live` exact and never exceed
// capacity or underflow.
#[test]
fn loom_eviction_and_discard_keep_live_exact() {
    loom::model(|| {
        let pool = Arc::new(InstancePool::<u32, u32>::new(1));
        pool.reserve(1).unwrap().fill(1, 10);
        let worker = {
            let pool = pool.clone();
            thread::spawn(move || {
                if let Some(lease) = pool.take(&1, 1) {
                    lease.discard();
                }
                assert!(pool.len() <= 1);
            })
        };
        let filled = if let Some(res) = pool.reserve(2) {
            res.fill(2, 20);
            true
        } else {
            false
        };
        worker.join().unwrap();
        assert_eq!(pool.len(), usize::from(filled));
        assert!(!pool.contains(1));
        assert_eq!(pool.contains(2), filled);
        if filled {
            pool.take(&2, 2).expect("filled key is free").discard();
            assert_eq!(pool.len(), 0);
        } else {
            pool.reserve(3)
                .expect("discarded slot is reusable")
                .fill(3, 30);
            assert_eq!(pool.len(), 1);
        }
    });
}

// Evicting a FREE slot and dropping the Reservation unfilled (`FREE -> RECORDING -> EMPTY`) racing with another
// thread's reserve+fill keeps `live` within `0..=capacity` and exact after join.
#[test]
fn loom_unfilled_eviction_drop_and_reclaim_keep_live_exact() {
    loom::model(|| {
        let pool = Arc::new(InstancePool::<u32, u32>::new(1));
        pool.reserve(1).unwrap().fill(1, 10);
        let worker = {
            let pool = pool.clone();
            thread::spawn(move || {
                let res = pool.reserve(2);
                let reserved = res.is_some();
                drop(res);
                assert!(pool.len() <= 1);
                reserved
            })
        };
        let filled = if let Some(res) = pool.reserve(3) {
            res.fill(3, 30);
            true
        } else {
            false
        };
        let worker_reserved = worker.join().unwrap();
        assert!(filled || worker_reserved);
        assert!(!pool.contains(1));
        let has_3 = pool.contains(3);
        assert_eq!(pool.len(), usize::from(has_3));
        if !filled {
            assert!(!has_3);
            assert!(worker_reserved);
        }
        if !worker_reserved {
            assert!(has_3);
            assert!(filled);
        }
        if has_3 {
            pool.take(&3, 3).expect("key 3 is free").discard();
            assert_eq!(pool.len(), 0);
        } else {
            pool.reserve(4).expect("empty slot is reusable").fill(4, 40);
            assert_eq!(pool.len(), 1);
        }
    });
}
