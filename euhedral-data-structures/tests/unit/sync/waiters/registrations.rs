use super::super::Waiters;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn a_nested_wait_that_unwinds_keeps_the_outer_wait_registered() {
    let waiters = Waiters::new();
    let mut outer_checks = 0;
    waiters.park_until(|| {
        outer_checks += 1;
        if outer_checks == 1 {
            return false;
        }
        let mut inner_checks = 0;
        let unwound = catch_unwind(AssertUnwindSafe(|| {
            waiters.park_until(|| {
                inner_checks += 1;
                assert_eq!(inner_checks, 1, "unwind after registering");
                false
            });
        }));
        assert!(unwound.is_err());
        assert_eq!(waiters.threads.lock().entries.len(), 1);
        true
    });
    assert!(waiters.threads.lock().entries.is_empty());
}

#[test]
fn a_wait_that_unwinds_releases_its_registration_and_keeps_the_peer() {
    use std::sync::Arc;
    use std::thread;

    let waiters = Waiters::new();
    let peer = thread::spawn(thread::current)
        .join()
        .expect("get the peer thread");
    let peer_entry = waiters.threads.lock().register(&peer).0;
    let mut checks = 0;
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        waiters.park_until(|| {
            checks += 1;
            if checks == 2 {
                assert_eq!(waiters.threads.lock().entries.len(), 2);
                panic!("the registered wait unwinds");
            }
            false
        });
    }));

    let panic = unwound.expect_err("the registered wait unwinds");
    assert_eq!(
        panic.downcast_ref::<&str>(),
        Some(&"the registered wait unwinds")
    );
    let remaining = waiters.threads.lock();
    assert_eq!(remaining.entries.len(), 1);
    assert!(Arc::ptr_eq(&remaining.entries[0], &peer_entry));
}
