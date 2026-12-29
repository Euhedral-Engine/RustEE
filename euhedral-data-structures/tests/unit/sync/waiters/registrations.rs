use super::super::Waiters;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn a_nested_wait_that_returns_keeps_the_outer_wait_registered() {
    let waiters = Waiters::new();
    let mut outer_checks = 0;
    waiters.park_until(|| {
        outer_checks += 1;
        if outer_checks == 1 {
            return false;
        }
        let mut inner_checks = 0;
        waiters.park_until(|| {
            inner_checks += 1;
            if inner_checks == 2 {
                assert_eq!(waiters.threads.lock().entries.len(), 1);
            }
            inner_checks == 2
        });
        assert_eq!(waiters.threads.lock().entries.len(), 1);
        true
    });
    assert!(waiters.threads.lock().entries.is_empty());
}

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
fn a_nested_wake_drains_the_list_and_the_outer_wait_registers_again() {
    let waiters = Waiters::new();
    let mut outer_checks = 0;
    waiters.park_until(|| {
        outer_checks += 1;
        match outer_checks {
            1 => false,
            2 => {
                let mut inner_checks = 0;
                waiters.park_until(|| {
                    inner_checks += 1;
                    if inner_checks == 2 {
                        waiters.wake_all();
                        assert!(waiters.threads.lock().entries.is_empty());
                    }
                    if inner_checks == 3 {
                        assert_eq!(waiters.threads.lock().entries.len(), 1);
                    }
                    inner_checks == 3
                });
                false
            }
            _ => {
                assert_eq!(waiters.threads.lock().entries.len(), 1);
                true
            }
        }
    });
    assert!(waiters.threads.lock().entries.is_empty());
}

#[test]
fn a_new_registration_has_its_own_identity_while_an_old_handle_is_live() {
    use super::super::same_live_registration;
    use super::Registrations;
    use std::sync::Arc;
    use std::thread;

    let current = thread::current();
    let mut old_list = Registrations::new();
    let old = old_list.register(&current).0;
    let clone = Arc::clone(&old);
    let mut new_list = Registrations::new();
    let new = new_list.register(&current).0;

    assert_eq!(old.address, clone.address);
    assert_ne!(old.address, new.address);
    assert!(same_live_registration(&old, &clone));
    assert!(!same_live_registration(&old, &new));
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
