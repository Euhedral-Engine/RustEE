//! Under the model checker, a registration racing a fire, or another registration, never runs a callback twice, never
//! runs a refused one, and never shares the slot.
//!
//! The handshake between a registration and a fire (the registrant sets the callback, lets go of the claim and
//! then reads `fired`; the firer sets `fired` and then claims) needs a store-load barrier across two locations,
//! which loom's model of `SeqCst` (acquire-release) does not give, so a model of it reports a lost callback that
//! the real orderings forbid. `a_registration_racing_a_fire_loses_nothing` runs that handshake on real threads.

use super::*;
use loom::sync::Arc;
use loom::sync::atomic::{AtomicUsize, Ordering as StdOrdering};
use loom::thread;

fn counting(count: &Arc<AtomicUsize>) -> Callback {
    let count = count.clone();
    Box::new(move || {
        count.fetch_add(1, StdOrdering::SeqCst);
    })
}

#[test]
fn loom_a_registration_racing_a_fire_never_runs_its_callback_twice() {
    loom::model(|| {
        let hook = Arc::new(CompletionHook::new());
        let count = Arc::new(AtomicUsize::new(0));
        let registrant = {
            let (hook, count) = (hook.clone(), count.clone());
            thread::spawn(move || hook.register(counting(&count)).is_ok())
        };
        let firer = {
            let hook = hook.clone();
            thread::spawn(move || hook.fire())
        };
        assert!(registrant.join().unwrap(), "no other registration exists");
        assert!(firer.join().unwrap());
        assert!(count.load(StdOrdering::SeqCst) <= 1, "never twice");
    });
}

#[test]
fn loom_two_registrations_racing_each_other_accept_one_and_refuse_the_other() {
    loom::model(|| {
        let hook = Arc::new(CompletionHook::new());
        let counts = [Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0))];
        let registrants: Vec<_> = counts
            .iter()
            .map(|count| {
                let (hook, count) = (hook.clone(), count.clone());
                thread::spawn(move || hook.register(counting(&count)).err())
            })
            .collect();
        let refused: Vec<Option<Callback>> =
            registrants.into_iter().map(|t| t.join().unwrap()).collect();
        assert_eq!(
            refused.iter().filter(|result| result.is_none()).count(),
            1,
            "an unfired hook accepts exactly one of two competing registrations"
        );
        assert!(hook.fire());
        for (count, refused) in counts.iter().zip(refused) {
            match refused {
                None => assert_eq!(count.load(StdOrdering::SeqCst), 1, "accepted: ran once"),
                Some(callback) => {
                    assert_eq!(count.load(StdOrdering::SeqCst), 0, "refused: never ran");
                    callback();
                    assert_eq!(count.load(StdOrdering::SeqCst), 1, "it came back whole");
                }
            }
        }
    });
}
