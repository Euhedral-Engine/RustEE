use super::*;
use crate::frames::FrameBox;
use crate::generics::{LatticeReceiver, LatticeSource};
use std::sync::Barrier;
use std::sync::{Arc, Mutex};
use std::thread;

#[test]
fn a_guard_reads_and_writes_the_value() {
    let cell = SourceCell::new(vec![1, 2]);
    {
        let mut guard = cell.enter();
        guard.push(3);
        assert_eq!(guard.len(), 3);
    }
    assert_eq!(*cell.enter(), [1, 2, 3]);
}

#[test]
#[should_panic(expected = "nested entry")]
fn a_nested_enter_panics_in_every_build() {
    let cell = SourceCell::new(0);
    let _first = cell.enter();
    let _second = cell.enter();
}

#[test]
fn a_second_thread_entering_while_one_is_inside_panics_in_every_build() {
    let cell = Arc::new(SourceCell::new(0u32));
    let first = Arc::new(Barrier::new(2));
    let second = Arc::new(Barrier::new(2));
    let holder = {
        let (cell, first, second) = (cell.clone(), first.clone(), second.clone());
        thread::spawn(move || {
            let mut guard = cell.enter();
            *guard += 1;
            first.wait();
            second.wait();
        })
    };
    first.wait();
    let attempt = {
        let cell = cell.clone();
        thread::spawn(move || {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                drop(cell.enter());
            }))
        })
        .join()
        .unwrap()
    };
    let message = attempt.expect_err("the second entry is refused");
    let message = message
        .downcast_ref::<&str>()
        .map(|message| message.to_string())
        .or_else(|| message.downcast_ref::<String>().cloned())
        .unwrap();
    assert!(message.contains("from another thread"), "{message}");
    second.wait();
    holder.join().unwrap();
    let guard = cell.enter();
    assert_eq!(
        *guard, 1,
        "the refused entry left the state alone, and the check does not stick"
    );
}

/// A source whose `request` sits inside its state until the test lets it go.
struct Blocking {
    state: SourceCell<u64>,
    inside: Barrier,
    release: Barrier,
}

impl LatticeSource for Blocking {
    fn add_downstream(self: Arc<Self>, _downstream: Arc<dyn LatticeReceiver>) {}

    fn pull(
        &self,
        _consumer: &mut dyn FnMut(FrameBox),
        _stop: &mut dyn FnMut(&FrameBox) -> bool,
        _demand: u64,
    ) -> u64 {
        0
    }

    fn request(&self, demand: u64) {
        let mut state = self.state.enter();
        *state += demand;
        self.inside.wait();
        self.release.wait();
    }

    fn complete(&self) {}

    fn is_complete(&self) -> bool {
        false
    }
}

#[test]
fn a_direct_request_racing_the_lattice_is_refused_in_every_build() {
    let source = Arc::new(Blocking {
        state: SourceCell::new(0),
        inside: Barrier::new(2),
        release: Barrier::new(2),
    });
    let lattice = {
        let source = source.clone();
        thread::spawn(move || source.request(1))
    };
    source.inside.wait();
    let direct = {
        let source = source.clone();
        thread::spawn(move || {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| source.request(1)))
        })
        .join()
        .unwrap()
    };
    let message = direct.expect_err("a direct request while the lattice is inside panics");
    let message = message
        .downcast_ref::<&str>()
        .map(|message| message.to_string())
        .or_else(|| message.downcast_ref::<String>().cloned())
        .unwrap();
    assert!(message.contains("from another thread"), "{message}");
    source.release.wait();
    lattice.join().unwrap();
}

#[test]
fn entries_in_turn_from_many_threads_are_accepted() {
    let cell = Arc::new(SourceCell::new(0u64));
    let turn = Arc::new(Mutex::new(()));
    let threads: Vec<_> = (0..8)
        .map(|_| {
            let (cell, turn) = (cell.clone(), turn.clone());
            thread::spawn(move || {
                for _ in 0..1000 {
                    let _turn = turn.lock().unwrap();
                    *cell.enter() += 1;
                }
            })
        })
        .collect();
    for thread in threads {
        thread.join().unwrap();
    }
    assert_eq!(*cell.enter(), 8000);
}

#[test]
fn get_mut_and_into_inner_need_no_entry() {
    let mut cell = SourceCell::new(String::from("a"));
    cell.get_mut().push('b');
    assert_eq!(cell.into_inner(), "ab");
}

#[test]
fn try_enter_hands_back_the_refusal_and_the_claim_frees_on_drop() {
    let cell = SourceCell::new(5u32);
    let first = cell.try_enter().expect("free");
    assert!(
        cell.try_enter().is_none(),
        "nested: refused, never two guards"
    );
    drop(first);
    assert_eq!(*cell.try_enter().expect("freed by the drop"), 5);
}

#[test]
fn a_racing_try_enter_never_gives_two_threads_the_state() {
    let cell = Arc::new(SourceCell::new(0u64));
    let threads: Vec<_> = (0..8)
        .map(|_| {
            let cell = cell.clone();
            thread::spawn(move || {
                let mut entered = 0u64;
                for _ in 0..20_000 {
                    if let Some(mut guard) = cell.try_enter() {
                        // A plain read-modify-write: a second guard would lose updates.
                        let v = *guard;
                        *guard = v + 1;
                        entered += 1;
                    }
                }
                entered
            })
        })
        .collect();
    let total: u64 = threads.into_iter().map(|t| t.join().unwrap()).sum();
    assert_eq!(*cell.enter(), total);
}
