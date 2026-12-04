//! The take-all stack takes every pushed node exactly once, newest first, and refuses a push once sealed.

use super::*;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering as StdOrdering};

struct Node {
    link: Link<Node>,
    id: usize,
}

// SAFETY: the link is the node's own, used by the stack alone.
unsafe impl Linked for Node {
    fn link(&self) -> &Link<Node> {
        &self.link
    }
}

fn nodes(count: usize) -> Vec<Node> {
    (0..count)
        .map(|id| Node {
            link: Link::new(),
            id,
        })
        .collect()
}

fn at(node: &Node) -> NonNull<Node> {
    NonNull::from(node)
}

#[test]
fn a_seal_takes_the_nodes_newest_first_and_later_pushes_are_refused() {
    let stack = TakeAllStack::new();
    let nodes = nodes(3);
    for node in &nodes {
        // SAFETY: the nodes outlive the stack's use and are pushed once.
        let pushed = unsafe { stack.push(at(node)) };
        assert_eq!(pushed, Ok(()));
    }
    assert_eq!(stack.sealed(), None);
    let taken: Vec<usize> = stack
        .seal(Sealed::Delivered)
        // SAFETY: the node is valid.
        .map(|node| unsafe { node.as_ref().id })
        .collect();
    assert_eq!(taken, [2, 1, 0]);
    assert_eq!(stack.sealed(), Some(Sealed::Delivered));
    let late = Box::new(Node {
        link: Link::new(),
        id: 9,
    });
    // SAFETY: the box is valid.
    let refused = unsafe { stack.push(at(&late)) };
    assert_eq!(
        refused,
        Err(Sealed::Delivered),
        "a push after the seal learns why"
    );
    assert_eq!(
        stack.seal(Sealed::Abandoned).count(),
        0,
        "the first seal stands"
    );
    assert_eq!(stack.sealed(), Some(Sealed::Delivered));
    // SAFETY: the seal took its nodes and nothing else uses the stack.
    unsafe { stack.reopen() };
    assert_eq!(stack.sealed(), None);
    // SAFETY: the box is valid and in no stack.
    let pushed = unsafe { stack.push(at(&late)) };
    assert_eq!(pushed, Ok(()));
    assert_eq!(stack.seal(Sealed::Abandoned).count(), 1);
}

/// Eight pushers against one seal: every node is taken or refused, exactly once.
#[test]
#[allow(clippy::disallowed_methods)] // The test's own pushers.
fn pushes_racing_a_seal_are_either_taken_or_handed_back() {
    let rounds = if cfg!(miri) { 2 } else { 200 };
    let per_thread = if cfg!(miri) { 4 } else { 50 };
    for _ in 0..rounds {
        let stack = Arc::new(TakeAllStack::<Node>::new());
        let all = Arc::new(nodes(8 * per_thread));
        let refused = Arc::new(AtomicUsize::new(0));
        let pushers: Vec<_> = (0..8)
            .map(|t| {
                let (stack, all, refused) = (stack.clone(), all.clone(), refused.clone());
                std::thread::spawn(move || {
                    for i in 0..per_thread {
                        let node = &all[t * per_thread + i];
                        // SAFETY: the node lives in `all`, which outlives the threads, and is pushed once.
                        if unsafe { stack.push(at(node)) }.is_err() {
                            refused.fetch_add(1, StdOrdering::Relaxed);
                        }
                    }
                })
            })
            .collect();
        let mut seen = vec![0u8; all.len()];
        let mut taken = 0;
        for node in stack.seal(Sealed::Delivered) {
            // SAFETY: the node is valid.
            seen[unsafe { node.as_ref().id }] += 1;
            taken += 1;
        }
        for pusher in pushers {
            pusher.join().unwrap();
        }
        assert_eq!(taken + refused.load(StdOrdering::Relaxed), all.len());
        assert!(seen.iter().all(|&n| n <= 1), "no node is taken twice");
    }
}
