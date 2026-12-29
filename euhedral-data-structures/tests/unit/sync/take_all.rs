//! The take-all stack takes every pushed node exactly once, newest first, and refuses a push once sealed.

use super::*;
use std::sync::Arc;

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
        let pushers: Vec<_> = (0..8)
            .map(|thread| {
                let (stack, all) = (stack.clone(), all.clone());
                std::thread::spawn(move || {
                    let start = thread * per_thread;
                    all[start..start + per_thread]
                        .iter()
                        // SAFETY: each node in `all` outlives the threads and is pushed once.
                        .map(|node| unsafe { stack.push(at(node)) })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        let mut taken = vec![false; all.len()];
        for node in stack.seal(Sealed::Delivered) {
            // SAFETY: the node is valid.
            let id = unsafe { node.as_ref().id };
            assert!(id < all.len(), "unknown node {id}");
            assert_eq!(node, at(&all[id]));
            assert!(!taken[id], "node {id} was taken twice");
            taken[id] = true;
        }
        for (thread, pusher) in pushers.into_iter().enumerate() {
            for (offset, result) in pusher.join().unwrap().into_iter().enumerate() {
                let id = thread * per_thread + offset;
                let expected = if taken[id] {
                    Ok(())
                } else {
                    Err(Sealed::Delivered)
                };
                assert_eq!(result, expected, "push outcome for node {id}");
            }
        }
    }
}
