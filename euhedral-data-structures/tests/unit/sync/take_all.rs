//! The take-all stack takes every pushed node exactly once, newest first, and refuses a push once sealed.

use super::*;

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
