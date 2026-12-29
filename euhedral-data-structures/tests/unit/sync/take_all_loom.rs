//! Under the model checker, two pushes racing a seal account for every node once.

use super::*;
use loom::sync::Arc;
use loom::thread;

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

fn node(id: usize) -> Box<Node> {
    Box::new(Node {
        link: Link::new(),
        id,
    })
}

#[test]
fn loom_two_pushes_and_a_seal_account_for_every_node_once() {
    loom::model(|| {
        let stack = Arc::new(TakeAllStack::<Node>::new());
        let nodes = Arc::new([node(0), node(1)]);
        let pushers = [0, 1].map(|id| {
            let (stack, nodes) = (stack.clone(), nodes.clone());
            thread::spawn(move || {
                // SAFETY: the node lives in `nodes`, which outlives the thread, and is pushed once.
                unsafe { stack.push(NonNull::from(&*nodes[id])) }
            })
        });

        let mut taken = [false; 2];
        for node in stack.seal(Sealed::Delivered) {
            // SAFETY: the node is valid.
            let id = unsafe { node.as_ref().id };
            assert!(id < nodes.len(), "unknown node {id}");
            assert_eq!(node, NonNull::from(&*nodes[id]));
            assert!(!taken[id], "node {id} was taken twice");
            taken[id] = true;
        }
        for (id, pusher) in pushers.into_iter().enumerate() {
            let expected = if taken[id] {
                Ok(())
            } else {
                Err(Sealed::Delivered)
            };
            assert_eq!(
                pusher.join().unwrap(),
                expected,
                "push outcome for node {id}"
            );
        }
    });
}
