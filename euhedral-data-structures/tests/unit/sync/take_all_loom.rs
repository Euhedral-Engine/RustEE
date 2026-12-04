//! Under the model checker, two pushes racing a seal account for every node once.

use super::*;
use loom::sync::Arc;
use loom::sync::atomic::AtomicUsize;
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
        let refused = Arc::new(AtomicUsize::new(0));
        let pushers: Vec<_> = (0..2)
            .map(|i| {
                let (stack, nodes, refused) = (stack.clone(), nodes.clone(), refused.clone());
                thread::spawn(move || {
                    // SAFETY: the node lives in `nodes`, which outlives the thread, and is pushed once.
                    if unsafe { stack.push(NonNull::from(&*nodes[i])) }.is_err() {
                        refused.fetch_add(1, loom::sync::atomic::Ordering::SeqCst);
                    }
                })
            })
            .collect();
        let mut taken = 0;
        let mut ids = 0;
        for n in stack.seal(Sealed::Delivered) {
            taken += 1;
            // SAFETY: the node is valid.
            ids += 1 << unsafe { n.as_ref().id };
        }
        for pusher in pushers {
            pusher.join().unwrap();
        }
        assert_eq!(
            taken + refused.load(loom::sync::atomic::Ordering::SeqCst),
            2
        );
        assert!(ids <= 3);
    });
}
