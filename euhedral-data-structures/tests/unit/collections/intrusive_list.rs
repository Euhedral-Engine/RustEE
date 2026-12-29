use super::*;
use crate::collections::Slab;

struct Node {
    primary: ListLink,
}

impl Node {
    fn new() -> Self {
        Self {
            primary: ListLink::new(),
        }
    }
}

#[test]
fn iteration_stops_at_a_detached_link_in_another_store() {
    let mut original = vec![Node::new(), Node::new()];
    let other = vec![Node::new(), Node::new()];
    let mut list = ListHead::new();
    assert!(list.push_back(&mut original, 0, |node| &mut node.primary));
    assert!(list.push_back(&mut original, 1, |node| &mut node.primary));

    let mut forward = list.iter(&other, |node| &node.primary);
    let mut reverse = list.iter(&other, |node| &node.primary).rev();
    assert_eq!(forward.next(), Some(0));
    assert_eq!(forward.next(), None);
    assert_eq!(reverse.next(), Some(1));
    assert_eq!(reverse.next(), None);
}

#[test]
fn push_pop_unlink_and_double_ended_iter_over_slab() {
    let mut slab = Slab::with_capacity(8);
    let a = slab.insert(Node::new()).ok().expect("reserved slot");
    let b = slab.insert(Node::new()).ok().expect("reserved slot");
    let c = slab.insert(Node::new()).ok().expect("reserved slot");
    let d = slab.insert(Node::new()).ok().expect("reserved slot");

    let mut list = ListHead::new();
    assert!(list.is_empty());
    assert_eq!(list.front(), None);
    assert_eq!(list.back(), None);

    assert!(list.push_back(&mut slab, b, |n| &mut n.primary));
    assert!(list.push_front(&mut slab, a, |n| &mut n.primary));
    assert!(list.push_back(&mut slab, c, |n| &mut n.primary));
    assert!(list.push_back(&mut slab, d, |n| &mut n.primary));
    assert_eq!(list.len(), 4);
    assert_eq!(list.front(), Some(a));
    assert_eq!(list.back(), Some(d));

    let forward: Vec<usize> = list.iter(&slab, |n| &n.primary).collect();
    let reverse: Vec<usize> = list.iter(&slab, |n| &n.primary).rev().collect();
    assert_eq!(forward, vec![a, b, c, d]);
    assert_eq!(reverse, vec![d, c, b, a]);

    // Interleaved double-ended iteration.
    let mut it = list.iter(&slab, |n| &n.primary);
    assert_eq!(it.size_hint(), (0, Some(4)));
    assert_eq!(it.next(), Some(a));
    assert_eq!(it.next_back(), Some(d));
    assert_eq!(it.next(), Some(b));
    assert_eq!(it.next_back(), Some(c));
    assert_eq!(it.next(), None);
    assert_eq!(it.next_back(), None);

    // Unlink middle, pop back, pop front.
    assert!(list.unlink(&mut slab, b, |n| &mut n.primary));
    assert!(!slab.get(b).unwrap().primary.is_linked());
    assert_eq!(list.pop_back(&mut slab, |n| &mut n.primary), Some(d));
    assert_eq!(list.pop_front(&mut slab, |n| &mut n.primary), Some(a));
    assert_eq!(list.front(), Some(c));
    assert_eq!(list.back(), Some(c));
    assert_eq!(list.pop_front(&mut slab, |n| &mut n.primary), Some(c));
    assert!(list.is_empty());
    assert_eq!(list.pop_front(&mut slab, |n| &mut n.primary), None);
    assert_eq!(list.pop_back(&mut slab, |n| &mut n.primary), None);
}
