use super::*;

struct Node {
    primary: ListLink,
    secondary: ListLink,
}

impl Node {
    fn new() -> Self {
        Self {
            primary: ListLink::new(),
            secondary: ListLink::new(),
        }
    }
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

#[test]
fn move_to_back_and_move_to_front_support_lru_order() {
    let mut slab = Slab::with_capacity(4);
    let a = slab.insert(Node::new()).ok().expect("reserved slot");
    let b = slab.insert(Node::new()).ok().expect("reserved slot");
    let c = slab.insert(Node::new()).ok().expect("reserved slot");

    let mut lru = ListHead::new();
    assert!(lru.push_back(&mut slab, a, |n| &mut n.primary));
    assert!(lru.push_back(&mut slab, b, |n| &mut n.primary));
    assert!(lru.push_back(&mut slab, c, |n| &mut n.primary));

    // Moving already-at-back is a no-op returning true.
    assert!(lru.move_to_back(&mut slab, c, |n| &mut n.primary));
    assert_eq!(
        lru.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a, b, c]
    );

    // Move head to back.
    assert!(lru.move_to_back(&mut slab, a, |n| &mut n.primary));
    assert_eq!(
        lru.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![b, c, a]
    );

    // Move tail to front.
    assert!(lru.move_to_front(&mut slab, a, |n| &mut n.primary));
    assert_eq!(
        lru.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a, b, c]
    );

    // Moving an unlinked node returns false without corrupting the list.
    let d = slab.insert(Node::new()).ok().expect("reserved slot");
    assert!(!lru.move_to_back(&mut slab, d, |n| &mut n.primary));
    assert!(!lru.move_to_front(&mut slab, d, |n| &mut n.primary));
    assert_eq!(
        lru.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a, b, c]
    );
}

#[test]
fn guards_refuse_double_push_vacant_slots_and_cross_list_boundary_unlinks() {
    let mut slab = Slab::with_capacity(4);
    let a = slab.insert(Node::new()).ok().expect("reserved slot");
    let b = slab.insert(Node::new()).ok().expect("reserved slot");
    let vacant = slab.insert(Node::new()).ok().expect("reserved slot");
    slab.remove(vacant);

    let mut list_a = ListHead::new();
    let mut list_b = ListHead::new();

    // Out of bounds, vacant, and sentinel slots are refused.
    assert!(!list_a.push_back(&mut slab, vacant, |n| &mut n.primary));
    assert!(!list_a.push_back(&mut slab, 99, |n| &mut n.primary));
    assert!(!list_a.push_front(&mut slab, usize::MAX, |n| &mut n.primary));
    assert!(!list_a.push_back(&mut slab, usize::MAX - 1, |n| &mut n.primary));

    // Double push is refused without corrupting pointers.
    assert!(list_a.push_back(&mut slab, a, |n| &mut n.primary));
    assert!(!list_a.push_back(&mut slab, a, |n| &mut n.primary));
    assert!(!list_a.push_front(&mut slab, a, |n| &mut n.primary));
    assert!(!list_b.push_back(&mut slab, a, |n| &mut n.primary));
    assert_eq!(list_a.len(), 1);
    assert!(list_b.is_empty());

    // Unlinking an unlinked node returns false.
    assert!(!list_a.unlink(&mut slab, b, |n| &mut n.primary));

    // Cross-list unlink of a head/tail node is refused without corrupting either list.
    assert!(list_b.push_back(&mut slab, b, |n| &mut n.primary));
    assert!(!list_b.unlink(&mut slab, a, |n| &mut n.primary));
    assert!(!list_a.unlink(&mut slab, b, |n| &mut n.primary));
    assert_eq!(
        list_a.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a]
    );
    assert_eq!(
        list_b.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![b]
    );
}

#[test]
fn multiple_independent_links_and_append_work_over_vec_and_slice() {
    let mut nodes = vec![Node::new(), Node::new(), Node::new(), Node::new()];
    let mut list1 = ListHead::new();
    let mut list2 = ListHead::new();
    let mut secondary = ListHead::new();

    assert!(list1.push_back(&mut nodes, 0, |n| &mut n.primary));
    assert!(list1.push_back(&mut nodes, 1, |n| &mut n.primary));
    assert!(list2.push_back(&mut nodes, 2, |n| &mut n.primary));
    assert!(list2.push_back(&mut nodes, 3, |n| &mut n.primary));

    // Same nodes simultaneously in a second orthogonal list.
    assert!(secondary.push_front(nodes.as_mut_slice(), 0, |n| &mut n.secondary));
    assert!(secondary.push_front(nodes.as_mut_slice(), 3, |n| &mut n.secondary));

    assert!(list1.append(&mut list2, &mut nodes, |n| &mut n.primary));
    assert!(list2.is_empty());
    assert_eq!(
        list1.iter(&nodes, |n| &n.primary).collect::<Vec<_>>(),
        vec![0, 1, 2, 3]
    );
    assert_eq!(
        secondary
            .iter(nodes.as_slice(), |n| &n.secondary)
            .collect::<Vec<_>>(),
        vec![3, 0]
    );

    assert!(list1.clear(&mut nodes, |n| &mut n.primary));
    assert!(list1.is_empty());
    for node in &nodes {
        assert!(!node.primary.is_linked());
    }
    assert_eq!(secondary.len(), 2);
}

#[test]
fn cross_list_interior_unlink_and_moves_are_refused_without_mutation() {
    let mut slab = Slab::with_capacity(8);
    let a0 = slab.insert(Node::new()).ok().expect("reserved slot");
    let a1 = slab.insert(Node::new()).ok().expect("reserved slot");
    let a2 = slab.insert(Node::new()).ok().expect("reserved slot");
    let b0 = slab.insert(Node::new()).ok().expect("reserved slot");
    let b1 = slab.insert(Node::new()).ok().expect("reserved slot");
    let b2 = slab.insert(Node::new()).ok().expect("reserved slot");

    let mut list_a = ListHead::new();
    let mut list_b = ListHead::new();
    for slot in [a0, a1, a2] {
        assert!(list_a.push_back(&mut slab, slot, |n| &mut n.primary));
    }
    for slot in [b0, b1, b2] {
        assert!(list_b.push_back(&mut slab, slot, |n| &mut n.primary));
    }

    assert!(!list_b.unlink(&mut slab, a1, |n| &mut n.primary));
    assert!(!list_b.move_to_back(&mut slab, a1, |n| &mut n.primary));
    assert!(!list_b.move_to_front(&mut slab, a1, |n| &mut n.primary));

    assert_eq!(list_a.len(), 3);
    assert_eq!(list_b.len(), 3);
    assert_eq!(
        list_a.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a0, a1, a2]
    );
    assert_eq!(
        list_a.iter(&slab, |n| &n.primary).rev().collect::<Vec<_>>(),
        vec![a2, a1, a0]
    );
    assert_eq!(
        list_b.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![b0, b1, b2]
    );
    assert_eq!(
        list_b.iter(&slab, |n| &n.primary).rev().collect::<Vec<_>>(),
        vec![b2, b1, b0]
    );
    assert!(slab.get(a1).unwrap().primary.is_linked());
    assert_eq!(slab.get(a1).unwrap().primary.prev(), Some(a0));
    assert_eq!(slab.get(a1).unwrap().primary.next(), Some(a2));

    // Even when a separate store holds a linked node at the same slot index as head/tail,
    // move_to_front / move_to_back must verify list ownership.
    let mut other_slab = Slab::with_capacity(2);
    let o0 = other_slab.insert(Node::new()).ok().expect("reserved slot");
    let mut list_c = ListHead::new();
    assert!(list_c.push_back(&mut other_slab, o0, |n| &mut n.primary));
    assert_eq!(o0, a0);
    assert!(!list_a.move_to_front(&mut other_slab, o0, |n| &mut n.primary));
    assert!(!list_c.move_to_back(&mut slab, a0, |n| &mut n.primary));

    // Real owner can still unlink `a1`.
    assert!(list_a.unlink(&mut slab, a1, |n| &mut n.primary));
    assert!(!slab.get(a1).unwrap().primary.is_linked());
    assert_eq!(
        list_a.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a0, a2]
    );
}

#[test]
fn append_transfers_ownership_for_empty_and_non_empty_targets() {
    let mut slab = Slab::with_capacity(12);
    let a0 = slab.insert(Node::new()).ok().expect("reserved slot");
    let a1 = slab.insert(Node::new()).ok().expect("reserved slot");
    let a2 = slab.insert(Node::new()).ok().expect("reserved slot");
    let b0 = slab.insert(Node::new()).ok().expect("reserved slot");
    let b1 = slab.insert(Node::new()).ok().expect("reserved slot");
    let b2 = slab.insert(Node::new()).ok().expect("reserved slot");
    let c0 = slab.insert(Node::new()).ok().expect("reserved slot");
    let c1 = slab.insert(Node::new()).ok().expect("reserved slot");
    let c2 = slab.insert(Node::new()).ok().expect("reserved slot");

    // Append non-empty `src` into empty `dst` (O(1) ownership transfer).
    let mut dst = ListHead::new();
    let mut src = ListHead::new();
    for slot in [a0, a1, a2] {
        assert!(src.push_back(&mut slab, slot, |n| &mut n.primary));
    }
    assert!(dst.append(&mut src, &mut slab, |n| &mut n.primary));
    assert!(src.is_empty());
    assert_eq!(
        dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a0, a1, a2]
    );

    // Reusing `src` assigns a fresh identity; `src` must not be able to unlink `dst`'s nodes.
    for slot in [b0, b1, b2] {
        assert!(src.push_back(&mut slab, slot, |n| &mut n.primary));
    }
    assert!(!src.unlink(&mut slab, a1, |n| &mut n.primary));
    assert!(!dst.unlink(&mut slab, b1, |n| &mut n.primary));

    // Append non-empty `src` onto non-empty `dst` (relabels `src` nodes to `dst`'s identity).
    assert!(dst.append(&mut src, &mut slab, |n| &mut n.primary));
    assert!(src.is_empty());
    assert_eq!(
        dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a0, a1, a2, b0, b1, b2]
    );

    // Old source cannot touch appended interior nodes even after receiving new nodes.
    for slot in [c0, c1, c2] {
        assert!(src.push_back(&mut slab, slot, |n| &mut n.primary));
    }
    assert!(!src.unlink(&mut slab, b1, |n| &mut n.primary));
    assert!(!src.move_to_back(&mut slab, b1, |n| &mut n.primary));

    // Destination owns both original and appended interior nodes.
    assert!(dst.move_to_front(&mut slab, b1, |n| &mut n.primary));
    assert!(dst.unlink(&mut slab, a1, |n| &mut n.primary));
    assert!(dst.unlink(&mut slab, b1, |n| &mut n.primary));
    assert_eq!(
        dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a0, a2, b0, b2]
    );

    // Appending an empty list is a no-op.
    let mut empty = ListHead::new();
    assert!(dst.append(&mut empty, &mut slab, |n| &mut n.primary));
    assert_eq!(
        dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![a0, a2, b0, b2]
    );
}

#[test]
fn append_refuses_a_vacant_slot_without_relabeling_either_chain() {
    let mut slab = Slab::with_capacity(8);
    let d0 = slab.insert(Node::new()).ok().expect("reserved slot");
    let d1 = slab.insert(Node::new()).ok().expect("reserved slot");
    let o0 = slab.insert(Node::new()).ok().expect("reserved slot");
    let o1 = slab.insert(Node::new()).ok().expect("reserved slot");
    let o2 = slab.insert(Node::new()).ok().expect("reserved slot");

    let mut dst = ListHead::new();
    let mut other = ListHead::new();
    assert!(dst.push_back(&mut slab, d0, |n| &mut n.primary));
    assert!(dst.push_back(&mut slab, d1, |n| &mut n.primary));
    assert!(other.push_back(&mut slab, o0, |n| &mut n.primary));
    assert!(other.push_back(&mut slab, o1, |n| &mut n.primary));
    assert!(other.push_back(&mut slab, o2, |n| &mut n.primary));

    // Corrupt storage by removing `other`'s middle node while still linked.
    assert!(slab.remove(o1).is_some());

    assert!(!dst.append(&mut other, &mut slab, |n| &mut n.primary));
    assert!(!other.clear(&mut slab, |n| &mut n.primary));

    // `dst` must stay unchanged and `o0` must not have been partially relabeled to `dst`.
    assert_eq!(
        dst.iter(&slab, |n| &n.primary).collect::<Vec<_>>(),
        vec![d0, d1]
    );
    assert_eq!(
        slab.get(o0).unwrap().primary.owner.as_ref(),
        Some(&other.id)
    );
    assert_ne!(slab.get(o0).unwrap().primary.owner.as_ref(), Some(&dst.id));
    assert!(!dst.unlink(&mut slab, o0, |n| &mut n.primary));
    assert_eq!(other.len(), 3);
}

#[test]
fn iter_stops_at_unlinked_sentinel_on_mismatched_storage() {
    let mut store_a = vec![Node::new(), Node::new()];
    let store_b = vec![Node::new(), Node::new()];

    let mut list = ListHead::new();
    assert!(list.push_back(&mut store_a, 0, |n| &mut n.primary));
    assert!(list.push_back(&mut store_a, 1, |n| &mut n.primary));

    // `store_b`'s links hold `UNLINKED` (`usize::MAX`); iteration must stop instead of
    // yielding the sentinel.
    let mut iter = list.iter(&store_b, |n| &n.primary);
    assert_eq!(iter.size_hint(), (0, Some(2)));
    assert_eq!(iter.next(), Some(0));
    assert_eq!(iter.size_hint(), (0, Some(1)));
    assert_eq!(iter.next(), None);

    let forward: Vec<usize> = list.iter(&store_b, |n| &n.primary).collect();
    let reverse: Vec<usize> = list.iter(&store_b, |n| &n.primary).rev().collect();
    assert_eq!(forward, vec![0]);
    assert_eq!(reverse, vec![1]);
}

#[test]
fn pop_refuses_mismatched_storage_and_leaves_the_list_intact() {
    let mut store_a = vec![Node::new(), Node::new()];
    let mut store_b = vec![Node::new(), Node::new()];

    let mut list = ListHead::new();
    assert!(list.push_back(&mut store_a, 0, |n| &mut n.primary));
    assert!(list.push_back(&mut store_a, 1, |n| &mut n.primary));

    assert_eq!(list.pop_front(&mut store_b, |n| &mut n.primary), None);
    assert_eq!(list.pop_back(&mut store_b, |n| &mut n.primary), None);
    assert_eq!(
        list.iter(&store_a, |n| &n.primary).collect::<Vec<_>>(),
        [0, 1]
    );
}

#[test]
fn a_retained_link_keeps_its_original_list_identity_alive() {
    let mut nodes = vec![Node::new(), Node::new()];
    let mut original = ListHead::new();
    assert!(original.push_back(&mut nodes, 0, |node| &mut node.primary));
    let identity = Arc::downgrade(&original.id.0);
    drop(original);

    let mut replacement = ListHead::new();
    assert!(identity.upgrade().is_some());
    assert!(!Arc::ptr_eq(
        &identity.upgrade().unwrap(),
        &replacement.id.0
    ));
    let mut replacement_nodes = [Node::new()];
    assert!(replacement.push_back(&mut replacement_nodes[..], 0, |node| &mut node.primary));
    assert!(!replacement.unlink(&mut nodes, 0, |node| &mut node.primary));
    assert!(!replacement.push_back(&mut nodes, 0, |node| &mut node.primary));
    assert_eq!(replacement.back(), Some(0));

    nodes[0].primary = ListLink::new();
    assert!(identity.upgrade().is_none());
}

#[test]
fn a_move_refuses_a_missing_destination_without_detaching_the_node() {
    let mut slab = Slab::with_capacity(4);
    let mut list = ListHead::new();
    let slots = [(); 4].map(|()| {
        let slot = slab.insert(Node::new()).ok().expect("reserved slot");
        assert!(list.push_back(&mut slab, slot, |node| &mut node.primary));
        slot
    });
    let tail = slots[3];
    let retained_tail = slab.remove(tail).unwrap();
    assert!(!list.move_to_back(&mut slab, slots[0], |node| &mut node.primary));
    assert_eq!(slab.insert(retained_tail).ok(), Some(tail));
    assert_eq!(
        list.iter(&slab, |node| &node.primary).collect::<Vec<_>>(),
        slots
    );
}

#[test]
fn moving_the_front_refuses_a_missing_successor() {
    let mut slab = Slab::with_capacity(2);
    let mut list = ListHead::new();
    let front = slab.insert(Node::new()).ok().unwrap();
    let back = slab.insert(Node::new()).ok().unwrap();
    assert!(list.push_back(&mut slab, front, |node| &mut node.primary));
    assert!(list.push_back(&mut slab, back, |node| &mut node.primary));

    let removed = slab.remove(back).unwrap();
    assert!(!list.move_to_front(&mut slab, front, |node| &mut node.primary));
    assert_eq!(slab.insert(removed).ok(), Some(back));
    assert_eq!(list.len(), 2);
    assert_eq!(
        list.iter(&slab, |node| &node.primary).collect::<Vec<_>>(),
        [front, back]
    );
}

#[test]
fn moving_the_back_refuses_a_missing_predecessor() {
    let mut slab = Slab::with_capacity(2);
    let mut list = ListHead::new();
    let front = slab.insert(Node::new()).ok().unwrap();
    let back = slab.insert(Node::new()).ok().unwrap();
    assert!(list.push_back(&mut slab, front, |node| &mut node.primary));
    assert!(list.push_back(&mut slab, back, |node| &mut node.primary));

    let removed = slab.remove(front).unwrap();
    assert!(!list.move_to_back(&mut slab, back, |node| &mut node.primary));
    assert_eq!(slab.insert(removed).ok(), Some(front));
    assert_eq!(list.len(), 2);
    assert_eq!(
        list.iter(&slab, |node| &node.primary).collect::<Vec<_>>(),
        [front, back]
    );
}
