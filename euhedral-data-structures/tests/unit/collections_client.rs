// verus: proven
//! Verified uses of the public collections starting from empty instances.

use crate::collections::{
    IndexPool, IndexedHeap, LinkProjection, ListHead, ListLink, Slab, SlotStore, U32SlotMap,
};
use vstd::prelude::*;

/// The heap gets a lawful order from the standard unsigned integer comparisons.
/// A replacement that changes the minimum must preserve unrelated bindings.
#[verus_verify(spinoff_prover)]
fn a_changed_minimum_preserves_the_other_heap_slots() {
    proof! {
        assert(IndexedHeap::<u32>::lawful_key_order());
        assert forall|a: u32, b: u32| #[trigger] IndexedHeap::key_at_most(a, b) == (a <= b) by {};
    }
    let mut heap = IndexedHeap::<u32>::with_capacity(3);
    let a = heap.push(0, 17);
    let b = heap.push(2, 23);
    let c = heap.set(1, 11);
    let duplicate = heap.push(1, 2);
    let outside = heap.set(3, 4);
    proof! {
        assert(a.is_ok() && b.is_ok() && c == Ok(None));
        assert(duplicate == Err(2u32) && outside == Err(4u32));
        heap.entries_match_bindings();
        heap.first_is_minimum();
    }
    let first = heap.peek();
    proof! {
        assert(first matches Some((slot, key)) && slot == 1 && *key == 11u32);
    }
    let lowered = heap.update(2, 3);
    let untouched = heap.get(0);
    proof! {
        assert(lowered == Ok(23u32));
        assert(untouched matches Some(value) && *value == 17u32);
        heap.entries_match_bindings();
        assert(heap.view().dom().contains(2usize));
        heap.first_is_minimum();
        assert(heap.entry_order()[0] == (2usize, 3u32));
    }
    let least = heap.pop();
    proof! { assert(least == Some((2usize, 3u32))); }
    let absent = heap.update(2, 8);
    let reused = heap.set(2, 13);
    let raised = heap.set(1, 29);
    let removed = heap.remove(0);
    proof! {
        assert(absent == Err(8u32) && reused == Ok(None));
        assert(raised == Ok(Some(11u32)) && removed == Some(17u32));
        heap.entries_match_bindings();
        assert(heap.view().dom().contains(2usize));
        heap.first_is_minimum();
        assert(heap.entry_order()[0] == (2usize, 13u32));
    }
    let next = heap.pop();
    proof! {
        assert(next == Some((2usize, 13u32)));
        heap.entries_match_bindings();
        assert(heap.view().dom().contains(1usize));
        heap.first_is_minimum();
        assert(heap.entry_order()[0] == (1usize, 29u32));
    }
    let last = heap.pop();
    proof! {
        assert(last == Some((1usize, 29u32)));
        heap.entries_match_bindings();
    }
    let done = heap.pop();
    let capacity = heap.slot_capacity();
    proof! { assert(done.is_none() && capacity == 3); }
}

#[verus_verify(spinoff_prover)]
fn released_indices_become_available_once_in_reverse_release_order() {
    let mut pool = IndexPool::new(2);
    let a = pool.acquire();
    let b = pool.acquire();
    let full = pool.acquire();
    proof! {
        assert(a == Some(0usize) && b == Some(1usize));
        assert(full.is_none());
        assert(pool.free_indices() =~= Seq::<usize>::empty());
    }
    let right = pool.release(1);
    proof! {
        assert(right);
        assert(pool.free_indices() =~= seq![1usize]);
    }
    let left = pool.release(0);
    proof! {
        assert(left);
        assert(pool.free_indices()[0] == 1usize);
        assert(pool.free_indices().contains(1usize));
    }
    let twice = pool.release(1);
    let outside = pool.release(2);
    let free = pool.available();
    let reuse_left = pool.acquire();
    let right_held = pool.is_in_use(1);
    let reuse_right = pool.acquire();
    let left_held = pool.is_in_use(0);
    let used = pool.in_use();
    proof! {
        assert(right && left && !twice && !outside);
        assert(free == 2 && used == 2);
        assert(reuse_left == Some(0usize) && !right_held);
        assert(reuse_right == Some(1usize) && left_held);
    }
}

#[verus_verify(spinoff_prover)]
fn a_full_slab_reuses_each_vacancy_and_preserves_edits_to_the_survivor() {
    let mut slab = Slab::<u32>::with_capacity(3);
    let a = slab.insert(31);
    let b = slab.insert(41);
    let c = slab.insert(59);
    let refused = slab.insert(26);
    proof! {
        assert(a == Ok(0usize) && b == Ok(1usize) && c == Ok(2usize));
        assert(refused == Err(26u32));
    }
    let left = slab.remove(0);
    let right = slab.remove(2);
    let repeated = slab.remove(0);
    proof! {
        assert(left == Some(31u32) && right == Some(59u32));
        assert(repeated.is_none() && slab.vacancy_order() =~= seq![2usize, 0usize]);
    }
    {
        let edit = slab.get_mut(1);
        proof! { assert(edit.is_some()); }
        let item = edit.unwrap();
        proof! { assert(*item == 41u32); }
        *item = 42;
    }
    let first = slab.insert(27);
    let second = slab.insert(18);
    let edited = slab.get(1);
    proof! {
        assert(first == Ok(2usize) && second == Ok(0usize));
        assert(edited matches Some(value) && *value == 42u32);
    }
    let removed = slab.remove(2);
    proof! { assert(removed == Some(27u32)); }
    slab.clear();
    let old = slab.get(1);
    proof! { assert(old.is_none() && slab.reserved_slots() == 3); }
    let fresh = slab.insert(99);
    proof! { assert(fresh == Ok(0usize)); }
}

/// The caller never separates keys by their hash. The result must hold even
/// when every key starts its probe in the same bucket.
#[verus_verify(spinoff_prover)]
fn a_full_map_replaces_existing_keys_and_preserves_the_other_key_after_removal() {
    let invalid = U32SlotMap::with_max_entries(0);
    proof! { assert(invalid.is_err()); }
    let made = U32SlotMap::with_max_entries(2);
    proof! { assert(made.is_ok()); }
    let mut map = made.unwrap();
    let a = map.insert(0, 15);
    let b = map.insert(u32::MAX, 24);
    proof! {
        assert(a == Ok(None) && b == Ok(None));
        assert(map.entries().contains((0u32, 15usize)));
        assert(map.entries().contains((u32::MAX, 24usize)));
    }
    let replaced = map.insert(0, 16);
    let refused = map.insert(81, 40);
    proof! {
        assert(replaced == Ok(Some(15usize)));
        assert(map.entries().contains((0u32, 16usize)));
        assert(map.entries().contains((u32::MAX, 24usize)));
        assert(refused.is_err());
    }
    let gone = map.remove(0);
    proof! {
        assert(gone == Some(16usize));
        assert(map.entries().contains((u32::MAX, 24usize)));
        assert forall|v: usize| !#[trigger] map.entries().contains((0u32, v)) by {};
    }
    let old = map.get(0);
    proof! {
        if old.is_some() {
            assert(!map.entries().contains((0u32, old.unwrap())));
        }
    }
    let present = map.get(u32::MAX);
    proof! {
        assert(old.is_none());
        assert(present == Some(24usize));
    }
    let added = map.insert(81, 40);
    proof! {
        assert(map.entries().contains((81u32, 40usize)));
        assert(map.entries().contains((u32::MAX, 24usize)));
    }
    let retained = map.get(u32::MAX);
    let missing = map.remove(0);
    let value = map.get(81);
    proof! {
        assert(map.entries().contains((81u32, 40usize)));
        assert(added == Ok(None) && retained == Some(24usize));
        assert(missing.is_none() && value == Some(40usize));
        assert(map.entry_count() == 2);
    }
}

type Node = (u32, ListLink);

#[verus_verify]
#[verus_spec(link =>
    ensures *link == old(node).1, *final(node) == (old(node).0, *final(link)),
)]
fn node_link(node: &mut Node) -> &mut ListLink {
    &mut node.1
}

/// A second head retains a distinct identity even while it can reach the first
/// head's slots. Refusing an interior unlink preserves the first chain.
#[verus_verify(spinoff_prover)]
fn a_foreign_head_leaves_the_interior_link_for_its_owner() {
    let mut store = Slab::<Node>::with_capacity(4);
    let a = store.insert((11, ListLink::new()));
    let b = store.insert((22, ListLink::new()));
    let c = store.insert((33, ListLink::new()));
    let d = store.insert((44, ListLink::new()));
    let mut owner = {
        proof_with! { Tracked(None) }
        ListHead::new()
    };
    proof_decl! {
        assert(a.is_ok() && b.is_ok() && c.is_ok() && d.is_ok());
        let ghost field = LinkProjection {
            read: |node: Node| node.1,
            write: |node: Node, link: ListLink| (node.0, link),
        };
        reveal(LinkProjection::selects);
        assert(field.selects(node_link));
        ListLink::unlinked().detached_properties();
        assert forall|i: usize| #[trigger] field.at(store.slots(), i) is Some
            implies !field.at(store.slots(), i).unwrap().spec_is_linked() by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
        owner.empty_consistent(store.slots(), field);
        owner.consistent_layout(store.slots(), field);
        let ghost start = store.slots();
    }
    let first = {
        proof_with! { Ghost(field) }
        owner.push_back(&mut store, 0, node_link)
    };
    proof_decl! {
        assert(first);
        reveal(ListHead::preserves_other_slots);
        assert(store.slots()[1] == start[1] && store.slots()[2] == start[2]);
        owner.consistent_layout(store.slots(), field);
        let ghost after_first = store.slots();
    }
    let middle = {
        proof_with! { Ghost(field) }
        owner.push_back(&mut store, 1, node_link)
    };
    proof! {
        assert(middle);
        reveal(ListHead::preserves_other_slots);
        assert(store.slots()[2] == after_first[2]);
        owner.consistent_layout(store.slots(), field);
    }
    let last = {
        proof_with! { Ghost(field) }
        owner.push_back(&mut store, 2, node_link)
    };
    proof_decl! {
        assert(last && owner.order() =~= seq![0usize, 1usize, 2usize]);
        owner.consistent_member(store.slots(), field, 1);
        owner.owned_slot_identity(store.slots(), field, 1);
    }
    let candidate = store.get(1);
    proof! { assert(candidate.is_some()); }
    let node = candidate.unwrap();
    let mut foreign = {
        proof_with! { Tracked(Some(node.1.retained_witness())) }
        ListHead::new()
    };
    proof_decl! {
        assert(foreign.identity() != owner.identity());
        foreign.empty_ordered(store.slots(), field);
        reveal(ListHead::preserves_other_slots);
        assert(store.slots()[3] == start[3]);
        let ghost previous = store.slots();
    }
    let separate = {
        proof_with! { Ghost(field) }
        foreign.push_back(&mut store, 3, node_link)
    };
    proof_decl! {
        assert(separate && foreign.order() =~= seq![3usize]);
        owner.consistent_after_disjoint_update(previous, store.slots(), field, seq![3usize], &foreign);
        owner.consistent_member(store.slots(), field, 1);
        owner.owned_slot_identity(store.slots(), field, 1);
        let ghost prior = foreign;
        let ghost linked = store.slots();
        if foreign.owns_slot(linked, field, 1) {
            foreign.owned_slot_identity(linked, field, 1);
            assert(false);
        }
    }
    let wrong_head = {
        proof_with! { Ghost(field) }
        foreign.unlink(&mut store, 1, node_link)
    };
    proof! {
        assert(!wrong_head && foreign == prior && store.slots() == linked);
        assert(owner.consistent(store.slots(), field));
    }
    let detached = {
        proof_with! { Ghost(field) }
        owner.unlink(&mut store, 1, node_link)
    };
    proof! {
        assert(detached);
        assert(owner.order() =~= seq![0usize, 2usize]);
        owner.consistent_layout(store.slots(), field);
    }
    let front = {
        proof_with! { Ghost(field) }
        owner.pop_front(&mut store, node_link)
    };
    proof! {
        assert(front == Some(0usize));
        owner.consistent_layout(store.slots(), field);
    }
    let back = {
        proof_with! { Ghost(field) }
        owner.pop_back(&mut store, node_link)
    };
    proof! {
        assert(back == Some(2usize));
        owner.consistent_layout(store.slots(), field);
    }
    let done = owner.is_empty();
    proof! { assert(done); }
}

#[verus_verify]
fn two_empty_lists_keep_distinct_identities() {
    let first = {
        proof_with! { Tracked(None) }
        ListHead::new()
    };
    let second = {
        proof_with! { Tracked(Some(first.identity_witness())) }
        ListHead::new()
    };
    let empty = first.is_empty() && second.is_empty();
    let same = first.eq(&second);
    proof! {
        assert(empty);
        assert(first.identity() != second.identity());
        assert(!same);
    }
}
