// verus: proven
//! External-style public contract clients for `crate::collections` mounted outside `crate::collections`.

use crate::collections::{
    IndexPool, IndexedHeapIter, LinkProjection, ListHead, ListLink, SlabDrain, SlabIter,
    SlabIterMut, SlotMapCapacityError, U32SlotMap,
};
use vstd::prelude::*;

verus! {

/// `U32SlotMap::MAX_ENTRIES` is usable in specs; `with_max_entries` proves `0` -> `Err(Zero)`,
/// `1` -> `Ok`, and `usize::MAX` / `req > MAX_ENTRIES` -> `Err(TooLarge)`.
proof fn u32_slot_map_capacity_bounds(req: usize)
    requires
        req > U32SlotMap::MAX_ENTRIES,
{
    assert(U32SlotMap::maximum_entry_limit() == U32SlotMap::MAX_ENTRIES);
    assert(0 < U32SlotMap::MAX_ENTRIES < usize::MAX);
    assert(call_requires(U32SlotMap::with_max_entries, (0usize,)));
    assert(call_requires(U32SlotMap::with_max_entries, (1usize,)));
    assert(call_requires(U32SlotMap::with_max_entries, (usize::MAX,)));
    assert(call_requires(U32SlotMap::with_max_entries, (req,)));

    assert forall|r0: Result<U32SlotMap, SlotMapCapacityError>|
        #[trigger] call_ensures(U32SlotMap::with_max_entries, (0usize,), r0)
        implies r0 == Err::<U32SlotMap, SlotMapCapacityError>(SlotMapCapacityError::Zero) by {}

    assert forall|r1: Result<U32SlotMap, SlotMapCapacityError>|
        #[trigger] call_ensures(U32SlotMap::with_max_entries, (1usize,), r1)
        implies (r1 matches Ok(map) && map.well_formed() && map.entry_limit() == 1
            && map.entry_count() == 0) by {}

    assert forall|r_max: Result<U32SlotMap, SlotMapCapacityError>|
        #[trigger] call_ensures(U32SlotMap::with_max_entries, (usize::MAX,), r_max)
        implies r_max == Err::<U32SlotMap, SlotMapCapacityError>(SlotMapCapacityError::TooLarge {
            requested: usize::MAX,
            max: U32SlotMap::MAX_ENTRIES,
        }) by {}

    assert forall|r_req: Result<U32SlotMap, SlotMapCapacityError>|
        #[trigger] call_ensures(U32SlotMap::with_max_entries, (req,), r_req)
        implies r_req == Err::<U32SlotMap, SlotMapCapacityError>(SlotMapCapacityError::TooLarge {
            requested: req,
            max: U32SlotMap::MAX_ENTRIES,
        }) by {}
}

/// `IndexPool::clone` preserves well-formedness, capacity, and free-index order.
proof fn index_pool_clone_preserves_state(
    pool: IndexPool,
    cloned: IndexPool,
    pool_ref: &&mut IndexPool,
    cloned_ref: &&mut IndexPool,
    a: Option<usize>,
    b: Option<usize>,
)
    requires
        pool.well_formed(),
        call_ensures(<IndexPool as Clone>::clone, (&pool,), cloned),
        mut_ref_current(*pool_ref) == pool,
        mut_ref_current(*cloned_ref) == cloned,
        call_ensures(IndexPool::acquire, (*pool_ref,), a),
        call_ensures(IndexPool::acquire, (*cloned_ref,), b),
{
    assert(call_requires(<IndexPool as Clone>::clone, (&pool,)));
    assert(cloned.well_formed());
    assert(cloned.slots() == pool.slots());
    assert(cloned.free_indices() == pool.free_indices());
    assert(call_requires(IndexPool::acquire, (*pool_ref,)));
    assert(call_requires(IndexPool::acquire, (*cloned_ref,)));
    assert(a == b);
    assert(mut_ref_future(*pool_ref).free_indices() == mut_ref_future(*cloned_ref).free_indices());
}

/// `ExactSizeIterator::len` on `IndexedHeapIter`, `SlabIter`, `SlabDrain`, and `SlabIterMut`.
proof fn exact_size_iterator_lengths<'a>(
    heap_iter: IndexedHeapIter<'a, u64>,
    slab_iter: SlabIter<'a, u64>,
    slab_drain: SlabDrain<'a, u64>,
    slab_iter_mut: SlabIterMut<'a, u64>,
) {
    assert(call_requires(<IndexedHeapIter<'a, u64> as ExactSizeIterator>::len, (&heap_iter,)));
    assert forall|len: usize|
        #[trigger] call_ensures(<IndexedHeapIter<'a, u64> as ExactSizeIterator>::len, (&heap_iter,), len)
        implies len == heap_iter.remaining_pairs().len() by {}

    assert(call_requires(<SlabIter<'a, u64> as ExactSizeIterator>::len, (&slab_iter,)));
    assert forall|len: usize|
        #[trigger] call_ensures(<SlabIter<'a, u64> as ExactSizeIterator>::len, (&slab_iter,), len)
        implies len == slab_iter.reported_len() && len == slab_iter.items().len() by {}

    assert(call_requires(<SlabDrain<'a, u64> as ExactSizeIterator>::len, (&slab_drain,)));
    assert forall|len: usize|
        #[trigger] call_ensures(<SlabDrain<'a, u64> as ExactSizeIterator>::len, (&slab_drain,), len)
        implies len == slab_drain.reported_len() && len == slab_drain.items().len() by {}

    assert(call_requires(<SlabIterMut<'a, u64> as ExactSizeIterator>::len, (&slab_iter_mut,)));
    assert forall|len: usize|
        #[trigger] call_ensures(<SlabIterMut<'a, u64> as ExactSizeIterator>::len, (&slab_iter_mut,), len)
        implies len == slab_iter_mut.reported_len() && len == slab_iter_mut.items().len() by {}
}

/// Convenience `crate::collections::LinkProjection` re-export works externally with `ListHead`.
proof fn link_projection_reexport_client(head: ListHead)
    requires
        head.spec_front() is None,
        head.spec_back() is None,
        head.spec_len() == 0,
        head.order().len() == 0,
{
    let slots = Seq::<Option<ListLink>>::empty();
    let proj = LinkProjection::<ListLink> {
        read: |item: ListLink| item,
        write: |_item: ListLink, link: ListLink| link,
    };
    head.empty_consistent(slots, proj);
    assert(head.consistent(slots, proj));
}

} // verus!
