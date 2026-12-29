# pool

Bounded object pools, a fixed-capacity free-index stack, and a per-class `u64` value pool. Thread
safe: any thread may return items; `SinglePool` checks out from its owner only, while `SharedPool`,
`FreeIndexStack`, and `SizeClassPool` allow concurrent checkout and return from any thread.

## Types

| Type | What it provides |
|---|---|
| [`SinglePool<T>`](object.rs) | Checkout by one owner (`&mut self`). |
| [`SharedPool<T>`](object.rs) | Checkout and return from any thread (`&self`); `take` polls once and returns `None` on a miss. |
| [`PoolRecycler<T>`](recycler.rs) | Cloneable weak return handle; `try_recycle` hands a rejected item back, `recycle` drops it and returns `false`. |
| [`Pooled<T>`](pooled.rs) | `Box<T>` guard that runs a `fn(&mut T)` reset and returns the box on drop or `recycle`; `into_box` detaches it. |
| [`PoolCapacityError`](capacity.rs) | Names the rejected `requested` capacity for `SinglePool` and `SharedPool`. |
| [`FreeIndexStack`](free_index_stack.rs) | Lock-free, fixed-capacity LIFO stack of `u32` indices in `0..capacity` that refuses duplicate or out-of-bounds pushes (`&self` from any thread). |
| [`FreeIndexStackCapacityError`](free_index_stack.rs) | Names the rejected `requested` capacity for `FreeIndexStack`. |
| [`SizeClassPool<const CLASSES: usize>`](size_class_pool.rs) | Lock-free, per-class LIFO pool of `u64` values with lazy storage allocation, bounded total entries, and whole-class `drain_class` (`&self` from any thread). |
| [`SizeClassPoolCapacityError`](size_class_pool.rs) | Names the rejected `requested` entry limit for `SizeClassPool`. |

## Examples

```rust
use std::sync::Arc;
use euhedral_data_structures::pool::{
    FreeIndexStack, FreeIndexStackCapacityError, PoolCapacityError, Pooled, SharedPool,
    SinglePool, SizeClassPool, SizeClassPoolCapacityError,
};

// Single-owner checkout; any thread may return items.
let mut single = SinglePool::<Box<Vec<u8>>>::with_capacity(4).unwrap();
assert_eq!(single.capacity(), 4);

{
    let mut buf = single.get_or_create_pooled(|| Vec::with_capacity(64), Vec::clear);
    buf.extend_from_slice(b"hello");
    assert_eq!(&buf[..], b"hello");
} // reset (`Vec::clear`) runs and returns the `Box<Vec<u8>>` to `single`

let reused = single.take_pooled(Vec::clear).unwrap();
assert!(reused.is_empty());
assert!(reused.capacity() >= 64);
assert!(reused.recycle());

// Shared pool; a `Pooled` can sit behind an `Arc`.
let shared = SharedPool::<Box<Vec<u64>>>::with_capacity(8).unwrap();
let item: Pooled<Vec<u64>> = shared.get_or_create_pooled(|| vec![1, 2, 3], Vec::clear);
let shared_view: Arc<Pooled<Vec<u64>>> = Arc::new(item);
assert_eq!(shared_view.len(), 3);
drop(shared_view); // last `Arc` drops `Pooled`, clearing and returning the `Box<Vec<u64>>`

let recycled = shared.take_pooled(Vec::clear).unwrap();
assert!(recycled.is_empty());

// Invalid capacities return an error naming the rejected value instead of panicking.
assert_eq!(
    SinglePool::<u64>::with_capacity(0).unwrap_err(),
    PoolCapacityError { requested: 0 }
);

// `try_recycle` hands back the rejected item untouched when a pool is full or dropped.
let tiny = SharedPool::<u64>::with_capacity(1).unwrap();
let recycler = tiny.recycler();
assert_eq!(recycler.try_recycle(10), Ok(()));
assert_eq!(recycler.try_recycle(20), Err(20));
drop(tiny);
assert_eq!(recycler.try_recycle(30), Err(30));

// Lock-free fixed-capacity free-index stack; duplicate and out-of-bounds pushes return `false`.
let indices = FreeIndexStack::new_full(4).unwrap();
let slot = indices.pop().unwrap();
assert_eq!(slot, 0);
assert!(indices.push(slot));
assert!(!indices.push(slot));
assert!(!indices.push(4));
assert_eq!(
    FreeIndexStack::new_full(u32::MAX).unwrap_err(),
    FreeIndexStackCapacityError {
        requested: u32::MAX,
    }
);

// Lock-free per-class `u64` pool; refused pushes return `Err(value)` untouched.
let classes = SizeClassPool::<4>::with_max_entries(2).unwrap();
assert_eq!(classes.push(1, 100), Ok(()));
assert_eq!(classes.push(1, 200), Ok(()));
assert_eq!(classes.push(2, 300), Err(300));
assert_eq!(classes.push(4, 400), Err(400));
assert_eq!(classes.pop(1), Some(200));

let mut drained = Vec::new();
classes.drain_class(1, |value| drained.push(value));
assert_eq!(drained, [100]);
assert_eq!(
    SizeClassPool::<4>::with_max_entries(0).unwrap_err(),
    SizeClassPoolCapacityError { requested: 0 }
);
```
