# pool

Bounded, lock-free object pools. Thread safe: any thread may return items; `SinglePool` checks
out from its owner only, `SharedPool` from any thread.

## Types

| Type | What it provides |
|---|---|
| [`SinglePool<T>`](mod.rs) | Checkout by one owner (`&mut self`). |
| [`SharedPool<T>`](mod.rs) | Checkout and return from any thread (`&self`); `take` polls once and returns `None` on a miss. |
| [`PoolRecycler<T>`](mod.rs) | Cloneable weak return handle; `try_recycle` hands a rejected item back, `recycle` drops it and returns `false`. |
| [`Pooled<T>`](mod.rs) | `Box<T>` guard that runs a `fn(&mut T)` reset and returns the box on drop or `recycle`; `into_box` detaches it. |
| [`PoolCapacityError`](mod.rs) | Names the rejected `requested` capacity. |

## Examples

```rust
use std::sync::Arc;
use euhedral_data_structures::pool::{PoolCapacityError, Pooled, SharedPool, SinglePool};

// Single-owner checkout with multi-producer returns and local batch draining.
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

// Shared multi-consumer pool of `Send + Sync` boxed state (usable behind `Arc<Pooled<T>>`).
let shared = SharedPool::<Box<Vec<u64>>>::with_capacity(8).unwrap();
let item: Pooled<Vec<u64>> = shared.get_or_create_pooled(|| vec![1, 2, 3], Vec::clear);
let shared_view: Arc<Pooled<Vec<u64>>> = Arc::new(item);
assert_eq!(shared_view.len(), 3);
drop(shared_view); // last `Arc` drops `Pooled`, clearing and returning the `Box<Vec<u64>>`

let recycled = shared.take_pooled(Vec::clear).unwrap();
assert!(recycled.is_empty());

// Invalid capacities return `Err(PoolCapacityError)` naming the rejected value instead of panicking.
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
```
