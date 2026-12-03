# pool

Bounded, lock-free object pools (`SinglePool<T>` and `SharedPool<T>`), weak return handles
(`PoolRecycler<T>`), and auto-recycling boxed smart pointers (`Pooled<T>`) with `#![forbid(unsafe_code)]`
and zero steady-state heap allocations once warmed up.

## Types

| Type | What it provides |
|---|---|
| [`SinglePool<T>`](mod.rs) | Single-consumer (`&mut self`) checkout backed by a preallocated local `Vec<T>` batch buffer (`capacity.min(MAX_BATCH)`) in front of a bounded `MpscQueue<T>` return queue so returns may come from any thread while steady-state checkouts avoid per-item shared atomics. |
| [`SharedPool<T>`](mod.rs) | Multi-consumer (`&self`) checkout and return backed by a bounded `MpmcQueue<T>`, whose `take` polls once and returns `None` at once on an empty pool, a contended consumer try-lock or an in-flight producer publication, leaving the caller to construct a fresh item. |
| [`PoolRecycler<T>`](mod.rs) | Cloneable weak return handle (`Weak<Producer<T, Multi>>`) that returns items from any thread without keeping the pool alive (`try_recycle` returns `Err(item)` untouched when full or dropped; `recycle` drops rejected items and returns `false`). |
| [`Pooled<T>`](mod.rs) | Auto-recycling `Box<T>` guard (`Deref`, `DerefMut`, `AsRef`, `AsMut`, `Debug`) that runs a `fn(&mut T)` reset hook and returns the box on `Drop` (or `recycle`), detaches cleanly via `into_box`, drops dirty allocations without recycling if `reset` panics, and is automatically `Send` when `T: Send` and `Sync` when `T: Send + Sync`. |
| [`PoolCapacityError`](mod.rs) | Capacity validation error naming `requested` when `with_capacity` receives `0` or a value whose rounded power-of-two ring exceeds `MAX_SIZE`. |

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
