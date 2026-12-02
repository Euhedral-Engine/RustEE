# Plain Hot-Path Collections

[`euhedral-data-structures::collections`](../../../../euhedral-data-structures/src/collections/mod.rs) provides five single-owner (`&mut self`) data structures engineered for `O(1)` and `O(log n)` hot paths inside `SourceCell`s, protocol state machines, and stream pools with **zero heap allocations in steady state** once capacity is established.

## Collection Comparison & Complexity

| Type | File | Purpose | Core Complexities | Zero-Alloc / Refusal Invariant |
|---|---|---|---|---|
| [`IndexedHeap<K>`](../../../../euhedral-data-structures/src/collections/indexed_heap.rs) | `indexed_heap.rs` | Tombstone-free binary min-heap mapping dense `usize` slot indices to `K: Ord` (use `Reverse<K>` for max-heap). | `O(1)` `peek`/`contains`/`get`; `O(log n)` `push`/`pop`/`remove`/`update`/`set`; `O(len)` `clear`. | Maintains an internal `slot -> heap_pos` table (growing to cover the highest slot index once, then reusing in place with zero tombstones or external callbacks). |
| [`Slab<T>`](../../../../euhedral-data-structures/src/collections/slab.rs) | `slab.rs` | Dense slot table with stable `usize` indices (`insert`, `remove`, `get`, `get_mut`). | `O(1)` `insert`, `remove`, `get`, `get_mut`. | Stores an intrusive LIFO free list directly inside vacant `Entry::Vacant(next_free)` slots -- no separate free-list `Vec`. |
| [`ListHead`](../../../../euhedral-data-structures/src/collections/intrusive_list.rs) / `ListLink` / `SlotStore` | `intrusive_list.rs` | Index-based intrusive doubly-linked list over `Slab<T>`, `Vec<T>`, or `[T]`. | `O(1)` `push_front`/`push_back`/`pop_front`/`pop_back`/`remove`/`move_to_front`/`move_to_back`; `append` is `O(1)` if either list is empty, `O(other.len())` when both are non-empty. | Nodes embed one or more `ListLink` values (allowing one slab entry to participate in multiple lists simultaneously). Per-list ownership IDs prevent cross-list corruption (`push_*` returns `false` if already linked). |
| [`IndexPool`](../../../../euhedral-data-structures/src/collections/index_pool.rs) | `index_pool.rs` | Preallocated fixed-capacity free-index stack over `0..capacity`. | `O(1)` `acquire`, `release`. | Guarded by a compact 1-bit-per-slot occupancy bitset (`Vec<u64>`): `acquire()` returns `None` when empty, and `release(idx)` refuses out-of-bounds or duplicate releases in `O(1)` by returning `false` without corrupting the free stack. |
| [`U32SlotMap`](../../../../euhedral-data-structures/src/collections/u32_slot_map.rs) | `u32_slot_map.rs` | Fixed power-of-two open-addressing `u32 -> usize` hash table. | `O(1)` expected `get`, `insert`, `remove`, `clear`. | Pre-sized to `(2 * max_entries).checked_next_power_of_two()` (`<= 50%` load factor). Full `u32` x `usize` domain (no sentinel keys/values); returns `Err(SlotMapFull)` leaving the map unchanged when at `max_entries` (updating an existing key always succeeds). |

## Design Deep Dive: `U32SlotMap`

`U32SlotMap` was built specifically for long-lived multiplexers such as `euhedral-net`'s HTTP/2 stream table (`stream_id: u32 -> slab_idx: usize`), where millions of streams open and close over one connection:

1. **Avalanche hashing without clustering:** Hashes `u32` keys via [`euhedral_hashing::hasher_api::mix32`](../../../../euhedral-hashing/src/hasher_api.rs) (`const fn` 32-bit `XXH32` bijection) and indexes with `hash as usize & mask` (zero integer division). Sequential odd client stream IDs (`1, 3, 5, ...`) or even server stream IDs (`2, 4, 6, ...`) disperse uniformly.
2. **No reserved sentinels:** Occupancy is tracked explicitly alongside `(key: u32, value: usize)`, so `key = 0`, `key = u32::MAX`, `value = 0`, and `value = usize::MAX` are all valid entries.
3. **Tombstone-free backward-shift deletion (Robin Hood / Knuth Algorithm R):** Standard open-addressing tombstones degrade probe lengths toward `O(table_capacity)` when a connection churns millions of streams without resizing. On `remove(key)`, `U32SlotMap` walks subsequent occupied slots in the probe cluster and shifts entries backward whenever their natural home bucket `(mix32(k) & mask)` lies cyclically at or before the vacated hole, restoring exact tombstone-free probe invariants in `O(1)` expected steps with **zero** steady-state allocations (verified by [`tests/u32_slot_map_alloc.rs`](../../../../euhedral-data-structures/tests/u32_slot_map_alloc.rs) and Miri).

## Design Deep Dive: Pairing `Slab<T>`, `ListHead`, and `IndexedHeap<K>`

Higher crates combine these primitives inside a `SourceCell` or single-owner struct to avoid `Arc`/pointer graphs and allocator churn:

- **HTTP/2 stream scheduling (`euhedral-net`):** `Slab<H2Stream>` owns stream state, `U32SlotMap` maps `stream_id -> slab_key`, and an intrusive `ListHead` links writable streams through `H2Stream::writable_link: ListLink` for zero-allocation round-robin `fair_quantum_bytes` framing.
- **QUIC endpoint timers & connection pools (`euhedral-net`):** `QuicEndpointSource` tracks per-connection deadlines in `IndexedHeap<Instant>` keyed by `ConnectionHandle.0` (`update` adjusts a connection's timeout in `O(log N)` in place without pushing duplicate timer nodes), and `ConnectionPool` tracks least-loaded H2/H3 connections in `IndexedHeap<u32>` while linking idle connections in an LRU `ListHead`.
- **GPU graph caches & timed spans (`euhedral-gpu`):** `GraphCache` pairs `Slab` + `ListHead` for `O(1)` LRU eviction, and `CudaStream` tracks free `Span` event pairs with `IndexPool`.
