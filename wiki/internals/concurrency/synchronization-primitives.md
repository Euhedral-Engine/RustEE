# Synchronization Primitives

RustEE builds its lock-free state transitions out of eight small synchronization primitives rather than ad-hoc mutexes or channels. Each primitive enforces exclusive ownership or linearizable handoff with explicit memory orderings.

## Primitive Selection Matrix

Replace hand-rolled locks, channels, and helper threads with the structural primitive matching the ownership and contention shape:

| Requirement | Primitive | Mechanism & Guarantee |
|---|---|---|
| Mutable state inside a `LatticeSource` | [`SourceCell<T>`](../../../euhedral-core/src/generics/source_cell.rs) | Thread-token `SeqCst` CAS checked in **every** build (`enter` panics, `try_enter` returns `None`) inside serialized `pull` / `request`. |
| Contended single-consumer drain with deferred work | [`ClaimCell<T>`](../../../euhedral-data-structures/src/sync/claim_cell.rs) | `AtomicBool` `SeqCst` `try_claim -> Option<ClaimGuard>`; losers set an atomic wakeup flag and return immediately (`release_seq_cst`). |
| Single downstream receiver on a source | [`DownstreamSlot`](../../../euhedral-core/src/generics/downstream_slot.rs) | `attached` / `complete` / `live` `AtomicBool` triad + devirtualized `FastTarget`; second attach gets `on_error` and `on_complete` fires at most once. |
| Periodic or heavy source maintenance | [`KeySlot<K>`](../../../euhedral-core/src/generics/key_slot.rs) & [`KeyPacing`](../../../euhedral-core/src/generics/key_slot.rs) | Single `AtomicPtr<FrameHead>` (`take` `Acquire` swap, `home` `AcqRel` swap) emitting at most one reusable control frame on `request`. |
| Latest-wins snapshot handoff | [`Mailbox<T>`](../../../euhedral-data-structures/src/sync/mailbox.rs) | `AtomicPtr<T>` `AcqRel` / `SeqCst` swap coalescing superseded snapshots from cold writers (`ControlPlaneShard::pending_clones`, `LatestValueDispatcher`, `ResourceMonitor`). |
| Off-worker lifecycle/utilization tasks | [`TaskPool`](../../../euhedral-core/src/utils/task_pool.rs) | `MpscQueue` + `ClaimCell` consumer + `SeqCst` Dekker worker unpark for socket ticks and shard drains. |
| Per-key sequential execution without locks | Ordered [`FrameHeader::new(id_hash)`](../../../euhedral-core/src/frames/base/header.rs), [`QueueIngestSink`](../../../euhedral-core/src/ingest/queue.rs) | Frames sharing an ordered routing hash execute one at a time, in offer order, on one owning CPU, and are never stolen. |
| Out-of-order execution, in-order conclusion | [`Sequencer`](../../../euhedral-graph/src/sequencer.rs) | Concurrent workers complete entries in any order; one `wip` drainer concludes the contiguous ready prefix in offer order. |
| Multi-branch join without locks | Shared struct + `AtomicUsize` count | Arm with branch count before publishing; each branch writes disjoint fields and calls `fetch_sub(1, AcqRel)` in `do_finally`; the branch reading `1` continues. |
| Lock-free one-shot result or waiter seal | [`OutcomeSlot`](../../../euhedral-core/src/ingest/pipeline_runner.rs), [`TakeAllStack<N>`](../../../euhedral-data-structures/src/sync/take_all.rs), [`Owned<T>`](../../../euhedral-data-structures/src/sync/owned.rs) | `Release`/`Acquire` one-shot publish (`OutcomeSlot`), ABA-free intrusive list `seal` (`TakeAllStack`), or loom-checked `UnsafeCell` (`Owned<T>`). |
| Multi-producer -> single-consumer queue | [`MpscQueue<T>`](../../../euhedral-data-structures/src/queues/queue.rs) | Cloneable `Producer<T, Multi>` and move-only `&mut` `Consumer<T, Single>` enforced at compile and handle-creation time. |
| Single-owner hot-path indexing/LRU/timers | [`Slab`](../../../euhedral-data-structures/src/collections/slab.rs), [`ListHead`](../../../euhedral-data-structures/src/collections/intrusive_list.rs), [`IndexedHeap`](../../../euhedral-data-structures/src/collections/indexed_heap.rs), [`IndexPool`](../../../euhedral-data-structures/src/collections/index_pool.rs), [`U32SlotMap`](../../../euhedral-data-structures/src/collections/u32_slot_map.rs) | Zero steady-state heap allocations once preallocated or warmed up. |
| Cold startup, shutdown, or rebalance locks | [`LifecycleMutex`](../../../euhedral-data-structures/src/sync/lifecycle.rs), [`LifecycleRwLock`](../../../euhedral-data-structures/src/sync/lifecycle.rs) | Permitted strictly outside hot paths; debug builds abort immediately if acquired inside an active [`HotScope`](lock-policy-and-hot-scope.md). |

---

## `SourceCell<T>` vs. `ClaimCell<T>` and the Dekker Wakeup Protocol

Both `SourceCell<T>` and `ClaimCell<T>` guard an `UnsafeCell<T>` with a non-blocking compare-exchange and expose `Send`/`Sync`-accurate RAII guards (`SourceGuard<'a, T>` and `ClaimGuard<'a, T>`, using `PhantomData<*const ()>` so `&SourceGuard<Cell<u32>>` is `!Sync`). Choose between them based on whether contention is expected:

- **`SourceCell<T>`** ([`euhedral-core/src/generics/source_cell.rs`](../../../euhedral-core/src/generics/source_cell.rs)) stores the nonzero address of a thread-local byte (`thread_token()`) in `inside: AtomicUsize` via `compare_exchange(0, token, SeqCst, SeqCst)` in **both debug and release builds**. Because `UpstreamInterceptor` already serializes `pull` and `request`, the CAS is uncontended under a lattice; `enter()` panics with a diagnostic distinguishing same-thread nested entry from cross-thread concurrent entry, while `try_enter()` returns `None` when a caller wants non-panicking refusal (for example, `AsyncIo` when an external `request` races a direct hand-out).
- **`ClaimCell<T>`** ([`euhedral-data-structures/src/sync/claim_cell.rs`](../../../euhedral-data-structures/src/sync/claim_cell.rs)) stores `claimed: AtomicBool` (`compare_exchange(false, true, SeqCst, SeqCst)`, Loom-modeled). Contention is normal: stealers skip held cache partitions, and concurrent producers/requesters leave work for the current holder.

### Memory Orderings and `release_seq_cst`

Dropping either `ClaimGuard` or `SourceGuard` executes `store(false/0, Ordering::Release)`, which suffices when transferring `&mut T` ownership to the next successful claimer (such as cache partition steals).

When a losing thread records a wakeup flag (`request_pending`, `needs_flush`, `needs_poll`, `clear_requested`) *before* attempting `try_claim()` and expects the current holder to observe that flag *after* releasing the claim, plain `Drop` (`Release` store) is insufficient because CPU store buffers can reorder a `Release` store past a subsequent `Acquire` or `SeqCst` load (StoreLoad reordering on x86-TSO and weakly ordered ARM64). Instead, both sides execute a symmetric **Dekker handshake**:

```text
Requester / Producer                        Active Holder
--------------------                        -------------
1. flag.store(true, SeqCst)                 1. Drain queue / mutate T
2. if let Some(g) = cell.try_claim() {      2. guard.release_seq_cst():
     // won claim: drain ourselves               claimed.store(false, Release);
   }                                             fence(Ordering::SeqCst); // StoreLoad barrier
   // lost claim: walk away                 3. if flag.load(SeqCst) {
                                                 // re-claim and drain
                                               }
```

Crucially, `try_claim` uses `Ordering::SeqCst` on **both success and failure** so a failed `compare_exchange` participates in the `SeqCst` total order, and `ClaimGuard::release_seq_cst` / `SourceGuard::release_seq_cst` pairs a `Release` store with a single `fence(Ordering::SeqCst)` (`StoreLoad` barrier) before re-reading the wakeup flag. Either the requester's `try_claim` observes `claimed == false` and wins, or the holder's post-fence `flag.load(SeqCst)` observes `true` and re-claims.

---

## `DownstreamSlot` and Devirtualized `FastTarget`

[`DownstreamSlot`](../../../euhedral-core/src/generics/downstream_slot.rs) manages the single `LatticeReceiver` of a `LatticeSource` with zero locks and zero per-push atomic reference counting:

- **State triad (`attached`, `complete`, `live`):**
  - `attach(source, receiver)` CASes `attached: false -> true` (`SeqCst`). A second caller loses the CAS and immediately receives `receiver.on_error(Failure::from(AlreadyAttached))` without disturbing the first receiver.
  - If `is_complete()` is already true, `attach` calls `receiver.on_complete()` and returns without storing.
  - Otherwise `attach` writes `UnsafeCell<Option<Arc<dyn LatticeReceiver>>>` and `UnsafeCell<FastTarget>`, stores `live = true` (`SeqCst`), re-checks `complete.load(SeqCst)` (clearing `live` via CAS and calling `on_complete()` if `complete()` raced in between), and calls `receiver.add_upstream(source)`.
  - `complete()` CASes `complete: false -> true` (`SeqCst`) and swaps `live` to `false` (`SeqCst`); whichever side (`attach` or `complete`) transitions `live` from `true` to `false` delivers `on_complete()` **exactly once**.
- **Lifetime & read cost:** Reading `receiver()` or `fast_receiver()` performs a single `live.load(Ordering::Acquire)` and borrows `&Arc<...>` inline. The `Arc` remains in the `UnsafeCell` until `DownstreamSlot` itself drops, ensuring concurrent pushers never dereference freed memory after `complete()`.
- **Concrete fast-path dispatch (`FastTarget`):** At `attach` time, `FastTarget::from_receiver` inspects `LatticeReceiver::fast_receiver_erased()` to downcast built-in `UpstreamInterceptor` and `DefaultExecutor` receivers. `fast_receiver()` returns an opaque `FastReceiverRef` wrapping `FastReceiverKind::{Interceptor, DefaultExec, Custom}`, allowing sources to call `UpstreamInterceptor::push_direct` or `DefaultExecutor::run` directly without `dyn LatticeReceiver` vtable dispatch.

---

## `KeySlot<K>` and `KeyPacing`

[`KeySlot<K>`](../../../euhedral-core/src/generics/key_slot.rs) holds the single reusable control frame (`TypedFrame<K>`) a source pushes to perform non-trivial work on a worker:

- **Single-atomic ownership transfer:** `home: AtomicPtr<FrameHead>` is non-null when the key is at home and null while a worker has it.
  - `take(&self) -> Option<TypedFrame<K>>`: `self.home.swap(null_mut(), Ordering::Acquire)`. Null means the key is already in flight, guaranteeing at most one worker executes the key's work at a time without reading a separate flag.
  - `home(&self, key: TypedFrame<K>)`: called from `K::recycle` after execution; swaps the raw pointer back with `Ordering::AcqRel` (asserting in debug builds that the previous value was null, and dropping any unexpected occupant in release builds so nothing leaks).
  - `home_replacement(&self, key: TypedFrame<K>, disarm)`: if the lattice discards a key frame without running it (for example during `ControlPlaneLattice::clear` or clone close), `K::drop` constructs a replacement and installs it via `compare_exchange(null_mut(), raw, AcqRel, Relaxed)`. If the slot is non-empty, `disarm(&mut key)` clears the replacement's back-pointer before dropping it, terminating replacement chains in `O(1)` without recursion.
- **Blind-poll backoff (`KeyPacing`):** Sources that poll external state without interrupt notifications (device markers, OS queues without readiness wakeups) pair `KeySlot` with `KeyPacing` so empty polls do not push a key frame on every worker visit (which would mark the handle productive and prevent workers from parking):
  - After an empty poll where the monotonic `events` counter has not advanced since `polling(events)`, `empty(events)` opens a time window starting at `BASE_WINDOW` (`16 us`) and doubling on consecutive empty polls (`16, 32, 64, 100 us`) up to `MAX_WINDOW` (`100 us`).
  - Between windows, `request` pushes nothing, marking the upstream handle unproductive so idle workers park cleanly.
  - Any new submission/registration increments `events` (`fresh(events)` returns `true`), or a successful poll calls `found()`, immediately resetting `step = 0` and `not_before = 0` with zero delay. Because `events` is a monotonic counter snapshotted *before* scanning (`polling(events)`) and compared *after* scanning (`empty(events)`), an arrival racing mid-scan never triggers a false backoff window.

---

## `TakeAllStack<N>` and `Owned<T>`

In [`euhedral-data-structures`](../crates/euhedral-data-structures/INDEX.md), used by [`euhedral-graph`](../crates/euhedral-graph/INDEX.md), per-quantum graph execution avoids locks completely (`lock_scanner.rs` forbids even naming `lock` in `stage_graph.rs` and `take_all.rs`):

- **[`TakeAllStack<N>`](../../../euhedral-data-structures/src/sync/take_all.rs):** An intrusive Treiber push stack over caller-pooled nodes (`Linked`), terminated by an atomic whole-list swap (`seal(Sealed)`) to one of two provenance-free sentinels: `DELIVERED` (`1`) or `ABANDONED` (`2`).
  - `push` loops on `compare_exchange_weak(head, node, Release, Acquire)`, returning `Err(sealed)` untouched if the head already holds a sentinel so late subscribers act immediately.
  - `seal` swaps the head to `sentinel(sealed)` with `Ordering::AcqRel` and returns `Taken<N>`, which reads `node.link()` *before* yielding `NonNull<N>` so the caller can immediately recycle yielded nodes. Because individual nodes are never popped one-by-one while open, the stack is immune to ABA bugs without generation tags.
- **[`Owned<T>`](../../../euhedral-data-structures/src/sync/owned.rs):** Wraps `std::cell::UnsafeCell<T>` (or `loom::cell::UnsafeCell<T>` under `--cfg loom`) behind closure-scoped `unsafe fn read` and `unsafe fn write` methods. Closure scoping ensures `loom` observes the exact duration of every plain access and flags any missing `Release`/`Acquire` edge in the surrounding atomic arrival or live-hold counters as a data race.
