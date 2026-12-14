# Concurrency and ownership

This page defines which threads own or access each piece of state in `euhedral-gpu`, inventories every synchronization primitive and memory ordering across the crate, states the refusal contracts and structural safety enforcement points, and provides the verified implementation anchor table. Arrows in the diagram show cross-thread handoff and synchronization boundaries.

## Thread ownership domains

```mermaid
flowchart TB
    Submit["Submitter threads (any worker or caller)"]
    Callback["CUDA driver callback thread (HotScope)"]
    Worker["Lattice worker threads (pull / request)"]
    Cold["Lifecycle and shutdown callers (cold paths)"]

    Submit -->|"SubmitGate shared/exclusive + EventPool reserve/record/pin"| LaneState["CudaQueue (CUstream, LaneRing, SubmitGate)"]
    Submit -->|"ClaimCell brief metadata claim"| CacheState["SharedGraphCache (CacheCore, KeyStates)"]
    Submit -->|"arm_retirement_notify + pending_tx"| RetireState["RetirePool (PointerMpscQueue, PoolShared)"]
    Callback -->|"slot.arrive + ready_tx.offer (no locks, no driver calls, no drops)"| RetireState
    Worker -->|"pull / request + poll_dead_lanes"| RetireState
    Cold -->|"complete / complete_gracefully / Stream::drop / Module::from_source"| LaneState
    Cold -->|"LifecycleMutex (Nvrtc load, kernel limit lookup)"| ColdState["Nvrtc / ModuleInner::limits"]
```

| Thread domain | Allowed operations | Forbidden operations |
|---|---|---|
| Submitter threads (workers or owning source) | Owned `&mut Stream` calls, shared `&Lane` calls (`SubmitGate`), `EventPool` reserve/record/pin/scan, `SharedGraphCache` calls, `retire_into`. | Waiting on GPU completion (`cuStreamSynchronize`), dropping owned `Stream` inside a frame, re-entering a shared lane while holding `ExclusiveSubmitGuard`, taking cold locks. |
| CUDA callback thread (`cuStreamAddCallback`) | Enter `HotScope`, store status in `RetireSlot::arrive`, `RetireEntry::try_dispatch` offering `FrameBox` into unbounded `PointerMpscQueue`, drop `Arc` handles to lightweight metadata. | Any CUDA driver call, any lock (`Mutex` / `LifecycleMutex`), executing or dropping a `FrameBox`, unwinding across FFI. |
| Lattice worker threads | `RetirePool::pull`, `RetirePool::request`, executing `Continuation::execute` (`then` closure and `confirm_retired`), invoking `RetirePoolSpec` readiness hooks. | Blocking waits, dropping owned `Stream` (hand stream back to owning source or recover via dead-letter `Continuation::take`). |
| Lifecycle and shutdown callers (cold paths) | Opening/dropping `CudaGpu`, `CudaStream`, `CudaQueue`, `CudaGraph`, `CudaModule`, `Nvrtc::shared`, `Module::from_source`/`from_image`, `Kernel::occupancy`, `RetirePool::complete` / `complete_gracefully`. | Calling `Frame::execute` / `do_finally` / `recycle` outside `euhedral-core`. |

## Synchronization inventory

Every shared atomic, cell, queue, and lock across `euhedral-gpu/src/`:

| Module / Type | Primitive | Ordering / Role | Hot or cold |
|---|---|---|---|
| `event_pool/pool.rs` (`EventPool`) | `FreeIndexStack` (`free`), `next_seq: AtomicU64`, `issued: AtomicU64`, `done: AtomicU64`, `active_slot: [AtomicU32]`, `active_seq: [AtomicU64]` | `next_seq.fetch_add(1, AcqRel)` chains wrap-around writes; `active_slot` Relaxed + `active_seq` Release publish mapping; `issued.fetch_max(..., Release)` / Acquire load; `done` CAS `AcqRel` / `Acquire` elects the unique scanner that drops the pool's owner ref. | Hot (lock-free) |
| `event_pool/slot.rs` (`EventSlot`) | `seq: AtomicU64`, `refs: AtomicU64` | `publish`: `seq` Relaxed then `refs = 1` Release. `try_acquire`: `refs` CAS `AcqRel`/`Acquire` while `refs > 0`, then verify `seq` Relaxed. `release`: `refs.fetch_sub(1, AcqRel) == 1` returns slot to `FreeIndexStack`. | Hot (lock-free) |
| `lanes/submit_gate.rs` (`SubmitGate`) | `state: AtomicU32` (bit 31 exclusive, bits `0..=30` shared count), `waiting: AtomicU32` | Shared enter: `state` CAS `Acquire`/`Relaxed` when `waiting == 0`; `SharedSubmitGuard::drop`: `state.fetch_sub(1, Release)`. Exclusive enter: `waiting.fetch_add(1, AcqRel)` (`WaitingGuard` drops with `fetch_sub(1, Release)`), `state` CAS `0 -> EXCLUSIVE_BIT` `Acquire`/`Relaxed`; `ExclusiveSubmitGuard::drop`: `state.store(0, Release)`. | Hot (atomic gate, zero `unsafe`) |
| `lanes/poison.rs` (`Poison`) | `cause: AtomicPtr<GpuError>` | First fault wins `compare_exchange(null, boxed, AcqRel, Acquire)`; readers load `Acquire`. Freed only in `Drop` (`&mut self`). | Hot (lock-free) |
| `graph_cache/shared.rs` (`SharedGraphCache`) | `state: ClaimCell<SharedState>`, `enabled: AtomicBool`, `replay_as_recorded: AtomicBool` | `ClaimCell` + `await_while` guards short in-memory metadata updates only; all device calls, `retain` predicates, and `G::Graph` drops run outside the guard. Flags use `Relaxed`. | Hot (atomic claim) |
| `retire/pool.rs` (`PoolShared`, `RetireEntry`, `RetirePool`) | `lifecycle: AtomicU64`, `active_offers: AtomicU32`, `armed: AtomicBool`, `dispatched: AtomicBool`, `frame: ClaimCell<Option<FrameBox>>`, `ready_tx`/`ready_state` (`PointerMpscQueue` + `ClaimCell`), `pending_tx`/`pending_state` (`MpscQueue` + `ClaimCell`), `downstream: DownstreamSlot` | Two `SeqCst` Dekker handshakes (detailed below); `dispatched.swap(true, AcqRel)` guarantees single delivery/abandonment; `in_flight` uses CAS/sub `AcqRel` (`SeqCst` when setting `COMPLETE_BIT`); `ready_state`/`pending_state` use `try_claim` on hot worker paths and `claim_blocking` only in `complete()`. | Hot callback & worker; cold `complete()` |
| `cuda/module.rs` (`ModuleInner`, `Limit`) | `limits: LifecycleMutex<HashMap<String, Arc<Limit>>>`, `Limit::{bytes: AtomicU32, known: AtomicBool}` | Cold kernel lookup (`Module::kernel` / `kernel_with`) holds `LifecycleMutex` to configure per-function dynamic shared opt-in; hot launch reads `Limit` via `Acquire` (paired with `Release` stores) with zero locks. | Cold lock; hot atomic read |
| `cuda/nvrtc.rs` (`Nvrtc`) | `LOADED: OnceLock<Arc<Nvrtc>>`, `LOADING: LifecycleMutex<()>` | First load takes `LifecycleMutex` inside `HotScope::leave()`; subsequent calls read `OnceLock` with one acquire load and no lock. | Cold only |
| `module_cache.rs` | `STORES: AtomicU64` | `Relaxed` counter for unique temp-file suffixes during atomic rename on cold module compilation. | Cold only |
| `fake/` (`FakeGpu`, `FakeModule`) | `Mutex` (exempt in `lock_scanner.rs`) and thread-local `EXCLUSIVE_LANES` | Models physical GPU hardware serialization in the deterministic test backend; `EXCLUSIVE_LANES` detects same-thread re-entry under exclusive lane access. | Test backend only |

### Key ordering handshakes

1. **Callback vs. enrollment Dekker handshake (`retire/pool.rs`):**
   - Callback thread (`RetireEntry::notify`): writes `slot.arrive(status)` -> `fence(Ordering::SeqCst)` -> reads `armed.load(Ordering::Acquire)`. If `armed` is `true`, calls `try_dispatch()`.
   - Enrolling thread (`retire_into_with`): stores `frame`, offers `entry` to `pending_tx`, stores `armed.store(true, Ordering::Release)` -> `fence(Ordering::SeqCst)` -> checks `entry.slot.arrived() || pool.lanes.is_dead()`. If either is true, claims `dispatched` and offers `frame` to `ready_tx`.
   - The paired `SeqCst` fences guarantee that if the callback finishes before `armed` is visible, the enroller sees `slot.arrived()`, and if the enroller finishes before `slot.arrive` is visible, the callback sees `armed == true`. Neither side can miss the other.

2. **Offer vs. forced completion Dekker handshake (`retire/pool.rs`):**
   - Producer (`RetireEntry::try_dispatch` and `retire_into_with` enrollment): increments `active_offers.fetch_add(1, Ordering::SeqCst)` (released by `OfferGuard` with `Release`), then checks `lifecycle.load(Ordering::SeqCst) & COMPLETE_BIT`. If set, aborts without offering.
   - Shutdown (`RetirePool::complete`): sets `lifecycle.fetch_or(COMPLETE_BIT, Ordering::SeqCst)`, then `await_while(|| active_offers.load(Ordering::SeqCst) != 0)` before running `drain_and_abandon()`.
   - The paired `SeqCst` StoreLoad barriers guarantee that every thread either observes `COMPLETE_BIT` before touching `ready_tx`/`pending_tx` or is waited on by `complete()` before the final drain runs, so no frame can ever be stranded in a queue after `complete()` finishes.

3. **`SubmitGate` release-sequence ordering (`lanes/submit_gate.rs`):**
   - `SharedSubmitGuard::drop` releases with `state.fetch_sub(1, Ordering::Release)` and `ExclusiveSubmitGuard::drop` releases with `state.store(0, Ordering::Release)`.
   - `enter_exclusive` and `enter_shared` acquire with `Ordering::Acquire` on `state` CAS. Every operation issued under a preceding guard happens-before the next conflicting guard enters.

## Refusal contracts and structural safety enforcement

Every boundary validates inputs upfront and leaves caller inputs and state untouched on refusal:

- **`EventPool::new(slots)`**: refuses `0` or `> FreeIndexStack::MAX_CAPACITY` with `Err(GpuError::Invalid)`. `EventPool::reserve`: returns `Err(GpuError::Busy)` after one scan with no sequence consumed.
- **`Lane::submit_marked_after(waits, f)`**: validates every marker and reserves a marker slot before enqueuing any waits or calling `f`; `Err(Invalid)` or `Err(Busy)` leaves zero waits and zero work on the lane.
- **`Graph::replay_on(lane, waits, hold)`**: validates every wait before touching `lane` or `hold`; error leaves `hold` unchanged.
- **`SubmitGate::try_enter_shared` / `try_enter_exclusive`**: returns `None` without mutating `state` or `waiting` when contended.
- **`SharedGraphCache::with_capacity_age_out_and_eviction`**: refuses `failed_age_out_uses == 0` with `Err(GpuError::Invalid)`. `CacheCore::insert` / `return_instance` / `fill_reservation` return `Err(graph)` untouched on refusal.
- **`RetirePoolSpec::with_chunk_size`**: refuses `0` or `> MAX_SIZE` with `Err(GpuError::Invalid)`. `retire_into` / `retire_into_with`: refuses foreign streams, closing/completed pools, or failed arming by returning `(stream, state, error)` untouched in `Err(RetireError)`. `RetirePool::on_complete`: refuses duplicate registration by returning `Err(callback)` untouched. `RetirePool::pull` with `demand == 0` returns `0` with no side effects.
- **`Kernel::occupancy`**: refuses `block_threads == 0` or `> i32::MAX` with `Err(GpuError::Invalid)`. `LaneEnqueue::copy_pitched_on_device`: refuses `pitch < row_bytes` or overflowing spans with `Err(GpuError::Invalid)`.

Structural safety enforcement points in code and tooling:

| Guarantee | Enforcement mechanism |
|---|---|
| Single-owner stream exclusivity and non-reentrancy | `&mut self` on `Stream` methods (`compile_fail` doctest in `api/stream.rs`). |
| Lent raw driver stream cannot escape closure or thread | `RawStream<'a, R>` carries `PhantomData<(&'a (), *const ())>` (`!Send + !Sync`, `compile_fail` doctests in `api/stream.rs`). |
| Zero `unsafe` in coordination primitives | `#![forbid(unsafe_code)]` on `lanes/submit_gate.rs` and `retire/mod.rs`; `#![cfg_attr(not(all(loom, test)), forbid(unsafe_code))]` on `event_pool/mod.rs`. |
| Zero hot-path locks and no disallowed waits/spawns | `clippy.toml` and `euhedral-core/tests/lock_scanner.rs` (`LIFECYCLE` allow reasons only; `HotScope::enter()` on CUDA callbacks). |
| Frame lifecycle methods called only by `euhedral-core` | `clippy.toml` and `lock_scanner.rs` ban `execute`, `do_finally`, `do_finally_with_error`, and `recycle` outside `euhedral-core`. |
| Strict downward-only crate layering | `tests/layering.rs` checks every workspace manifest. |
| Shared-lane exclusive reentrancy caught in GPU-less runs | Thread-local `FakeExclusiveGuard` in `fake/lane.rs` panics deterministically on re-entry. |

## Verified implementation anchors

| Architectural concept | Source path |
|---|---|
| Crate root and public re-exports | [euhedral-gpu/src/lib.rs](../../euhedral-gpu/src/lib.rs) |
| Backend-neutral traits (`Gpu`, `Stream`, `Lane`, `Sequence`, `Graph`, `Module`, `Kernel`) | [euhedral-gpu/src/api/](../../euhedral-gpu/src/api/mod.rs) |
| Typed kernel arguments and launch geometry | [euhedral-gpu/src/args.rs](../../euhedral-gpu/src/args.rs) |
| Unified error enum (`GpuError`) | [euhedral-gpu/src/error.rs](../../euhedral-gpu/src/error.rs) |
| Lock-free marker event pool (`EventPool`, `EventSlot`, `SlotReservation`, `EventPin`) | [euhedral-gpu/src/event_pool/](../../euhedral-gpu/src/event_pool/mod.rs) |
| Graph caches, `CacheCore`, `KeyStates`, `EvictionPolicy`, `LruEviction`, `LfuEviction` | [euhedral-gpu/src/graph_cache/](../../euhedral-gpu/src/graph_cache/mod.rs) |
| `SharedLanes`, `SubmitGate`, `Poison`, `GraphHold`, `Kept`, `SpanBook` | [euhedral-gpu/src/lanes/](../../euhedral-gpu/src/lanes/mod.rs) |
| Callback-fed `RetirePool`, `RetirePoolSpec`, `RetireNotify`, `Continuation`, `Retirements` | [euhedral-gpu/src/retire/](../../euhedral-gpu/src/retire/mod.rs) |
| Sequence shape fingerprinting (`Fingerprint`, `ShapeHasher`) | [euhedral-gpu/src/shape.rs](../../euhedral-gpu/src/shape.rs) |
| Disk module cache (`ModuleCache`, `CacheKey`) | [euhedral-gpu/src/module_cache.rs](../../euhedral-gpu/src/module_cache.rs) |
| TMA descriptor validation (`TensorMap`, `TiledMap`) | [euhedral-gpu/src/tensor_map.rs](../../euhedral-gpu/src/tensor_map.rs) |
| CUDA backend (`CudaGpu`, `CudaStream`, `CudaQueue`, `CudaGraph`, `CudaModule`, `Nvrtc`, `TexObject`) | [euhedral-gpu/src/cuda/](../../euhedral-gpu/src/cuda/mod.rs) |
| Deterministic fake backend (`FakeGpu`, `FakeContext`, `FakeQueue`, `FakeGraph`, `FakeModule`) | [euhedral-gpu/src/fake/](../../euhedral-gpu/src/fake/mod.rs) |

This page omits application setup recipes and public configuration defaults. See [`euhedral-gpu/README.md`](../../euhedral-gpu/README.md) and [system architecture](01-system-architecture.md).
