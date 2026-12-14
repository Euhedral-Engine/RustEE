# Retirement and faults

This page explains how GPU retirements flow from backend callbacks into `ControlPlaneLattice` workers through `RetirePool`, how forced and graceful shutdown work, how device faults propagate via `Poison` and `LanePool::declare_dead`, and how primary-context teardown and reopen work. Arrows in the sequence diagram show callback and frame movement. Arrows in the state diagram show `RetirePool` lifecycle transitions.

## Callback-fed pullable `RetirePool`

`RetirePool<S, T = ()>` (`euhedral-gpu/src/retire/`, `#![forbid(unsafe_code)]`) is a direct `LatticeSource` (`Send + Sync`) configured with `RetirePoolSpec` and constructed via `RetirePool::attached(&lattice, spec)`, `RetirePool::unattached(spec)`, or `RetirePool::new(lanes)`.

Key types:
- **`RetireNotify` and `SlotNotify`:** Narrow callback trait invoked once by the backend with a status code (`0` on success, non-zero backend error code on fault, or `POISONED_STATUS`). `SlotNotify` adapts an `Arc<RetireSlot>` to `RetireNotify`.
- **`retire_into` and `retire_into_with`:** Arm a retirement on an owned `Stream` via `Stream::arm_retirement_notify`. The stream (and optional caller state `T`) moves by value into a `Parcel<S, T>` inside a `Continuation<S, T>` frame, so the worker that later runs the continuation owns the stream and its kept values. Refusals (stream outside `pool.lanes()`, closing or completed pool, or arm failure) leave nothing armed and return `(stream, state, error)` untouched inside `Err(RetireError)`.
- **`Retirements`:** Single-owner (`&mut self`) monotonic per-stream retirement sequence counter (`0, 1, 2, ...`).
- **`RetirePoolSpec`:** Configures `lanes: Arc<LanePool>`, optional `with_readiness(check)` invoked on worker `pull` / `request` visits (to poll device health and call `LanePool::declare_dead`), optional default `with_dead_letters(handle)`, and `with_chunk_size(frames)` (default `DEFAULT_RETIRE_CHUNK_SIZE`, refusing `0` or values above `MAX_SIZE`).

## Driver callback discipline

On CUDA, `euhedral-gpu` requires and uses `cuStreamAddCallback` (missing symbol fails load cleanly with `GpuError::Load("libcuda: no cuStreamAddCallback")`) instead of `cuLaunchHostFunc`:
- `cuStreamAddCallback` passes `CUresult status` and is invoked by the driver even when preceding stream or context work faulted.
- `cuLaunchHostFunc` carries no `CUresult` and is silently skipped by the driver on a sticky context error, which would hang waiting callers indefinitely.

Every CUDA retirement callback (`trampoline_slot` and `trampoline_notify` in `euhedral-gpu/src/cuda/retire.rs`) enters `HotScope::enter()`, catches panics so none cross into the driver, and obeys strict callback discipline:
- **Zero CUDA driver calls** (forbidden inside stream callbacks).
- **Zero locks** (neither `Mutex` nor `LifecycleMutex`).
- **Zero frame execution or frame drops** on the driver thread.

For `RetirePool`, `RetireEntry::notify(status)` stores the status into its `Arc<RetireSlot>`, runs a `SeqCst` fence, checks `armed`, and calls `try_dispatch()`, which claims the `FrameBox` once and offers it into the pool's unbounded `PointerMpscQueue<FrameBox>` (`ready_tx`). Because `PointerMpscQueue` is unbounded, `offer` always succeeds and never drops the frame on the callback thread.

```mermaid
sequenceDiagram
    participant Caller as "Caller / Worker"
    participant Stream as "Owned Stream"
    participant Driver as "CUDA Callback Thread"
    participant Pool as "RetirePool (ready_tx / pending_tx)"
    participant Worker as "Lattice Worker"

    Caller->>Stream: retire_into(stream, &pool, dead_letters, then)
    Stream->>Driver: cuStreamAddCallback(trampoline_notify, RetireEntry)
    Caller->>Pool: Store Continuation frame, publish pending_tx, armed = true
    Driver->>Pool: notify(status) -> slot.arrive(status), offer(frame) to ready_tx
    Worker->>Pool: pull(consumer, stop, demand) or request(demand)
    Pool-->>Worker: Deliver Continuation frame, decrement in_flight
    Worker->>Worker: Continuation::execute -> then(stream, ticket, &pool)
    Worker->>Stream: stream.confirm_retired(ticket) [releases Kept buffers]
```

## Lifecycle, `pull`/`request`, and shutdown

`RetirePool` encodes its lifecycle and in-flight count in a single `AtomicU64`:
- Bit 63 (`COMPLETE_BIT`): pool has completed; no further frames will be delivered.
- Bit 62 (`GRACEFUL_BIT`): graceful drain requested; new `retire_into` calls are refused.
- Bits `0..=61` (`IN_FLIGHT_MASK`): count of armed or ready continuations not yet delivered or abandoned.

```mermaid
stateDiagram-v2
    [*] --> Open: "attached / unattached / new"
    Open --> Closing: "complete_gracefully() when in_flight > 0"
    Open --> Complete: "complete_gracefully() when in_flight == 0"
    Open --> Complete: "complete() or Drop"
    Closing --> Complete: "last in_flight delivered -> complete_and_fire()"
    Closing --> Complete: "complete() escalates and abandons remaining"
    Complete --> [*]
```

- **`pull(consumer, stop, demand)`:** Returns `0` immediately on `demand == 0` or `is_complete()`. Runs `poll_dead_lanes()` (invoking any readiness hook and dispatching pending entries if `lanes.is_dead()`). Takes from `ready_state` (`peeked` first, then `ready_tx`'s consumer). Before delivering a frame, checks `stop(&frame)`; if `stop` returns `true`, stores the frame back in `peeked` at the head of the pool and stops without dropping or reordering it.
- **`request(demand)`:** Runs `poll_dead_lanes()` and pushes ready frames (starting with `peeked`) through `DownstreamSlot::fast_receiver()`.
- **`complete_gracefully()`:** Atomically sets `GRACEFUL_BIT` (and `COMPLETE_BIT` immediately if `in_flight == 0`). Already-armed retirements continue draining normally through `pull` and `request`. When the final `InFlightGuard` decrements `in_flight` to `0`, `leave_in_flight()` sets `COMPLETE_BIT` and calls `downstream.complete_and_fire()`.
- **`complete()`:** Atomically sets `COMPLETE_BIT`, marks downstream complete, waits for `active_offers` to reach `0` (so no racing callback or enrollment can leave a frame behind), claims `pending_state` and `ready_state`, marks every unrun `Continuation` stranded, decrements `in_flight`, drops each frame under `catch_unwind`, and fires `on_complete` once synchronously after abandonment completes. Escalates cleanly if `complete_gracefully()` is already active.
- **`on_complete(callback)`:** Registers a one-shot completion callback via `DownstreamSlot`. Invokes immediately if already complete, refuses duplicate registration by returning `Err(callback)` untouched, and catches panics without unwinding into workers.
- **Dead-letter surrender and leak-for-safety:** When an unrun `Continuation<S, T>` drops:
  - If a `DeadLetterHandle` is configured (per-call or from `RetirePoolSpec::with_dead_letters`), it sends the continuation with `DeadLetterReason::SourceCompleted`. The dead-letter handler downcasts to `Continuation<S, T>` and calls `take()` to recover `(stream, state)` so it can hand the stream back to its owner rather than dropping it on a worker. If `try_send` refuses the letter, `Continuation::drop` forgets the letter rather than dropping the stream on a worker.
  - If no `DeadLetterHandle` is configured and the continuation was stranded by `complete()` before its retirement arrived (`self.stranded && !parcel.slot.arrived()`), `Continuation::drop` forgets the parcel rather than blocking on unfinished device work.

## Fault isolation, `Poison`, and context reopen

Hardware faults are values, never panics on the lattice:

- **Sticky `Poison` (`euhedral-gpu/src/lanes/poison.rs`):** Lock-free once-set `AtomicPtr<GpuError>`. The first device fault (illegal address, launch failure, uncorrectable ECC/NVLink, or unrecoverable event query error) wins via CAS and is normalized to `GpuError::Fault { call: "device work", code, name }`. Once poisoned:
  - Later submissions fail fast with `Err(GpuError::Poisoned(cause))`.
  - `Timeline::completed()` reports `issued()`, so no frame waiting on a marker is stranded.
  - Armed retirements report `GpuError::Poisoned(cause)` (or `GpuError::Call` for non-sticky driver errors where the device remains intact).
  - Recovery from a sticky CUDA context fault requires a new OS process.
- **Cross-lane fault release (`LanePool::declare_dead`):** A retirement waiting behind a marker of another lane that faulted may never receive a callback. Callers run a health check (for example in `RetirePoolSpec::with_readiness` or a `WorkPool` readiness closure) that queries lane timelines (`Timeline::completed`, which poisons the device on failed `cuEventQuery`) and calls `LanePool::declare_dead()` once `gpu.poisoned()` is set. `declare_dead` marks the shared `FailureDomain` dead across all pool views (`SharedLanes::pool`, `SharedLanes::queues`, and any other pool over the same `Device`). `RetirePool::poll_dead_lanes` dispatches pending entries whose `RetireSlot::status()` is `None` as `POISONED_STATUS`, which `confirm_retired` reports as `GpuError::Poisoned(cause)` (if a cause was recorded) or `GpuError::DeclaredDead` (if none was recorded).
- **Primary-context release and reopen:** `CudaGpu` and `euhedral-memory` share one `Arc<Device>` holding the CUDA primary context; `Driver::shared()` and `Nvrtc::shared()` hold no context. Dropping holders outward-in -- complete sources (`RetirePool`, `WorkPool`, `StageGraph`), drop streams/lanes/pools/movers, return blocks and drop memory backends, drop kernels/modules/graphs/caches/`DeferredCalls`, then drop `CudaGpu` and any remaining `Arc<Device>` -- releases the primary context cleanly so `Driver::primary_context_active(ordinal)` returns `false` and the device can be reopened in the same process. The one case that retains the context for the process lifetime is an unrun `Continuation` whose stream was intentionally leaked by `Continuation::drop` (stranded before arrival with no dead-letter handle, or refused by a full dead-letter channel).

## Implementation anchors

- [retire/mod.rs](../../euhedral-gpu/src/retire/mod.rs), [retire/notify.rs](../../euhedral-gpu/src/retire/notify.rs), [retire/continuation.rs](../../euhedral-gpu/src/retire/continuation.rs), and [retire/pool.rs](../../euhedral-gpu/src/retire/pool.rs): `RetireNotify`, `SlotNotify`, `Continuation`, `Parcel`, `RetireError`, `RetirePool`, `RetirePoolSpec`, `Retirements`, `retire_into`, and `retire_into_with`.
- [cuda/retire.rs](../../euhedral-gpu/src/cuda/retire.rs): `cuStreamAddCallback` trampolines (`trampoline_slot`, `trampoline_notify`), `arm_slot`, and `arm_notify`.
- [lanes/poison.rs](../../euhedral-gpu/src/lanes/poison.rs) and [cuda/mod.rs](../../euhedral-gpu/src/cuda/mod.rs): `Poison`, `is_fault`, `note_fault`, and `note_unrecoverable`.
- [cuda/stream.rs](../../euhedral-gpu/src/cuda/stream.rs) and [cuda/lane.rs](../../euhedral-gpu/src/cuda/lane.rs): `confirm_retired`, `Timeline::failure_domain`, and stream drop synchronization.

This page omits the complete atomic ordering inventory and structural safety checks. See [concurrency and ownership](05-concurrency-and-ownership.md).
