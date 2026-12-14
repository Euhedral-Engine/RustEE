# Lanes and events

This page explains the two stream ownership models (owned `Stream` vs. shared `Lane`), how `SubmitGate` coordinates concurrent and exclusive submissions on a shared lane, and how `EventPool` manages reusable marker events and cross-lane waits without locks or skipped sequence numbers. Arrows in the sequence diagrams show call and state-transition order. Arrows in the flowchart show slot ownership movement.

## Owned `Stream` vs. shared `Lane`

Every stream opened by `Gpu::open_lanes`, `Gpu::open_lanes_at`, or `open_shared_lanes` separates read-only timeline inspection (`Timeline`, `Send + Sync`) from submission:

| Property | Owned `Stream` (`CudaStream`, `FakeStream`) | Shared `Lane` (`CudaQueue`, `FakeQueue`) |
|---|---|---|
| Threading and receiver | `Send + !Sync`. Every enqueuing, marking, span, and retirement method takes `&mut self`. Re-entry inside `submit` is rejected at compile time. | `Send + Sync`. `submit`, `submit_marked`, `submit_marked_after`, `submit_held`, `mark`, and `LaneControl` take `&self`. |
| Pool opening | `gpu.open_lanes` / `gpu.open_lanes_at` returns `(Arc<LanePool>, Vec<Stream>)` or `Vec<Stream>`. Cannot be reopened on an existing lane once opened or dropped. | `open_shared_lanes` returns `SharedLanes<L>` (`pool: Arc<LanePool<L>>`, `queues: Arc<LanePool>` sharing one failure domain), or `stream.shared()` yields `Arc<Lane>`. Use for multi-worker or overlapping-session access. |
| Host buffer retention | `Enqueue::keep` stores values in a single-owner `Kept` FIFO (`PlainQueue`) released by `confirm_retired(ticket)`. | Keeps no buffers on the lane. Callers retain values in a `GraphHold` (`submit_held`, `replay_on`) and release them once the work retires. |
| Timed spans | `span_begin`, `span_end`, `span_poll`, `span_cancel` backed by `SpanBook` (`IndexPool`). | Not exposed on shared lanes (spans require single-owner open/close pairing). |
| Submission ordering | Single owner submits directly; closures are strictly contiguous on the stream. | Plain operations run concurrently under `SharedSubmitGuard`; waits + graph launch and `raw_stream()` serialize under `ExclusiveSubmitGuard`. |

Cross-lane device waits (`await_marker`, `submit_marked_after`, `replay_on`) require both streams to belong to the same opening call (`QueueId` membership check). Markers from another opening call -- even on the same device -- or from a foreign host-advanced `Timeline` (which has no GPU event) are refused with `Err(GpuError::Invalid)`: order behind host-advanced timelines on the host (such as `EdgeKind::Completion` in `StageGraph`), or open external GPU library lanes in the same call and lend them via `LaneStream::raw_stream()`.

`Lane::submit_marked` and `Lane::submit_marked_after(waits, f)` validate every marker in `waits` and reserve a marker slot from `EventPool` before enqueuing any waits or running `f`. On `Err(GpuError::Invalid)` or `Err(GpuError::Busy)`, the lane is untouched and `f` never runs.

## `SubmitGate` on shared lanes

Under multi-threaded submission to a single CUDA stream, `cuGraphLaunch` can overtake a `cuStreamWaitEvent` enqueued immediately before it on the same thread if peer threads concurrently submit to that stream, and external library calls borrowing the raw stream must not interleave with unrelated work or waits.

Rather than allocating private fork streams and per-replay fork/join events (which require stream pools, extra synchronization events, and leak-on-join-failure paths), each `CudaQueue` guards its `CUstream` directly with a writer-prioritized shared/exclusive atomic `SubmitGate` (`euhedral-gpu/src/lanes/submit_gate.rs`, zero `unsafe`):

- **Shared path (`SharedSubmitGuard`):** Plain kernel launches, copies, memsets, `mark()`, `LaneControl::await_marker`, `arm_slot`, `arm_notify`, and `link_real` take short shared guards and execute concurrently across worker threads.
- **Exclusive path (`ExclusiveSubmitGuard`):**
  1. `CudaGraph::replay_on` holds an exclusive guard across all cross-lane `cuStreamWaitEvent` calls and `cuGraphLaunch` on `lane.raw`.
  2. `CudaQueue::submit_marked_after` pre-acquires an exclusive guard whenever `waits` is non-empty, holding it across the wait calls, the submission closure `f`, and the trailing marker record.
  3. `LaneStream::raw_stream()` lazily acquires an exclusive guard inside the submission closure and holds it until the closure returns, lending `RawStream<'_, CuStream>` (`!Send`, confined to the closure and calling thread) directly to the library call.
- **Writer priority:** Waiting exclusive callers increment `waiting`, which blocks new `enter_shared` / `try_enter_shared` entries until active holders drain and the exclusive caller finishes. Continuous bursts of plain launches cannot starve graph replays or library calls.
- **Non-reentrancy rule:** Once a thread holds exclusive access on a shared lane (inside `submit_marked_after` with non-empty `waits`, or after calling `raw_stream()`), it must not re-enter the same lane (`submit*`, `mark`, `await_marker`, `replay_on`, or `SharedGraphCache::run*`) before the closure returns. Re-entering deadlocks on `CudaQueue` and panics deterministically on `FakeQueue` via `FakeExclusiveGuard`. Callers pairing `SharedGraphCache` with cross-lane waits pass empty waits to `submit_marked` and pass `waits` into `SharedGraphCache::run_after`.

```mermaid
sequenceDiagram
    participant W1 as "Worker 1 (plain launch)"
    participant W2 as "Worker 2 (replay_on with waits)"
    participant Gate as "SubmitGate (state, waiting)"
    participant Stream as "lane.raw (CUstream)"

    W1->>Gate: enter_shared() -> state: 0 -> 1
    W1->>Stream: cuLaunchKernel (concurrent)
    W2->>Gate: enter_exclusive() -> waiting: 0 -> 1 (blocks new shared)
    W1-->>Gate: drop SharedSubmitGuard -> state: 1 -> 0
    Gate-->>W2: CAS state: 0 -> EXCLUSIVE_BIT, waiting: 1 -> 0
    W2->>Stream: cuStreamWaitEvent(waits...)
    W2->>Stream: cuGraphLaunch(exec)
    W2-->>Gate: drop ExclusiveSubmitGuard -> state: 0
```

## Lock-free `EventPool` and marker lifecycle

Each CUDA stream preallocates `StreamOptions::markers` non-timing events (`256` default) indexed `0..capacity` and coordinates them through the public lock-free `EventPool` (`euhedral-gpu/src/event_pool/`):

- **Free slot storage (`FreeIndexStack`):** Free slot indices live in a lock-free `FreeIndexStack` (`euhedral-data-structures`).
- **Pre-work reservation without sequence holes (`SlotReservation`):** `EventPool::reserve(scan)` pops one free slot index. If the stack is empty, it invokes `scan` once to reclaim completed events and retries once; if still empty, it returns `Err(GpuError::Busy)` with no side effects. Sequence numbers (`1, 2, 3, ...`) are allocated only inside `SlotReservation::record` after the backend `cuEventRecord` succeeds. Dropping, canceling, or failing a reservation returns the slot to `FreeIndexStack` immediately without consuming a sequence number, so there are never skipped holes in the sequence space.
- **Reference-counted slots (`EventSlot`):** Each slot stores `(seq, refs)`. While free or held by a `SlotReservation`, `refs == 0`. Publishing a recorded sequence stores `seq`, raises the pool's owner reference (`refs = 1` with `Release`), writes `active_slot[ring_idx]` and `active_seq[ring_idx]` (`Release`), and advances `issued` via `fetch_max` (`Release`).
- **Ordered completion scan (`EventPool::scan`):** `Timeline::completed()` (and `reserve` on full) scans strictly in order from `done + 1` up to the `issued` snapshot at entry. For each sequence, the scanner acquires a temporary `EventPin` (`refs` CAS while `refs > 0`) before invoking `query(slot)` (`cuEventQuery`). On `EventQuery::Pending`, the scan stops. On `EventQuery::Failed(code)`, the scan returns `Some(code)` immediately and the CUDA backend poisons the device. On `EventQuery::Done`, only the unique scanner winning the `done` CAS (`value - 1 -> value`, `AcqRel`) drops the pool's owner reference.
- **Cross-lane awaits (`EventPin`):** `CudaQueue::await_now` checks if `marker.value <= other.pool.done()` (after one scan on `other`). If still pending, it calls `other.pool.pin(marker.value)` to obtain an `EventPin` that holds `refs > 0` across `cuStreamWaitEvent`. While pinned, `done()` and all other free slots keep making progress; the pinned slot returns to `FreeIndexStack` as soon as the final reference (`refs: 1 -> 0`) drops.

```mermaid
flowchart LR
    Free["FreeIndexStack (refs = 0)"] -->|"reserve() -> pop"| Res["SlotReservation (exclusive, no seq yet)"]
    Res -.->|"cancel(), drop, or record Err"| Free
    Res -->|"record() Ok -> assign seq, refs = 1"| Live["Live EventSlot (active_seq / active_slot)"]
    Live <-->|"pin() / scan() -> refs + 1 / - 1"| Pinned["EventPin (slot protected during query or cuStreamWaitEvent)"]
    Live -->|"scan() Done CAS winner -> owner refs - 1"| Reclaim{"refs == 0?"}
    Pinned -->|"drop last EventPin -> refs - 1"| Reclaim
    Reclaim -->|"yes"| Free
    Reclaim -->|"no (pins still active)"| Pinned
```

Solid arrows show normal slot lifecycle transitions. The dashed arrow shows early release on cancellation or recording failure without consuming a sequence number.

## Implementation anchors

- [lanes/submit_gate.rs](../../euhedral-gpu/src/lanes/submit_gate.rs): `SubmitGate`, `SharedSubmitGuard`, and `ExclusiveSubmitGuard`.
- [lanes/shared.rs](../../euhedral-gpu/src/lanes/shared.rs): `open_shared_lanes` and `SharedLanes`.
- [lanes/kept.rs](../../euhedral-gpu/src/lanes/kept.rs), [lanes/hold.rs](../../euhedral-gpu/src/lanes/hold.rs), and [lanes/spans.rs](../../euhedral-gpu/src/lanes/spans.rs): `Kept`, `GraphHold`, `Span`, and `SpanBook`.
- [event_pool/mod.rs](../../euhedral-gpu/src/event_pool/mod.rs), [event_pool/pool.rs](../../euhedral-gpu/src/event_pool/pool.rs), and [event_pool/slot.rs](../../euhedral-gpu/src/event_pool/slot.rs): `EventPool`, `EventQuery`, `SlotReservation`, `EventPin`, and `EventSlot`.
- [cuda/stream.rs](../../euhedral-gpu/src/cuda/stream.rs), [cuda/lane.rs](../../euhedral-gpu/src/cuda/lane.rs), and [cuda/enqueue.rs](../../euhedral-gpu/src/cuda/enqueue.rs): `LaneRing`, `CudaQueue`, `CudaStream`, `CudaEnqueue`, and `SubmitGate` integration.
- [fake/lane.rs](../../euhedral-gpu/src/fake/lane.rs): `FakeQueue`, `FakeExclusiveGuard`, and deterministic reentrancy panic.

This page omits graph capture, graph caching, eviction policies, and retirement delivery. See [graph capture and cache](03-graph-capture-and-cache.md), [retirement and faults](04-retirement-and-faults.md), and [concurrency and ownership](05-concurrency-and-ownership.md).
