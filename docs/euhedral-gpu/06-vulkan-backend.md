# Vulkan backend

This page describes the architecture, lifecycles, and invariants of `euhedral-gpu`'s `vulkan` module (`feature = "vulkan"`): `VulkanGpu` queue gating, timeline semaphores and non-blocking retirement polling, timestamp spans, non-serializing barriers, pinned and unpinned transfers with `CopyBackQueue` and `FillPatternLut`, SPIR-V compute pipelines, pre-recorded `VulkanGraph` execution, deferred non-blocking teardown, and sticky device-loss handling. Each diagram states what its arrows represent.

## `VulkanGpu`, queue-gate deduplication, and raw handle lending

`VulkanGpu` (`Send + Sync`) wraps an `Arc<VulkanDevice>` from `euhedral-memory` through either `VulkanGpu::open(ordinal, options)` or `VulkanGpu::from_device(device, options)`. At construction, `VulkanGpu` initializes:

- **Synchronization2 dispatch:** Uses Vulkan 1.3 core entry points when `VulkanFeatureSupport::synchronization2_core` is true, or loads `ash::khr::synchronization2::Device` on Vulkan 1.2 devices.
- **Per-physical-`vk::Queue` `SubmitGate` deduplication:** Iterates every compute and transfer queue on `VulkanDevice` and creates one `Arc<SubmitGate>` per distinct `vk::Queue` handle (`queue_gates`, exposed via `VulkanGpu::submit_gate(queue)`). Multiple `VulkanQueue` lanes can map onto one physical `vk::Queue` (round-robin across `compute_queue_count()`), and each lane acquires its own `lane_gate` for command-pool access and the shared physical queue's `SubmitGate` only around `vkQueueSubmit2`.
- **Shared compute resources:** One immutable 1024-byte `FillPatternLut` (`fill_lut_buffer()`), one shared `vk::PipelineCache` (`raw_pipeline_cache()`), and one shared push-constant `vk::PipelineLayout` (`raw_pipeline_layout()`) covering `0..max_push_constants_size()` (rounded down to a 4-byte multiple, minimum 8 bytes).
- **Lock-free registries:** `LaneRegistry` (tracking `Weak<VulkanQueue>` handles for `poll_retirements` and `fail_all`) and `DeferredDestroyQueue` (reclaiming in-flight pools and resources non-blockingly).

Arrows in this diagram show ownership and runtime submission paths from lanes down to physical Vulkan queues.

```mermaid
flowchart TB
    Gpu["VulkanGpu (Send + Sync)"]
    LaneA["VulkanQueue Lane 0 (lane_gate, cmd_pool, TimelineState, CopyBackQueue, RetireQueue)"]
    LaneB["VulkanQueue Lane 1 (lane_gate, cmd_pool, TimelineState, CopyBackQueue, RetireQueue)"]
    Gate0["SubmitGate for physical vk::Queue 0"]
    VkQ0["Physical vk::Queue 0 (vkQueueSubmit2)"]
    Reg["LaneRegistry + DeferredDestroyQueue"]
    Shared["FillPatternLut + VkPipelineCache + VkPipelineLayout"]

    Gpu -->|"owns"| Shared
    Gpu -->|"owns"| Reg
    Gpu -->|"deduplicates by raw handle"| Gate0
    LaneA -->|"exclusive around vkQueueSubmit2"| Gate0
    LaneB -->|"exclusive around vkQueueSubmit2"| Gate0
    Gate0 -->|"externally synchronized submit"| VkQ0
    Reg -.->|"Weak VulkanQueue poll_retirements"| LaneA
    Reg -.->|"Weak VulkanQueue poll_retirements"| LaneB
```

**Raw command buffer lending (`raw_stream()`):** `VulkanEnqueue` and `VulkanLaneEnqueue` implement `LaneStream<Raw = vk::CommandBuffer>`. Calling `raw_stream()` clears the per-submission `bound_pipeline` cache (so subsequent `launch` calls re-bind their pipeline even if external library code bound another pipeline) and lends a `!Send` `RawStream<'_, vk::CommandBuffer>` for the closure's recording command buffer. Because `VulkanQueue` submissions hold `lane_gate` exclusively for the closure, re-entering the same lane inside its own submission closure is forbidden.

## Timeline semaphores, `RetireQueue`, `SpanBook`, and zero blocking waits

Every `VulkanQueue` owns one Vulkan timeline `vk::Semaphore` wrapped in `Arc<TimelineState>` alongside atomic `issued` and `completed` counters. Every submission signals `seq = prev_seq + 1` via `vkQueueSubmit2`. Cross-lane waits (`await_marker`, `submit_marked_after`) validate that the `Marker`'s `LaneId` and `QueueId` match a peer lane opened in the same `open_lanes` / `open_lanes_at` / `open_shared_lanes` call, then enqueue a device-side timeline semaphore wait with no host blocking.

**Zero-blocking-device-wait invariant:** `euhedral-gpu`'s Vulkan backend never calls `vkDeviceWaitIdle`, `vkQueueWaitIdle`, `vkWaitSemaphores`, `vkWaitForFences`, or `VK_QUERY_RESULT_WAIT_BIT`. All progress checks use non-blocking `vkGetSemaphoreCounterValue` and `vkGetQueryPoolResults`.

Arrows in this sequence diagram show how retirement polling advances completion, drains host copy-backs, and delivers `RetireSlot` / `RetireNotify` continuations into `RetirePool`.

```mermaid
sequenceDiagram
    participant Submitter as "Submitter (VulkanStream / VulkanQueue)"
    participant Queue as "VulkanQueue (TimelineState, CopyBackQueue, RetireQueue)"
    participant Poller as "Caller / RetirePoolSpec::with_readiness"
    participant Retire as "RetirePool (LatticeSource)"

    Submitter->>Queue: "submit(...) -> vkQueueSubmit2 signals timeline = seq"
    Submitter->>Queue: "arm_retirement_notify / notify_retired -> RetireQueue::arm(seq, target)"
    Poller->>Queue: "VulkanGpu::poll_retirements() -> poll_nonblocking_raw(vkGetSemaphoreCounterValue)"
    Queue->>Queue: "CopyBackQueue::drain_through(hw_completed) -> visible_completed"
    Queue->>Queue: "RetireQueue::drain_completed(visible_completed) [releases ClaimCell before callbacks]"
    Queue->>Retire: "RetireTarget::deliver(0) -> RetireNotify::notify / RetireSlot::arrive"
```

- **`RetireQueue` (`Send + Sync`, lock-free, `HotScope`-safe):** Buffers armed `PendingRetire { seq, target }` entries through an unbounded `MpscQueue` into a `ClaimCell<RetireState>` holding a `PlainQueue`. Uses Dekker `SeqCst` epoch pairing (`incoming_epoch`, `last_completed`, `failed_status`) so a concurrent `arm` never misses a completed watermark or `fail_all`, pops batches of up to 16 entries, releases the `ClaimCell`, and delivers `RetireTarget::Slot` or `RetireTarget::Notify` outside the claim inside `catch_unwind`.
- **Timestamp spans (`VulkanStream` + `SpanBook`):** When `StreamOptions::spans > 0` and the compute queue family reports `timestamp_valid_bits > 0`, `VulkanStream` creates a `vk::QueryPool` of `2 * spans` `TIMESTAMP` queries.
  - `span_begin()` allocates a `Span` from `SpanBook`, resets its pair `[2*slot, 2*slot+2)` with `vkCmdResetQueryPool`, and submits `vkCmdWriteTimestamp2(TOP_OF_PIPE, 2*slot)`.
  - `span_end(span)` validates the open span before submitting `vkCmdWriteTimestamp2(BOTTOM_OF_PIPE, 2*slot+1)`, transitions the span to closed only after submission succeeds, and records `span_end_seqs[slot]`.
  - `span_poll(span)` first checks `poll_retirements() >= span_end_seqs[slot]` so reused query slots are never read early, then calls `vkGetQueryPoolResults` with `TYPE_64 | WITH_AVAILABILITY` (never `WAIT_BIT`). When both availability words are non-zero, `ticks_to_duration` masks the delta to `timestamp_valid_bits`, multiplies by `timestamp_period`, releases the `Span`, and returns `Ok(Some(duration))`.

## Non-serializing submissions and explicit `MemoryBarrier`

Unlike CUDA streams that implicitly serialize consecutive dispatches, Vulkan allows independent dispatches, transfers, and fills recorded into one command buffer to overlap on the device. `VulkanEnqueue`, `VulkanLaneEnqueue`, and `VulkanSeqEnqueue` emit zero automatic barriers between operations.

Callers insert barriers only where a data dependency exists:

- **`LaneEnqueue::barrier(&mut self)`:** Trait method implemented as a default no-op on CUDA and `FakeGpu`; on Vulkan it records `MemoryBarrier::full()`.
- **`memory_barrier(&mut self, barrier: MemoryBarrier)`:** Backend-specific method accepting synchronization2 presets (`full`, `compute_to_compute`, `transfer_to_compute`, `compute_to_transfer`, `transfer_to_transfer`) or `MemoryBarrier::custom(src_stage, src_access, dst_stage, dst_access)`, dispatched through `record_barrier` (`vkCmdPipelineBarrier2`).

## Transfers, `CopyBackQueue` visibility ordering, and `memset`

All transfer and fill operations (`copy_to_device`, `copy_to_host`, `copy_on_device`, `copy_pitched_on_device`, `memset`) resolve device addresses through `VulkanDevice::device_buffers()` (`BufferTable::lookup`, lock-free). Unknown or out-of-bounds addresses, null non-zero host pointers, or invalid pitched geometry return `Err(GpuError::Invalid)` with zero commands recorded.

Arrows in this flowchart show how host-to-device and device-to-host copies select between zero-copy pinned DMA and lazy per-lane `StagingRing` paths.

```mermaid
flowchart LR
    Copy["copy_to_device / copy_to_host (bytes > 0)"] --> Lookup{"device.host_buffers().lookup(ptr, bytes)?"}
    Lookup -->|"Some(host_region) [VulkanPinnedHost]"| Direct["Direct vkCmdCopyBuffer (zero StagingRing allocation)"]
    Lookup -->|"None [unpinned host memory]"| CapCheck{"bytes <= chunk_bytes * chunk_count?"}
    CapCheck -->|"no"| ErrInv["Err(GpuError::Invalid) (zero staging allocation)"]
    CapCheck -->|"yes"| LazyRing["Ensure lazy per-lane StagingRing"]
    LazyRing --> Acquire["Acquire chunks (retry once after non-blocking reclaim)"]
    Acquire -->|"exhausted"| ErrBusy["Roll back chunks via ActiveCmd -> Err(GpuError::Busy)"]
    Acquire -->|"HtoD chunks"| Htod["memcpy host -> chunk -> vkCmdCopyBuffer -> release_on_retire(seq)"]
    Acquire -->|"DtoH chunks"| Dtoh["vkCmdCopyBuffer -> push PendingCopyBack(seq) to CopyBackProducer"]
```

- **Rollback on failure or unwind:** `ActiveCmd` tracks all acquired HtoD and DtoH staging chunks for the recording closure. On any op error, closure error, panic unwind, or failed `vkQueueSubmit2`, `ActiveCmd::drop` returns all acquired chunks via `StagingRing::release_now` and resets the unsubmitted command buffer back to `free_cmds`.
- **Retirement-coupled host copy-back ordering (`CopyBackProducer` / `CopyBackQueue` / `CopyBackSource`):**
  1. On commit (strictly before `TimelineState::set_issued(seq)` publishes `seq`), `ActiveCmd::commit` pushes `PendingCopyBack { seq, chunks }` through the single-producer `CopyBackProducer` (`SpscQueue` -> `ClaimCell<CopyBackState>`).
  2. When `poll_retirements()` observes hardware semaphore value `hw_completed`, `CopyBackQueue::drain_through(hw_completed)` copies every ready `CopyBackChunk` (`CopyBackSource::as_bytes()` -> `dst`) before advancing `visible_completed` with `Release` ordering and returning spent chunks over `returned_rx` for ring reuse.
  3. Both `Timeline::completed()` (`LanePool::reached`) and `RetireQueue::drain_completed(visible_completed)` observe `visible_completed`, guaranteeing user host buffers hold final bytes before any marker or retirement notification fires.
  4. On device loss or poison, `CopyBackQueue::discard_all()` sets `FAILED_BIT` in `pending_state` (`SeqCst`), waits for any active copy turn to exit its `ClaimCell`, and returns all pending chunks without writing to user memory.
- **Arbitrary-alignment `memset` (`FillPatternLut` + `plan_memset`):** Vulkan's `vkCmdFillBuffer` requires 4-byte-aligned offset and size. `plan_memset(offset, bytes)` splits `[offset, offset + bytes)` into disjoint optional `head` (`1..=3` bytes), 4-byte-aligned `body` (`>= 4` bytes), and `tail` (`1..=3` bytes). `head` and `tail` copy `[value; 4]` from `VulkanGpu`'s immutable 1024-byte `FillPatternLut` at offset `(value as u64) << 2` via `vkCmdCopyBuffer` (consuming zero staging chunks), and `body` runs `vkCmdFillBuffer` with `u32::from_ne_bytes([value; 4])`. Pitched device copies batch up to `COPY_REGION_BATCH` (`64`) row descriptors on the stack per `vkCmdCopyBuffer` call.

## SPIR-V compute modules, pipelines, and `VulkanArgsMode`

`VulkanModule` (`Send + Sync`) loads precompiled SPIR-V bytecode via `Module::from_image(&gpu, spirv)`. `Module::from_source` always returns `Err(GpuError::Invalid)` because no runtime shader compiler is bundled.

- **Validation and entry-point discovery:** `validate_spirv` checks minimum 20-byte length, 4-byte alignment, and little-endian `SPIRV_MAGIC` (`0x07230203`). `parse_compute_entry_points` validates instruction word framing, extracts all `GLCompute` `OpEntryPoint` names, and rejects malformed instructions, invalid UTF-8, or duplicate compute entry-point names.
- **Compute pipeline creation (`VulkanModule::kernel` / `kernel_with` / `kernel_vulkan`):**
  - `kernel(name)` uses `VulkanKernelOptions::default()` (`VulkanArgsMode::PushConstants`).
  - `kernel_with(name, opts)` accepts only `KernelOptions::default()` and refuses CUDA dynamic shared-memory options with `Err(GpuError::Invalid)`.
  - `kernel_vulkan(name, &VulkanKernelOptions)` validates `local_size` against `maxComputeWorkGroupSize` and `maxComputeWorkGroupInvocations`, packs `VulkanSpecializationEntry` items plus optional `local_size_spec_ids` `(x_id, y_id, z_id)` for `LocalSizeId` / `WorkgroupSize` shaders, and compiles one `VkPipeline` using `VulkanGpu`'s shared `VkPipelineCache` and push-constant `VkPipelineLayout`.
- **In-flight pipeline retention (`PipelineHandle`):** `VulkanKernel` (`Clone + Send + Sync`) holds `Arc<PipelineHandle>` (which references `Arc<VulkanDevice>`, avoiding any cycle with `VulkanGpu`). Every active command buffer submission and recorded graph instance clones `Arc<PipelineHandle>` until its timeline sequence retires, so dropping `VulkanModule` or `VulkanKernel` while dispatches are in flight never destroys an in-use `VkPipeline`.
- **Launch validation and argument modes (`VulkanArgsMode`):** `VulkanGpu::validate_launch` rejects foreign-device kernels, zero grid/block dimensions, grid extents above `maxComputeWorkGroupCount`, `Launch::shared_bytes > 0`, `Launch::programmatic == true`, and `Launch::block != kernel.local_size()`.
  - `VulkanArgsMode::PushConstants` (`0`): zero-pads `Args::bytes()` to a 4-byte multiple and pushes it directly via `vkCmdPushConstants`; refuses padded sizes above `gpu.max_push_constants_size()` with `Err(GpuError::Args)`.
  - `VulkanArgsMode::IndirectBuffer` (`1`): pushes `0u64` with zero staging allocation when `Args` is empty; for non-empty `Args`, copies bytes into an 8-byte-aligned `StagingRing` chunk (or `GraphStagingBacking` inside a graph) and pushes its 8-byte GPU virtual address via `vkCmdPushConstants`, refusing sizes above `StagingRingOptions::chunk_bytes` with `Err(GpuError::Args)`.

## Pre-recorded `VulkanGraph` and `VulkanSequence`

`VulkanGpu` implements `Gpu::{record, record_on, rerecord, rerecord_on, fingerprint, update, unchanged}`, and `VulkanGraph` (`Send + !Sync`, `&mut self`) implements `Graph::{fingerprint, launches, replay, replay_on}` with zero locks and zero atomics on the graph itself, integrating directly with `GraphCache` and `SharedGraphCache` (under `LruEviction`, `LfuEviction`, or any custom `EvictionPolicy`).

Arrows in this flowchart show how a `Sequence` closure compiles through `SegmentBuilder` into topologically ordered `RecordedInstance` command buffers and cycles through `PlainQueue`-backed replay pools.

```mermaid
flowchart TB
    Seq["VulkanSequence closure (Record / Probe / Update pass)"]
    Hasher["ShapeHasher (streams, launches, copies, memset, barriers, order)"]
    SegBuilder["SegmentBuilder (splits cross-stream order; inline barrier on same-stream order)"]
    Plan["GraphPlan (segments, launches, fingerprint)"]
    FreePool["free_instances (PlainQueue of RecordedInstance)"]
    InFlightPool["in_flight (PlainQueue of InFlightInstance)"]
    Submit["VulkanQueue::submit_graph_replay (single-stream or multi-stream fork-join)"]

    Seq -->|"all passes"| Hasher
    Seq -->|"Record pass"| SegBuilder
    SegBuilder -->|"finalize()"| Plan
    Plan -->|"acquire_recorded_instance()"| FreePool
    FreePool -->|"match plan_gen or reset/re-record or allocate new"| Submit
    Submit -->|"Submitted / PartialSignaled"| InFlightPool
    InFlightPool -->|"poll_in_flight() non-blocking semaphore + copy_back check"| FreePool
```

- **Segment splitting (`SegmentBuilder`):** Same-stream `Sequence::order(s, s)` appends `MemoryBarrier::full()` inline without splitting. Cross-stream `Sequence::order(after, before)` flushes the current segment on `after`, flushes `before` if non-empty, and attaches transitive `SegmentEdge { src_stream, src_signal_ordinal }` wait dependencies to `before`'s next segment. Calling `raw_stream()` inside `VulkanSeqEnqueue` returns `None` and sets `library_stream_requested()`, causing `record` / `record_on` to return `Err(GpuError::Invalid)` with zero work submitted and `GraphHold` untouched.
- **Multi-stream fork-join replay:** When only stream `0` has segments, replay submits directly on the primary lane. When auxiliary streams (`1..N`) have segments, each `RecordedInstance` owns one internal `fork_sem` and one internal timeline semaphore per stream (`stream_sems`):
  1. A primary-lane fork submit waits on explicit/extra lane waits and signals `fork_sem`.
  2. Each topologically ordered segment submits to its recorded physical queue (guarded by that queue's `SubmitGate`), waiting on `fork_sem` (when `stream_seg_idx == 0`, including stream `0`) or its own stream's prior `stream_sems[s]` value (when `stream_seg_idx > 0`) plus its `SegmentEdge` timeline values, and signaling its stream's `stream_sems[s]`.
  3. A primary-lane join submit waits on every stream's final `stream_sems[s]` and signals the primary lane's `TimelineState` at `seq`, so `LanePool::reached` and `RetireSlot` / `RetireNotify` cover every stream in the graph.
- **Pooled concurrent replays without `SIMULTANEOUS_USE_BIT`:** Primary command buffers are recorded with empty usage flags (`0`). Before each replay, `poll_in_flight()` non-blockingly checks retired instances and returns them to `free_instances`. If prior replays are still in flight, `acquire_recorded_instance()` allocates and records an additional `RecordedInstance`, enabling back-to-back concurrent replays without waiting on the device.
- **`update`, `unchanged`, and `rerecord`:**
  - `fingerprint` runs `PassMode::Probe` without touching the device.
  - `unchanged` runs `PassMode::Update` against a reusable `ScratchPass`, returning `Err(GpuError::ShapeChanged { recorded, now })` on shape mismatch, `Ok(Some(true))` if all launch `Args` match, or `Ok(Some(false))` if launch `Args` changed.
  - `update` validates the fingerprint (returning `Err(GpuError::ShapeChanged)` unchanged on mismatch), replaces changed `plan.launches[i].args`, and increments `VulkanGraph::plan_gen` only when at least one launch's `Args` actually changed. Idle instances with an older `plan_gen` reset their command pools and re-record lazily on next replay; in-flight instances finish untouched.
  - `rerecord` / `rerecord_on` updates in place (`Rerecorded::Updated`) when shape and auxiliary queues match, or builds a new plan (`Rerecorded::Instantiated`), retiring old instances non-blockingly and executing the new sequence once for real.
- **Unpinned graph transfers:** Recorded unpinned HtoD copies and `IndirectBuffer` launch arguments pack into each instance's `GraphStagingBacking`. Before each replay submission, `refresh_htod_staging()` copies current host bytes from each `HtodPatch` into the free instance's staging buffer. Recorded unpinned DtoH copies build `CopyBackChunk<VulkanCopyBackSource>` entries carrying `VulkanCopyBackSource::Graph(GraphStagingSlice)` queued into the primary lane's `CopyBackQueue` so host writes complete before `visible_completed` advances.

## Non-blocking `DeferredDestroyQueue` and sticky `Poison`

Dropping a `VulkanStream`, `VulkanQueue`, or `VulkanGraph` (or replacing a graph's shape in `rerecord`) never blocks on the device. Any resource whose timeline sequence has not yet retired moves into `VulkanGpu`'s lock-free `DeferredDestroyQueue` (`MpscQueue` -> `ClaimCell<DeferredDestroyState>`):

- `DeferredDestroy` carries `timeline: Arc<TimelineState>`, `target_seq`, optional `cmd_pool`, `extra_cmd_pools`, internal `semaphores`, `query_pool`, peer `waits`, `pipelines: Vec<Arc<PipelineHandle>>`, `staging: Option<StagingRing>`, `graph_staging: Option<Arc<GraphStagingBacking>>`, `kept: Frozen`, `copy_backs`, `returned_rx`, and `retires`.
- Each `VulkanGpu::poll_retirements()` call sweeps `DeferredDestroyQueue` non-blockingly: once `timeline.poll_nonblocking_raw` reaches `target_seq` (and any `copy_backs` drain through `target_seq`), the entry destroys its Vulkan pools/semaphores, drops its staging/pipeline/wait references, and delivers remaining retirements outside the `ClaimCell`.

**Sticky `Poison` on `VK_ERROR_DEVICE_LOST`:**

Arrows in this state diagram show fault escalation when any Vulkan call returns `VK_ERROR_DEVICE_LOST`.

```mermaid
stateDiagram-v2
    [*] --> Healthy
    Healthy --> DeviceLost: "vkQueueSubmit2 / vkGetSemaphoreCounterValue / vkGetQueryPoolResults returns ERROR_DEVICE_LOST"
    DeviceLost --> Poisoned: "device_lost = true; Poison::set(FAULT_CALL); fail_all_retirements(POISONED_STATUS)"
    Poisoned --> Poisoned: "New submissions return Err(GpuError::Poisoned); markers read reached; CopyBackQueue discards without writing dst"
```

Fault handling (`VulkanGpu::check` / `VulkanGpu::fail`) runs strictly after releasing `lane_gate` and `vk_queue_gate` (via `LockedError::resolve`), so retirement callbacks never run while any submission gate is held. `fail_all_retirements` marks both `LaneRegistry` and `DeferredDestroyQueue`, calling `CopyBackQueue::discard_all()` and `RetireQueue::fail_all(POISONED_STATUS)` across every live and deferred lane.

## Implementation anchors

- [src/vulkan/mod.rs](../../euhedral-gpu/src/vulkan/mod.rs): module layout and public re-exports.
- [src/vulkan/device.rs](../../euhedral-gpu/src/vulkan/device.rs): `VulkanGpu`, `VulkanGpuOptions`, `queue_gates`, `LaneRegistry`, `DeferredDestroyQueue`, sync2 dispatch, and `Gpu` impl.
- [src/vulkan/stream.rs](../../euhedral-gpu/src/vulkan/stream.rs): `TimelineState`, `CommandPoolState`, `ActiveCmd`, `VulkanQueue`, `VulkanStream`, `VulkanEnqueue`, `VulkanLaneEnqueue`, and `SpanBook` timestamp queries.
- [src/vulkan/retire.rs](../../euhedral-gpu/src/vulkan/retire.rs): lock-free `RetireQueue`, `PendingRetire`, and `RetireTarget`.
- [src/vulkan/barrier.rs](../../euhedral-gpu/src/vulkan/barrier.rs): `MemoryBarrier` presets and `record_barrier`.
- [src/vulkan/transfer.rs](../../euhedral-gpu/src/vulkan/transfer.rs): `FillPatternLut`, `plan_memset`, `CopyBackProducer`, `CopyBackQueue`, `CopyBackSource`, `GraphStagingBacking`, and transfer recording helpers.
- [src/vulkan/module.rs](../../euhedral-gpu/src/vulkan/module.rs): `validate_spirv`, `parse_compute_entry_points`, `VulkanModule`, `VulkanKernel`, `VulkanKernelOptions`, `VulkanArgsMode`, and `PipelineHandle`.
- [src/vulkan/graph.rs](../../euhedral-gpu/src/vulkan/graph.rs): `SegmentBuilder`, `VulkanSequence`, `VulkanSeqEnqueue`, `RecordedInstance`, `VulkanGraph`, multi-stream fork-join, and pooled concurrent replay.
- [src/vulkan/error.rs](../../euhedral-gpu/src/vulkan/error.rs): `from_vulkan`, `classify`, `is_fault`, and `FAULT_CALL`.
