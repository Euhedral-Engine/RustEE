# Encode and lock runner

This page explains the two-key encode architecture, adaptive `CompletionClock` pacing, `KeyFrameLockRunner` on `ControlPlaneLattice`, and the lane-native `NvencEncoder` and `NvencBitstreamLocker` backends. Arrows in the sequence diagram show frame submission, GPU ordering, and asynchronous bitstream lock delivery. Arrows in the state diagram show per-buffer ownership across epochs and flushes.

## Two-key discipline in `EncodeSession`

Hardware video encoders separate frame submission (queuing GPU work into a fixed ring of bitstream buffers) from bitstream locking (blocking inside the driver to map and copy compressed output bytes). Running both on one serialized path deadlocks or stalls submission whenever all bitstream buffers are occupied.

`EncodeSession<E: VideoEncoder>` (`euhedral-media/src/encode.rs`) implements two-key discipline:

1. **Submission path (`submit`):** Polls a free bitstream buffer index from `PlainQueue<usize>` (`free_buffers`), calls `VideoEncoder::submit(input, meta, buffer_index)`, records a `PendingLock` entry with a predicted `due_at` deadline, and returns immediately without waiting for the hardware encode to finish. If all usable buffers are occupied, `submit` returns the input with `MediaError::Busy`. If a failed unlock drops usable capacity below the minimum for the configured output delay, subsequent submits return the terminal error until reconfiguration.
2. **Locking path (`pump_locks` and `on_lock_done`):** When `now >= head.due_at` and the `BitstreamLockRunner` is idle, `pump_locks` dispatches one `LockRequest` to the runner and marks that bitstream buffer `Dispatched`. When the runner finishes off-path and delivers `LockOutcome`, the owner calls `on_lock_done(outcome)`, which returns the buffer to the free pool and updates the completion clock on success. A retryable failure retains the frame for `retry_lock(buffer_index)` and another pump, or for discard on flush. A failed NVENC unlock permanently excludes that index from the current hardware session.

Submission backpressure leaves queued locking and drain available. A reordered stream settles each dispatched lock before taking the next, so an explicit retry retains output order.

## Separate IDR/P `CompletionClock` pacing and epochs

IDR pictures take longer to encode than non-IDR (P) pictures. `EncodeSession` maintains two separate `CompletionClock` instances (`idr_clock` and `p_clock`, `euhedral-media/src/completion_clock.rs`) plus a shared `device_free: Option<Instant>` watermark:

- **Chained deadlines (`submitted_after`):** When a picture is submitted at `now`, the session schedules it after `max(now, device_free)` so back-to-back submissions chain onto one hardware queue rather than assuming parallel completion.
- **Input-consumed re-anchoring (`mark_input_consumed`):** When the encoder reports that the GPU has actually finished consuming an input (`NvencEncoder::poll_input_consumed`), `mark_input_consumed(tag, now)` re-anchors that entry's `due_at` from `now` and re-chains later pending entries monotonically to preserve FIFO lock order. Repeated calls for the same `(tag, now)` are idempotent.
- **EWMA adaptation (`observed`):** Each successful current-epoch `on_lock_done` updates the matching clock from `outcome.lock_wait` (pure wait time spent inside `lock_bitstream`). Zero wait decays the estimate toward its floor; non-zero overshoot raises it quickly so future locks arrive right as hardware completes without spinning or wasting worker time.

Each successful `configure()` and `flush()` increments `EncodeSession::epoch`. Each bitstream buffer slot tracks `BufferState`:

```mermaid
stateDiagram-v2
    [*] --> Free: configure
    Free --> Retained: submit
    Retained --> Queued: output ready or drain
    Retained --> Free: flush
    Queued --> Free: flush
    Queued --> Dispatched: pump accepts
    Dispatched --> Free: reusable completion or flush of an abandoned request
    Dispatched --> Retained: lost or misidentified reordered output
    Dispatched --> Retry: retained frame after a retryable error
    Retry --> Queued: retry_lock
    Retry --> Free: flush
    Dispatched --> Unavailable: terminal unlock failure
    Dispatched --> Dispatched: flush advances epoch
    Unavailable --> Free: configure replaces hardware session
```

A dispatched buffer remains checked out across flush. A stale completion settles ownership without updating either reset completion clock or scheduling a retry. A terminal unlock failure still excludes its index. Full reconfiguration returns `Busy` without changing the session while a callback remains outstanding or a delivered outcome awaits processing. A dropped callback marks abandoned work for discard on flush or reconfiguration.

## `KeyFrameLockRunner` on `ControlPlaneLattice`

`BitstreamLockRunner` (`euhedral-media/src/lock_runner.rs`) is a `Send + Sync` seam that executes `LockRequest` values off the submission path. Callers can plug in any runner; `euhedral-media` provides `KeyFrameLockRunner`, a zero-`unsafe`, lock-free `LatticeSource` backed by a single recycled ordered `BitstreamLockFrame`:

- **Single ordered key frame (`KeySlot`):** `KeyFrameLockRunner::new(key_frame_id)` allocates one `TypedFrame<BitstreamLockFrame>` carrying the caller-supplied ordered routing hash `key_frame_id` (never randomized) and places it in `home: KeySlot`.
- **Staging (`try_submit`):** Takes the frame from `home`, marks `in_flight = true`, arms it with `LockRequest`, and places it in `staged: KeySlot`. If the runner is busy (`home` is empty) or shutting down (`finishing` or `complete`), `try_submit` returns `Err(req)` untouched. A `SeqCst` Dekker handshake with `complete()` / `complete_gracefully()` ensures no request is stranded when submission races shutdown.
- **`pull` versus `request`:** `LatticeSource::pull` always returns `0` so the ordered key frame is never handed out on unordered pull paths. `LatticeSource::request(demand)` takes the armed frame from `staged` and pushes it to `DownstreamSlot::fast_receiver()`.
- **Execution and homing:** A lattice worker runs `BitstreamLockFrame::execute`, which acquires a `MediaBuf` from `req.buf_pool`, invokes `req.locker.lock_bitstream(req.buffer_index, buf.as_mut_vec())`, and stores `CompletedLock`. In `do_finally` (or `do_finally_with_error`), the worker clears `in_flight`, homes the recycled frame back into `home` first, and then invokes `req.on_done(outcome)` guarded by `FinishGuard` so `complete_gracefully()` completes even if `on_done` unwinds.
- **Unrun drop replacement:** If a downstream discards the frame without running `do_finally`, `BitstreamLockFrame::drop` clears `in_flight` and installs a replacement key frame via `KeySlot::home_replacement` so the runner can accept another request. It drops the request without invoking its completion callback.

## `NvencEncoder` and `NvencBitstreamLocker`

`NvencEncoder` (`euhedral-media/src/nvenc/encoder.rs`) and `NvencBitstreamLocker` (`euhedral-media/src/nvenc/session.rs`) implement `VideoEncoder` and `BitstreamLocker` over runtime-loaded `libnvidia-encode.so.1` / `nvEncodeAPI64.dll` (NVENC API 13.0 negotiation via `NvEncodeAPIGetMaxSupportedVersion`):

- **Supported codecs and formats:** H.264 (`Nv12`, `Iyuv`, `Rgba8`, `Bgra8`, `Yuv444P8`, `Nv16`, `P210`), HEVC (`Nv12`, `P010`, `Nv16`, `P210`, `Iyuv`, `Rgba8`, `Bgra8`, `Rgba10`, `Bgra10`, `Yuv444P8`, `Yuv444P10`), and AV1 (`Nv12`, `P010`, `Iyuv`, `Rgba8`, `Bgra8`, `Rgba10`, `Bgra10`). Decode-only codecs (`Vp9`, `Mpeg1`, `Mpeg2`, `Mpeg4`, `Vc1`, `Vp8`, `Jpeg`), 4:2:2 and 4:4:4 AV1 inputs, and 10-bit 4:2:0 or 4:4:4 H.264 inputs are refused with `MediaError::Unsupported`. Requires even dimensions for 4:2:0 formats (`Nv12`, `P010`, `Iyuv`) and an even width for 4:2:2 formats (`Nv16`, `P210`). 4:2:2 encode additionally needs a device that reports `NV_ENC_CAPS_SUPPORT_YUV422_ENCODE`; others get `MediaError::Unsupported` from `configure`. The crate speaks NVENC API 13.0 only: a driver reporting a lower maximum API version is refused with `MediaError::Unsupported` naming 13.0 when the encoder is created.
- **CUDA lane binding:** `configure()` captures the `euhedral-gpu` lane's immutable raw `CUstream` once and binds it to the NVENC session via `nvEncSetIOCudaStreams`. All input waits, host staging copies, and encode submissions serialize cleanly on that lane.
- **Zero-copy registered GPU surfaces (`EncodeInput::RegisteredSurface`):** Callers pre-register external pitched CUDA surfaces via `register_surfaces(&[NvencSurfaceRegistration])` (or `register_cuda_surface_pool(&pool)` when feature `nvdec` is also enabled). On `submit`, if `wait_marker: Some(marker)` is provided, the lane awaits `marker` on the GPU (`Lane::submit_marked_after`) with zero host wait; callers can also order behind an imported Vulkan/CUDA `ExternalSemaphore` via `wait_external_semaphore`. `NvencEncoder` maps the registered resource, invokes `nvEncEncodePicture`, unmaps it (when `b_frames > 0` or `lookahead_depth > 0` the input stays mapped and its surface slot is refused with `MediaError::Busy` until the frame is output), and records an input-consumed `Marker` on the lane. Removing or renumbering a registration while a mapped input is still held is refused with `MediaError::Busy`; retry once the held frames are locked.
- **Host staging path (`EncodeInput::Host`):** `configure()` pre-allocates `NvencConfig::host_staging_slots` (default `DEFAULT_HOST_STAGING_SLOTS`, set `0` for zero-copy-only pipelines) pairs of pinned host memory (`PinnedHost`) and registered pitched GPU memory (`PitchedAllocation`). `submit` selects a retired staging slot, copies rows into pinned host memory, enqueues an async 2D copy (`cuMemcpy2DAsync_v2`) onto the encoder's CUDA lane, encodes from the registered GPU slot, and records an input-consumed `Marker` gating reuse of that staging slot. If all staging slots are still busy, `submit` returns `Err((input, MediaError::Busy))` untouched.
- **Non-blocking input retirement (`poll_input_consumed`):** Checks recorded lane markers (`lanes.reached(marker) || lanes.is_dead()`) and yields `(tag, Instant)` pairs for `EncodeSession::mark_input_consumed`.
- **Dynamic bitrate reconfiguration (`reconfigure_bitrate`):** Calls `nvEncReconfigureEncoder` in place without resetting the GOP or breaking registered surfaces.
- **B-frames and lookahead (`EncodeConfig::b_frames`, `lookahead_depth`, `extra_output_delay`):** `NvencEncoder` accepts `b_frames` up to the card's reported maximum. A `b_frames` above that maximum, or a lookahead the card or codec cannot do, is refused with `MediaError::Unsupported`; `b_frames + lookahead_depth > 31`, `extra_output_delay > 8`, too few `bitstream_buffers` (the minimum is `b_frames + lookahead_depth + extra_output_delay + 1`) and too few host staging slots (0, or the same minimum) are refused with `MediaError::InvalidConfig`. In reorder mode a failed `LockOutcome` names the buffer's submitter, not the lost frame. The session keeps each submitted buffer until the encoder has output it and then locks buffers in submission order, so frames come out in decode order, each once, with the `pts` given at submit and the key flag the encoder reports. `extra_output_delay` (default `0`) makes the session wait that many more submits before it locks a frame; raise it if locks return stale or invalid data on a given driver or card. `EncodeSession::drain` ends the stream: the encoder outputs every held frame, those frames are locked as usual, and further submits return `MediaError::EndOfStream` unless the stream already has a terminal capacity or corruption error. `flush` discards held frames. An ordinary failure that loses reordered output identity or a failed flush requires a successful flush or reconfiguration. After a terminal unlock failure, drain can still release residual frames with their own timestamps. A successful flush clears retained output and retry state. If failed-unlock indices leave too little capacity, submissions continue to return the terminal error until reconfiguration. While `b_frames > 0` or `lookahead_depth > 0`, an input surface slot or host buffer is reusable only after `on_lock_done` returns its frame, and `pts` values must be unique among frames in flight. Single-owner, like the rest of the encoder.
- **Gradual intra refresh (`EncodeConfig::intra_refresh`):** `IntraRefreshConfig { period, count, recovery_point_sei }` configures periodic intra-refresh waves (`count > 0`, `period > count`, `b_frames == 0`; use `gop_length = 0` for infinite GOP so NVENC activates periodic refresh). On H.264 and HEVC, `recovery_point_sei: true` emits recovery-point SEI NAL units alongside refresh waves. AV1 has no recovery-point SEI, so `recovery_point_sei: true` is refused with `MediaError::Unsupported` while `recovery_point_sei: false` configures AV1 intra refresh cleanly.
- **Concurrent bitstream locking (`NvencBitstreamLocker`):** Shares `Arc<NvencSessionInner>` with `NvencEncoder`. When a lattice worker runs `lock_bitstream(buffer_index, out)`, it enters the primary CUDA context, calls `nvEncLockBitstream`, copies the compressed bytes into `out`, unlocks with `nvEncUnlockBitstream`, and returns the measured pure wait duration inside `nvEncLockBitstream`. For caller-owned output storage, `with_locked_bitstream` passes the exact bytes to a scoped callback. Check the slice length before copying directly into the destination. A successful lock consumes the frame even when the callback skips the copy, and NVENC unlocks on callback unwind. Direct NVENC submission keeps the index reserved while its frame is pending or being read.
- **Driver call timing counters (`NvencDriverStats`):** `NvencEncoder` accumulates plain per-owner `DriverCallStat` counters (`encode`, `lock_bitstream`, `unlock_bitstream`, `map_input`, `unmap_input`, `reconfigure`) against `NvencConfig::slow_driver_call_threshold_ns` (default `DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS`). Worker-thread lock/unlock samples hand off through a lock-free `MpscQueue` and drain on owner calls (`driver_stats()`, `take_driver_stats()`, `reset_driver_stats()`, and steady-state operations).

```mermaid
sequenceDiagram
    participant Producer as "Producer Lane (NVRTC / NVDEC)"
    participant Owner as "Owner (&mut EncodeSession)"
    participant Enc as "NvencEncoder (Lane B)"
    participant Runner as "KeyFrameLockRunner"
    participant Worker as "Lattice Worker"
    participant Locker as "NvencBitstreamLocker"

    Producer->>Producer: write CudaSurfacePool slot -> fill_marker
    Owner->>Enc: submit(RegisteredSurface { slot, wait_marker: Some(fill_marker) }, meta, buf_idx)
    Enc->>Enc: lane await fill_marker -> nvEncEncodePicture -> record consumed_marker
    Enc-->>Owner: Ok(EncodeStatus::Queued)
    Owner->>Enc: poll_input_consumed() -> (tag, ts)
    Owner->>Owner: mark_input_consumed(tag, ts)
    Owner->>Runner: pump_locks(now) -> try_submit(LockRequest)
    Worker->>Runner: request(demand) -> push BitstreamLockFrame
    Worker->>Locker: lock_bitstream(buf_idx, MediaBuf)
    Locker-->>Worker: Ok(lock_wait) + compressed AccessUnit
    Worker->>Runner: home(BitstreamLockFrame), in_flight = false
    Worker-->>Owner: on_done(LockOutcome)
    Owner->>Owner: on_lock_done(outcome) -> settle buffer ownership and observe success
```

## Implementation anchors

- [completion_clock.rs](../../euhedral-media/src/completion_clock.rs): `CompletionClock` and `CompletionClockConfig`.
- [encode.rs](../../euhedral-media/src/encode.rs): `VideoEncoder`, `EncodeSession`, `EncodeConfig`, `IntraRefreshConfig`, `EncodeInput`, `EncodeMeta`, `EncodeStatus`, and `RateControl`.
- [stats.rs](../../euhedral-media/src/stats.rs): `DriverCallStat`, `NvencDriverStats`, and `DEFAULT_SLOW_DRIVER_CALL_THRESHOLD_NS`.
- [lock_runner.rs](../../euhedral-media/src/lock_runner.rs): `BitstreamLocker`, `BitstreamLockRunner`, `KeyFrameLockRunner`, `LockRequest`, and `LockOutcome`.
- [nvenc/config.rs](../../euhedral-media/src/nvenc/config.rs), [nvenc/session.rs](../../euhedral-media/src/nvenc/session.rs), and [nvenc/encoder.rs](../../euhedral-media/src/nvenc/encoder.rs): `NvencConfig`, `NvencSurfaceRegistration`, `NvencBitstreamLocker`, and `NvencEncoder`.

This page omits fault propagation, staged reconfiguration, and teardown ordering. See [faults and teardown](04-faults-and-teardown.md).
