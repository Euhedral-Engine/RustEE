# Platform Engines (`uring`, `positional`, `win`)

Each `AsyncIo` instance delegates OS operations to one internal `Engine` implementation chosen at `AsyncIo::open_with_options`.

## 1. Linux & Android `io_uring` Transport ([`src/uring.rs`](../../../../euhedral-io/src/uring.rs))

### Per-Thread Rings, `ClaimCell` Submission, and Cancel Reserve

- **Lock-free ring table:** `UringTransport::rings` is a fixed `Box<[OnceLock<Arc<Ring>>]>` sized by `AsyncIoOptions::max_rings` (default `256`) indexed by `ring_count: AtomicUsize` (cached per thread in `thread_local! static MINE`). Each `Ring` opens `ring_entries` (default `256`) SQEs and `ring_entries * cq_multiplier` (default `512`) CQEs, and advances its `IoTimeline` on every CQE reaped so parked `StageError::Retry` work wakes automatically.
- **Direct SQ submission and `StageGraph` backpressure ([`src/stages.rs`](../../../../euhedral-io/src/stages.rs), [`src/transport.rs`](../../../../euhedral-io/src/transport.rs)):**
  - Single-shot operations claim the thread's `Ring` via `sq.try_claim()` (`ClaimCell`), allocate an `OpSlab` slot, bind `CancelBinder` strictly before pushing the SQE, and submit directly to the kernel ring.
  - If `sq` is contended or SQ/CQ room is full (respecting `Ring::reserve`), `try_submit_primitive` returns `Busy` with all inputs untouched so `IoStageEngine` promotes the operation into `StageGraph` (`StageError::Retry`) with no private backlog queue.
  - Cross-thread `cancel(OpId)` marks `CANCELLED | CANCEL_NEEDED` atomically in `OpSlab`; if `sq` is free it submits `IORING_OP_ASYNC_CANCEL` directly using the CQ cancel reserve, otherwise it sets `has_pending_cancels` (`SeqCst`) so the active `sq` holder or poller drains `CANCEL_NEEDED` slots directly from `OpSlab`.
  - **CQ cancel reserve (`Ring::reserve`):** Normal operations stop submitting at `capacity - reserve`, reserving CQE headroom exclusively for `IORING_OP_ASYNC_CANCEL` so cancellations complete promptly even when all normal operations stall waiting on silent peers. Linked timeouts use `IORING_OP_LINK_TIMEOUT` (`ABS` on `CLOCK_MONOTONIC`, user data `IGNORED = u64::MAX`).
- **Generation-tagged `OpSlab` & mandatory drop order ([`uring/ops.rs`](../../../../euhedral-io/src/uring/ops.rs)):**
  - Coordinates `open`, `finish_issue`, `request_cancel`, `drain_cancel_needed`, and `take_busy`/`complete` through a single atomic state word per slot, building `msghdr`/`iovec` pointers **in place** only after `Op` rests at its pinned `OpCell` address. Chunk growth respects `slab_min_chunk` and `slab_max_chunk`.
  - **Drop order invariant on `struct Ring`:** `uring: IoUring` is declared **before** `ops: OpSlab<Op>`, so closing the kernel ring fd runs first, and `OpSlab::drop` leaks any chunk containing a non-idle cell so kernel DMA never touches freed memory.

### Capability Probes and Shared Multi-Step Workflows

- **Capability probes:** At open, `UringTransport` enters a ring with `IORING_OP_NOP` (catching seccomp filters that allow `io_uring_setup` yet block `io_uring_enter` with `EPERM`/`EACCES`/`ENOSYS`, while still failing hard on `< 5.12` memlock `ENOMEM`) and probes `IORING_OP_FTRUNCATE` via `IORING_REGISTER_PROBE` (using native `IORING_OP_FTRUNCATE` on Linux `6.9+` and `execute_blocking_step` `ftruncate64(2)` on older kernels).
- **Shared multi-step workflows (`IoStageEngine`):** Short-piece `Read`/`Write`/`Send`/`SendVectored` continuations, `rename_durable` (`renameat` -> `openat` parent -> `fsync` -> `close`, retrying `EINTR` on phases 1-3 and never retrying `close(2)`), `create_dir_all`, and directory `list` (`OpenDir` -> `32 KiB` `getdents64` chunks via `execute_blocking_step` -> `CloseFd`) all run through the portable `StageGraph` workflows in [`src/stages.rs`](../../../../euhedral-io/src/stages.rs).

---

## 2. Linux & Android `positional` Fallback Transport ([`src/positional.rs`](../../../../euhedral-io/src/positional.rs))

Selected automatically when `io_uring` setup or NOP probe returns `EPERM`, `EACCES`, or `ENOSYS` (containers/gVisor), or explicitly via `AsyncIoOptions { positional_io: true, .. }`:

- **Thin `epoll(7)` socket readiness transport (`EpollTransport`):** Socket and promoted stream descriptors register once in a transport-owned `epoll(7)` fd (union of read/write interest inside `SourceCell<EpollState>`). Single-shot socket operations attempt one non-blocking syscall first and register in `epoll` only on `EWOULDBLOCK`/`EAGAIN`/`EINPROGRESS`; if `EpollState` is contended, `try_submit_primitive` returns `Busy` with inputs untouched so `IoStageEngine` promotes and retries via `StageGraph`. When zero sockets are registered, `poll_partition` skips `epoll_wait` completely; when sockets are registered, it calls `epoll_wait(..., 0)` (batched up to `AsyncIoOptions::epoll_events`), wakes ready waiters, handles bounded deadlines (`LimitPassed`) and atomic lock-free cancellations (`Cancelled`), and falls back cleanly on non-epollable descriptors (`EPERM`).
- **Worker-executed file and filesystem operations (`IoStageEngine`):** Positional reads/writes (`pread`/`pwrite`), `open_path`, `open_file`, `rename`, `rename_durable`, `file_len`, `sync_file`, `truncate`, `unlink`, `list`, `create_dir`, and `create_dir_all` run as `BlockingOp` and shared multi-step workflows in [`src/stages.rs`](../../../../euhedral-io/src/stages.rs) (`StageError::Yield` between pieces, `EINTR` retries on every step except `close(2)`, `DT_UNKNOWN` `fstatat` fallback in `list`, durable parent `fsync` in `rename_durable`).
- **Special file semantics:** Offsets failing with `ESPIPE` (pipes, TTYs, char devices) promote to stream `MultiPiece` mode via `EpollTransport`; FIFO and leased-file opens (`ENXIO` / `EWOULDBLOCK`) clear `O_NONBLOCK` on success and park on `StageError::RetryAt` with exponential backoff clamped to `[open_backoff_base, open_backoff_max]` (or `StageError::Yield` when `open_backoff_max == 0`); blocking `connect` and `accept4` sockets toggle `O_NONBLOCK` and restore flags on every exit or drop path.

---

## 3. Windows Engine: IOCP, Kernel `IoRing`, and `SimSys` ([`src/win/`](../../../../euhedral-io/src/win/mod.rs))

- **Dual kernel routes + OS thread pool:**
  1. **IOCP (`Port`):** One completion port per `AsyncIo` polled via `GetQueuedCompletionStatusEx` (`BATCH = 64`, `0` timeout; buffered inside a `SourceCell`). Refuses handles that lack `FILE_FLAG_OVERLAPPED` or have `FILE_SKIP_COMPLETION_PORT_ON_SUCCESS` set.
  2. **Per-thread `IoRing` (`IORING_VERSION_3`):** Dynamically resolved at runtime on Windows 11 22H2+ for file reads/writes **only** when `Sys::ring_probe` confirms a genuine kernel ring (rejecting user-mode-emulated rings), up to `MAX_RINGS = 256` (`FLUSH_ENTRIES = 16`). If a ring submit fails permanently, it retires (`retired: AtomicBool`) while the reaper drains remaining completions, and `AsyncIoOptions { windows_ioring: false, .. }` forces IOCP.
  3. **OS thread pool (`Route::Pool`):** Executes `open_path`, `rename`, `rename_durable` (`MoveFileExW` with `MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH`), `file_len` (`GetFileSizeEx`), `sync_*` (`FlushFileBuffers`), `truncate` (`SetFileInformationByHandle` `FileEndOfFileInfo`), `unlink` (`DeleteFileW`), and directory ops, pushing completions onto a lock-free `MpscQueue` (`Delivery::drop` ensures even a panicking pool job concludes its op).
- **Never-freed `Rec` slab & `Issuing` race guard ([`win/slab.rs`](../../../../euhedral-io/src/win/slab.rs)):**
  - Up to `MAX_OPS` (`2^20 - 1`) `SlotCell<Rec>` records are allocated on demand and **never freed while the engine lives**, ensuring late IOCP `OVERLAPPED` pointers can always be inspected safely without UAF.
  - Slots transition `Idle -> Issuing -> InFlight -> Busy` with a 44-bit generation tag (12-bit on 32-bit targets). If a fast completion packet arrives on IOCP while the submitting thread is still in `Issuing`, `poll` **leaves the packet for the next poll** so the submitter can safely read `OVERLAPPED.Internal != STATUS_PENDING` to distinguish synchronous failures (no packet coming) from NT warning completions (packet queued).
- **Handle-reuse discipline (`forget_socket` / `forget_file`, [`win/handles.rs`](../../../../euhedral-io/src/win/handles.rs)):** Windows recycles closed `HANDLE`/`SOCKET` integer values immediately. Engine-created handles (`open_path`, `socket_for`, `accept`) clean up automatically; for caller-created handles (or handles created by a *different* `AsyncIo`), callers must call `io.forget_socket(raw)` / `io.forget_file(raw)` with zero ops in flight before closing them.
- **Cross-platform simulation (`Sys` trait in [`win/sys.rs`](../../../../euhedral-io/src/win/sys.rs) & [`win/sim.rs`](../../../../euhedral-io/tests/unit/win/sim.rs)):** Every Win32 call routes through `Arc<dyn Sys>` (`RealSys` on `cfg(windows)`, `SimSys` in `cfg(test)` on Linux/macOS/Windows), exercising every `Rec` state transition, short `WSASend`, `IoRing` retirement, `CancelIoEx`, UDP GSO/GRO, and simulated kTLS record path deterministically on every CI run.
