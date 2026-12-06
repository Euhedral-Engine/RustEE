# Platform Engines (`uring`, `positional`, `win`)

Each `AsyncIo` instance delegates OS operations to one internal `Engine` implementation chosen at `AsyncIo::open_with_options`.

## 1. Linux & Android `io_uring` Engine ([`src/uring.rs`](../../../../euhedral-io/src/uring.rs))

### Per-Thread Rings, `ClaimCell` Submission, and Cancel Reserve

- **Lock-free ring table:** `Uring::rings` is a fixed `Box<[OnceLock<Arc<Ring>>]>` of `MAX_RINGS` (`256`) slots indexed by `ring_count: AtomicUsize` (cached per thread in `thread_local! static MINE`). Each `Ring` opens `RING_ENTRIES` (`256`) SQEs and `512` CQEs.
- **Contention-free SQ handoff (`Ring::sq`, `incoming`, `Backlog`):**
  - Any submitter, cross-thread `cancel(OpId)`, or short-piece reap resumption offers its `Item` (`One`, `Linked(Box<[squeue::Entry; 2]>, deadline_ns)`, or `Cancel(user_data)`) to `Ring::incoming` (`MpscQueue`), sets `needs_flush = true` (`SeqCst`), and tries `sq.try_claim()` (`ClaimCell<Queue>`).
  - If `sq` is held by another thread, the caller returns immediately; the holder releases via `release_seq_cst()` and re-drains whenever `needs_flush` is set.
  - [`uring/backlog.rs`](../../../../euhedral-io/src/uring/backlog.rs) buffers items waiting for `in_kernel < capacity - reserve` in a FIFO + `IndexedHeap` of deadlines: an operation canceled or expiring while still in `Backlog` finishes directly into `Queue::ended` without ever entering the kernel!
  - **CQ cancel reserve (`Ring::reserve`):** Normal operations stop submitting at `capacity - reserve`, reserving CQE headroom exclusively for `IORING_OP_ASYNC_CANCEL` so cancellations complete promptly even when all normal operations stall waiting on silent peers. Linked timeouts use `IORING_OP_LINK_TIMEOUT` (`ABS` on `CLOCK_MONOTONIC`, user data `IGNORED = u64::MAX`).
- **Generation-tagged `OpSlab` & mandatory drop order ([`uring/ops.rs`](../../../../euhedral-io/src/uring/ops.rs)):**
  - Coordinates `submit`, `cancel`, short-piece `begin_resubmit`, and `reap_one` through a single atomic state word per slot, building `msghdr`/`iovec` pointers **in place** only after `Op` rests at its pinned `OpCell` address.
  - **Drop order invariant on `struct Ring`:** `uring: IoUring` is declared **before** `ops: OpSlab<Op>`, so closing the kernel ring fd runs first, and `OpSlab::drop` calls `mem::forget` on every slot still active in the kernel so DMA never touches freed memory.

### Multi-Step Kernel State Machines on `uring`

- **Capability probes:** At open, `Uring` enters a ring with `IORING_OP_NOP` (catching seccomp filters that allow `io_uring_setup` yet block `io_uring_enter` with `EPERM`/`EACCES`/`ENOSYS`, while still failing hard on `< 5.12` memlock `ENOMEM`) and probes `IORING_OP_FTRUNCATE` via `IORING_REGISTER_PROBE` (using native `Ftruncate` on Linux `6.9+` and a `NOP` SQE + `ftruncate64(2)` reap fallback on older kernels).
- **`rename_durable`:** Runs a 4-phase state machine (`renameat` -> `openat` destination parent with `O_RDONLY | O_DIRECTORY | O_CLOEXEC` -> full `fsync` -> `close`), retrying `EINTR` on phases 1-3, **never** retrying `close(2)` on `EINTR` (POSIX fd table already closed it), and always closing the parent fd even if `fsync` fails.
- **Directory `list` & `create_dir_all`:** `list` runs `IORING_OP_OPENAT` -> bounded `32 KiB` `getdents64` chunks separated by `IORING_OP_NOP` yields (resolving `DT_UNKNOWN` entries via `IORING_OP_STATX` with `AT_SYMLINK_NOFOLLOW`) -> `IORING_OP_CLOSE`. `create_dir_all` steps an iterative parent path stack (`linux::CreateDirAllStack`) through `IORING_OP_MKDIRAT` and `IORING_OP_STATX`.

---

## 2. Linux & Android `positional` Fallback Engine ([`src/positional.rs`](../../../../euhedral-io/src/positional.rs))

Selected automatically when `io_uring` setup or NOP probe returns `EPERM`, `EACCES`, or `ENOSYS` (containers/gVisor), or explicitly via `AsyncIoOptions { positional_io: true, .. }`:

- **Zero-timeout `epoll` + budgeted attempts:** Socket/pipe descriptors register once in an engine-owned `epoll(7)` fd (union of read/write interest). Each `reap` performs at most **one** `epoll_wait(..., 0)` (`O(ready)` work; `0` waiting ops scanned when idle), checks `IndexedHeap` deadlines/retries in `O(1)`, and executes at most `attempts_per_poll` (`64`) synchronous piece/syscall attempts -- capping each operation at `pieces_per_turn` (`4`) consecutive pieces when multiple operations are ready, or up to `64` pieces for a lone file transfer.
- **Special file semantics:** Offsets failing with `ESPIPE` (pipes, TTYs, char devices) transparently switch to stream `read`/`write`; FIFO `open_path` opens with `O_NONBLOCK` then clears the flag (retrying write-opens failing with `ENXIO` at exponential `1, 2, 4 .. 64` visit gaps so `open_path` never blocks on a missing reader); `F_SETLEASE` `EWOULDBLOCK` retries up to `45 s` (or operation `limit`); blocking `connect` / `accept4` sockets toggle `O_NONBLOCK` and restore flags on every exit/drop path.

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
