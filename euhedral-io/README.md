# euhedral-io

Asynchronous file, directory, and socket I/O on the RustEE lattice. `AsyncIo` is a thread-safe (`Send + Sync`) I/O front whose operations return immediately and deliver their results as continuation frames emitted to the lattice. See [`../wiki/using/io-and-networking/async-io.md`](../wiki/using/io-and-networking/async-io.md) for application usage and contracts, and [`../wiki/internals/crates/euhedral-io/INDEX.md`](../wiki/internals/crates/euhedral-io/INDEX.md) for this crate's implementation internals.

It builds on [`euhedral-core`](../euhedral-core), [`euhedral-graph`](../euhedral-graph), and [`euhedral-memory`](../euhedral-memory), re-exporting `IoMemory` from `euhedral-memory`. Like the rest of the control plane, it owns no worker threads of its own and never blocks a submitting worker.

## Contents

| Item | What it is |
|---|---|
| [`AsyncIo`](src/lib.rs) | Thread-safe asynchronous file, directory, and socket I/O front with `AsyncIo::attached`, `AsyncIo::unattached`, `unreaped_count`, `complete_gracefully`, `kill_all_and_complete`, `complete`, `is_complete`, `on_complete`, `AsyncIoOptions`, `OpId` (`engine`, `lane`, `token`), `path_has_nul`, `check_path`, and `IoBackend`. |
| [`vectored`](src/vectored.rs), `IoBuf`, `IoDone`, `IoThen`, `IoMemory`, `IoDoneOwned`, `OwnedSlice`, `VectoredBuf`, `VectoredCursor`, `IoDoneVectored`, `Refused`, `OpenSpec` (`Create`), `DirEntry`, `DirEntryKind` | Buffer, vectored buffer and safe slice cursor (`VectoredCursor`, `Send + Sync`), completion outcome, continuation, refusal error (returning caller continuation and buffer untouched), caller-owned memory contract, and directory entry types. |
| [`udp`](src/udp.rs) (`EcnCodepoint`, `UdpSocketOptions`, `UdpCapabilities`, `UdpSendMeta`, `UdpRecvMeta`, `UdpSendDone`, `UdpRecvDone`, `UdpGsoRejected`, `UDP_CMSG_WORDS`, `UDP_CMSG_BYTES`) | Non-blocking UDP socket options, probed capabilities, per-datagram metadata, control-message sizing constants, and completion types. |
| [`ktls`](src/ktls.rs) (`KtlsCipherInfo`, `KtlsSock`, `AsTxSock`, `KtlsProbe`, `TlsRecordType`, `TlsRecvDone`, `TLS_CMSG_WORDS`, `TLS_CMSG_BYTES`, `zeroize_bytes`, `zeroize_value`) | Linux kernel TLS key material, move-only socket type, capability probe, volatile zeroization helpers, control-message sizing constants, and TLS control-record types. |
| `RawFile`, `RawSock`, `OwnedFile`, `OwnedSock` | Platform handle aliases. |
| `Continuation`, `IoFrame` | Closure-based and reusable-frame continuations for completed operations. |

Feature `async-io` (default) builds all of it; without it, or on macOS (no backend yet), the crate is empty.

## Lifecycle and Thread Safety

`AsyncIo` is `Send + Sync`: submissions, cancellations, handle-forgetting calls, and lifecycle transitions may be invoked concurrently from any thread.

- **`AsyncIo::attached(&lattice, options)`:** Opens an `AsyncIo` attached directly to a `ControlPlaneLattice` (`source()` returns `None`).
- **`AsyncIo::unattached(options)`:** Opens an unattached `AsyncIo` driven via `source()`, `LatticeSource`, or hand-driven `reap()` + `pull()`. `AsyncIo::open()` and `AsyncIo::open_with_options(options)` are convenience wrappers over `unattached`.
- **`AsyncIo::complete_gracefully()`:** Idempotent graceful teardown. Refuses new submissions immediately with `Refused` (leaving caller buffers and continuations untouched) while keeping the source open until `pending() == 0` so all in-flight operations finish and deliver their completions, then fires `on_complete` once.
- **`AsyncIo::kill_all_and_complete()`:** Idempotent cancel-and-complete teardown (may also escalate from `complete_gracefully()`). Refuses new submissions immediately with `Refused`, cancels every active operation, keeps the source open until `pending() == 0` so each in-flight continuation runs once with its outcome (a `Cancelled` error, or its real completion if it finished first) and releases its buffers, and fires `on_complete` once after drain. When already idle, `is_complete()` becomes `true` immediately, and `on_complete` fires immediately on an unattached instance or once any active worker visit leaves on an attached instance.
- **`AsyncIo::complete()` (and `Drop`):** Idempotent immediate forced shutdown. Refuses new submissions, completes at once, gives up the remaining ready frames in hand-out order without running frame lifecycle methods (`execute`, `do_finally`, `do_finally_with_error`, or `recycle`: alive frames go to `AsyncIoOptions::dead_letters` with `DeadLetterReason::SourceDropped`, and any other frame is dropped plainly), and fires `on_complete` once after release. Un-reaped in-flight operations run no continuation, and kernel-ring transports keep in-kernel DMA buffers pinned for safety until reaped or ring teardown. A batch already being handed out through readiness or pull can finish after the downstream is notified of completion. If its receiver or consumer panics, the remaining queued frames are released before the panic resumes.
- **`AsyncIo::is_complete()` and `AsyncIo::on_complete(callback)`:** Thread-safe completion query and one-shot completion notification. `on_complete` runs `callback` once after completion finishes across `complete_gracefully()`, `kill_all_and_complete()`, and `complete()` (or immediately on the caller's thread if already complete), and returns `Err(callback)` untouched on duplicate registration. `callback` must not wait.

```
use euhedral_io::{AsyncIo, AsyncIoOptions, IoBackend};

// Portable across supported platforms: `IoUring` or `Positional` on Linux/Android,
// `IoRing` or `Iocp` on Windows. Use `AsyncIo::attached(&lattice, options)` inside a lattice.
let io = AsyncIo::unattached(AsyncIoOptions::default()).unwrap();
println!("asynchronous I/O runs on {} ({:?})", io.backend(), io.backend());
io.complete_gracefully();

# #[cfg(any(target_os = "linux", target_os = "android"))]
# {
// On Linux and Android, force the positional fallback explicitly.
let io = AsyncIo::unattached(AsyncIoOptions {
    positional_io: true,
    ..AsyncIoOptions::default()
})
.unwrap();
assert_eq!(io.backend(), IoBackend::Positional);
io.complete_gracefully();
# }
# #[cfg(windows)]
# {
// On Windows, force completion ports even where the OS offers a kernel IoRing.
let io = AsyncIo::unattached(AsyncIoOptions {
    windows_ioring: false,
    ..AsyncIoOptions::default()
})
.unwrap();
assert_eq!(io.backend(), IoBackend::Iocp);
io.complete_gracefully();
# }
```

## Operations

`AsyncIo` provides non-blocking submission methods for files, directories, and sockets: `read`, `read_into`, `write`, `write_from`, `send`, `recv`, `accept`, `connect`, `send_to`, `open_path` (and `open_file` with raw flags on Linux/Android), `rename`, `rename_durable`, `file_len`, `sync_data`, `sync_all`, `truncate`, `unlink`, `list`, `create_dir`, `create_dir_mode`, `create_dir_all`, and `remove_dir`. Each returns immediately and delivers its outcome to its continuation once finished. If a submission is refused before anything starts (invalid arguments, a closing or completed `AsyncIo`, too many submitting threads, or an unusable Windows handle), it returns `Err(Refused { error, then, buf })` with the continuation and buffer intact and uncalled; `From<Refused<T, B>> for io::Error` lets callers propagate the error with `?`.

- **Reusable-frame completions and vectored sends:** `send_frame_with`, `recv_frame_with`, `send_vectored_frame_with`, `accept_frame_with`, `connect_frame_with`, `send_udp_frame_with`, `recv_udp_frame_with`, `recv_tls_frame_with`, and `send_tls_control_frame_with` accept a `TypedFrame<F>` where `F: IoFrame<Outcome>`, delivering outcomes into `F::complete_io` without allocating a boxed closure per operation. `VectoredBuf` holds up to `MAX_IO_SLICES` (64) `OwnedSlice` entries (`bytes::Bytes` or any `IoMemory` via `OwnedSlice::from_io_memory`). `send_vectored_with` and `send_vectored_frame_with` accept `impl AsTxSock` (`RawSock` or `&KtlsSock`). `set_tcp_nodelay(socket, nodelay)` sets `TCP_NODELAY`. `tcp_conn_info(socket)` (`RawSock` or `&KtlsSock`) reads the kernel round-trip time, minimum round-trip time and send-queue bytes of a connected TCP socket (Linux and Android; `Unsupported` on Windows).
- **Caller-owned memory (`read_into`, `write_from`):** Transfers directly into or out of any `IoMemory` (re-exported from `euhedral-memory`, including `Vec<u8>`, `HostSlotLease`, and `HostAllocation`) with no copy, returning the memory in `IoDoneOwned { buf, result, filled }`. `buf` is `None` only when a kernel ring faults while the kernel may still touch the memory, in which case the value is leaked safely rather than dropped.
- **Filesystem metadata and directories:** `file_len`, `sync_data`, `sync_all`, `truncate` (refuses lengths above `i64::MAX`), `unlink`, `rename`, `rename_durable` (replaces atomically and flushes the destination parent directory; callers still sync the source file beforehand if its data must be durable), `list` (excludes `.` and `..`, unspecified order), `create_dir`, `create_dir_mode`, `create_dir_all`, and `remove_dir`. `create_dir_mode` supplies Unix permissions at creation time, subject to the process umask. Windows ignores the mode. `remove_dir` removes only an empty directory. Paths with interior NUL bytes or code units are refused at entry with `InvalidInput`.
- **Sockets, UDP offloads, and Linux kTLS:** `socket_for(addr)` creates an unconnected stream socket of `addr`'s family without starting an operation. `udp_socket_bind(bind, opts)` configures and probes (`UdpCapabilities`) a non-blocking UDP socket with `PKTINFO`, ECN, and GSO/GRO; receives fail closed on truncated control messages, and GSO rejections map to `UdpGsoRejected`. On Linux, `ktls_probe`, `attach_ktls_ulp`, and `configure_ktls` configure `SOL_TLS` into a move-only `KtlsSock` (`KtlsCipherInfo` has redacted `Debug` and zeroizes on `Drop`); use `recv_tls_*` and `send_tls_control_*` for TLS reads and control records.

## `AsyncIoOptions`

All fields of `AsyncIoOptions` are validated at construction and exposed via `AsyncIo::options()`.

- **Piece sizes:** `read_piece`, `send_piece`, and `write_piece` (`1..=MAX_PIECE`, default `DEFAULT_PIECE` = 256 KiB); `ReadOptions::with_piece` overrides `read_piece` for a single read. Keep the default for buffered files; for `O_DIRECT` files, use a large piece aligned to the device's logical block size (a multiple of 4096 is safe). `write_piece` has no effect on `io_uring`.
- **Backend selection and sizing:** `positional_io` (Linux/Android fallback selection), `windows_ioring` (Windows kernel IoRing toggle), `partitions`, `ring_entries`, `cq_multiplier`, `cancel_reserve_divisor`, `max_rings`, `max_ops_per_slab`, `slab_min_chunk`, `slab_max_chunk`, `work_pool_chunk_size`, `frame_pool_capacity`, `iocp_batch`, `ioring_flush_entries`, and `epoll_events`.
- **Timing, backoff, clock, and dead letters:** `retry_backstop`, `poll_pacing_base` / `poll_pacing_max` (set both to `Duration::ZERO` to disable pacing), `open_backoff_base` / `open_backoff_max` (contended FIFO/lease open retries on the positional backend; set both to `Duration::ZERO` to yield immediately), `clock` (`euhedral_graph::Clock`), and `dead_letters` (`Option<DeadLetterHandle>`).

Completed frames can accumulate until the caller takes them. On `io_uring`, the
kernel ring size limits how much work runs at once. Setting `cancel_reserve_divisor`
to zero keeps only the minimum space for cancellation, so shutdown can still
cancel receives on silent sockets.

## Platforms

- **Linux and Android:** Linux defaults to `io_uring`. Android defaults to `IoBackend::Positional` (`epoll` for sockets and worker-executed file/filesystem calls). On Android systems that allow `io_uring`, set `AsyncIoOptions::positional_io` to `false` to try it. Both platforms fall back to positional I/O when a probe returns `EPERM`, `EACCES`, or `ENOSYS`. Under `io_uring`, a thread releases its ring for reuse on exit. By default its pending operations can end with `ECANCELED` or `EINTR`. Under `Positional`, non-seekable streams (`ESPIPE`, such as pipes and TTYs) run as streams and contended FIFO or leased-file opens retry without blocking workers.
- **Windows:** Uses kernel `IoRing` (`IoBackend::IoRing`) for file reads and writes on Windows 11 22H2+ and I/O completion ports (`IoBackend::Iocp`) for sockets and remaining file operations; synchronous file and directory metadata operations (`open_path`, `rename`, `rename_durable`, `file_len`, `sync_data`, `sync_all`, `truncate`, `unlink`, `list`, `create_dir`, `create_dir_mode`, `create_dir_all`, `remove_dir`) run on the OS thread pool. Handles must be opened overlapped (`FILE_FLAG_OVERLAPPED`) and must not skip the port on success; a handle can serve only one `AsyncIo`. For caller-created handles (or handles created by another `AsyncIo`), call `forget_socket(raw)` or `forget_file(raw)` with zero operations in flight before closing them (no-op on other platforms).
- **macOS:** No backend yet.

### Moving sockets between drivers

Call `io.preserve_socket_operations_on_thread_exit()` before switching drivers
if submitting threads can exit. The call is thread safe and applies to pending
and future accepts, receives and sends for the lifetime of this engine. It
includes UDP and kernel TLS. Keep polling the engine and keep borrowed sockets
open through completion. Connects, files and other backends are unchanged.

## Time Limits and Cancel

`send_with`, `recv_with`, `accept_with`, `connect_with`, and the `*_frame_with` / UDP / kTLS variants accept `OpOptions { limit: Option<Duration> }` and return an `OpId`. `cancel(id)` is non-blocking, thread safe, and idempotent; cancelling an ended operation or an `OpId` from another `AsyncIo` is a no-op.

```no_run
use std::time::Duration;
use euhedral_io::{AsyncIo, Cancelled, IoBuf, IoThen, LimitPassed, OpOptions, RawSock};

fn receive_for_a_second(io: &AsyncIo, socket: RawSock, then: IoThen) {
    let buf = IoBuf { bytes: vec![0; 4096], filled: 0 };
    let options = OpOptions { limit: Some(Duration::from_secs(1)) };
    let id = io.recv_with(socket, buf, options, then).unwrap();
    // Later, from any worker:
    io.cancel(id);
}

/// Distinguishes cancellation, passed limits, and OS errors.
fn why(error: &std::io::Error) -> &'static str {
    if Cancelled::is(error) {
        "cancelled"
    } else if LimitPassed::is(error) {
        "limit passed"
    } else {
        "an error of the system"
    }
}
```

- **Distinct outcomes:** Cancellation produces `ErrorKind::Other` carrying `Cancelled` (never `Interrupted`). An expired limit produces `ErrorKind::TimedOut` carrying `LimitPassed` with `raw_os_error() == None`. OS timeouts (`ETIMEDOUT`) and Windows `ERROR_OPERATION_ABORTED` carry an OS error code and no `LimitPassed` payload.
- **Whole-operation limits and partial progress:** Limits cover the entire operation across all pieces, following `AsyncIoOptions::clock` (on Linux `io_uring`, linked timeouts require kernel 5.6+). Partial early-ended sends report moved bytes via `Cancelled::moved_of(&error)` and `LimitPassed::moved_of(&error)`.

## Build and test

```sh
mise exec -- cargo test -p euhedral-io
```

`AsyncIo`'s tests use a scratch directory beside the test binary, under `target/`.
