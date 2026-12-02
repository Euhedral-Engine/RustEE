# File, Directory, Socket, and kTLS I/O (`AsyncIo`)

[`AsyncIo`](../../../euhedral-io/src/lib.rs) is a `LatticeSource` whose submissions return immediately and whose completions are reaped by a worker key frame (`AsyncIo::reap`) and emitted as lattice frames. Attach `Arc<AsyncIo>` to a lattice via `ControlPlaneLattice::add_upstream(io.clone())` (or drive manually in tests via `io.reap()` then `io.pull(...)`).

On Linux and Android, `AsyncIo::open()` probes `io_uring` (`IoBackend::IoUring`) and falls back automatically to `IoBackend::Positional` only when `io_uring_setup` or `io_uring_enter` fails with `EPERM`, `EACCES`, or `ENOSYS` (such as container seccomp policies); `ENOMEM` (for example `RLIMIT_MEMLOCK` on kernels `< 5.12`) fails the open. On Windows, `AsyncIo::open()` pairs a zero-timeout IOCP with per-thread kernel `IoRing`s for file reads/writes on Windows 11 22H2+ (`IoBackend::IoRing`, or `IoBackend::Iocp` when `AsyncIoOptions::windows_ioring` is `false`).

## Submission, Refusal, and Continuation Contracts

Every `AsyncIo` submission upholds a strict two-outcome contract:

1. **Refused before start (`Err(Refused { error, then, buf })`):** Returned when validation fails (interior NUL in a path, empty `IoMemory` or `VectoredBuf`, `truncate` length `> i64::MAX`, completed `AsyncIo`, slab/thread limit, or unusable handle). Nothing entered the kernel, and both `then` and `buf` are returned untouched (`Refused` implements `Into<io::Error>` for `?`).
2. **Accepted (`Ok(())` or `Ok(OpId)`):** The continuation runs **exactly once** upon completion -- whether the OS operation succeeded, failed, timed out, or was canceled -- handing ownership of the buffer back to the caller.

Choose between two continuation forms:
- **Closure-based (`Continuation<T>` / `IoThen`):** `Box<dyn FnOnce(T) -> FrameBox + Send>`, convenient for one-off or cold file/directory operations.
- **Zero-allocation reusable frame ([`IoFrame<Outcome>`](../../../euhedral-io/src/lib.rs)):** Pass a `TypedFrame<F>` (from a `FrameManager`) to `send_frame_with`, `recv_frame_with`, `send_vectored_frame_with`, `accept_frame_with`, `connect_frame_with`, `send_udp_frame_with`, `recv_udp_frame_with`, `recv_tls_frame_with`, or `send_tls_control_frame_with`. `AsyncIo::reap` invokes `F::complete_io(&mut self, header, outcome)` in place via a static monomorphized function pointer with zero heap allocations. `complete_io` must be O(1), non-blocking, and non-panicking.

## Buffer Ownership: `IoBuf`, `IoMemory`, and `VectoredBuf`

| Buffer Type | Operations | Ownership & Safety Contract |
|---|---|---|
| [`IoBuf`](../../../euhedral-io/src/lib.rs) | `read`, `write`, `send`, `recv`, `recv_tls_*`, `send_udp_*`, `recv_udp_*` | `Vec<u8>` + `filled: usize`. On Windows warning statuses (`ERROR_MORE_DATA`, `WSAEMSGSIZE`), `result` is `Err` while `filled` reports how many bytes arrived. |
| [`IoMemory`](../../../euhedral-io/src/lib.rs) (`unsafe trait`) | `read_into`, `read_into_with`, `write_from` | Zero-copy I/O directly into/from caller regions (`Vec<u8>`, `euhedral_memory::HostSlotLease`, `HostAllocation`). **Safety contract:** the backing bytes must be initialized, moving `Self` must neither move the backing region (ruling out inline arrays) **nor perform a unique-ownership retag that invalidates raw pointers derived before the move** (ruling out `Box<[u8]>`, whose move invalidates raw pointers under Stacked Borrows unless wrapped behind a raw pointer), and the region must remain exclusively owned by `AsyncIo` until `IoDoneOwned { buf, result, filled }` runs. `buf` is `Some(mem)` on all completions *except* when a kernel ring breaks while DMA may still be active, in which case `AsyncIo` leaks `mem` (`buf == None`) to prevent use-after-free. |
| [`VectoredBuf`](../../../euhedral-io/src/vectored.rs) | `send_vectored_with`, `send_vectored_frame_with` | Scatter-gather list of [`OwnedSlice`](../../../euhedral-io/src/vectored.rs) (`Bytes` or `OwnedSlice::from_io_memory`), storing up to `INLINE_IO_SLICES` (`8`) inline and up to `MAX_IO_SLICES` (`64`) total (`<= MAX_PIECE`). Empty slices are ignored on push; short writes advance an internal cursor automatically across `send_piece` windows. |

## File and Directory Operations

- **Descriptor lifetime:** For `read*`, `write*`, `file_len`, `sync_data`, `sync_all`, and `truncate`, the caller must keep `RawFile` open until the continuation runs. Bad descriptors complete asynchronously with `EBADF` / `ERROR_INVALID_HANDLE` rather than refusing at entry.
- **Durable rename (`rename_durable` vs. `rename`):** `rename_durable(from, to, then)` atomically replaces `to` with `from` and flushes the destination parent directory (`renameat` -> `openat(parent)` -> `fsync` -> `close` on Linux; `MoveFileExW` with `MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH` on Windows). **Caller contract:** `rename_durable` flushes the directory entry, *not* `from`'s data blocks -- call `sync_data` or `sync_all` on `from` first if file contents must be durable before replacement becomes visible.
- **Directories:** `list` returns `Vec<DirEntry>` (`File`, `Dir`, `Symlink`, `Other`), excluding `.` and `..`, in filesystem order. `create_dir_all` creates missing parents iteratively and succeeds if the target already exists as a directory or symlink to a directory.

## Sockets, Deadlines, Cancellation, and UDP Offloads

- **Client stream sockets (`socket_for`):** Call `io.socket_for(peer_addr)` to create an unconnected, non-blocking/overlapped `OwnedSock` ready for `connect_with` / `connect_frame_with`.
- **Timeouts and `cancel(OpId)`:** `OpOptions { limit: Option<Duration> }` bounds the *entire* socket operation (across all `send_piece` chunks). `io.cancel(op_id)` is non-blocking, callable from any thread, and generation-safe across slot reuse and distinct `AsyncIo` instances.
  - Inspect errors with `Cancelled::is(&err)` (`ErrorKind::Other`, never `Interrupted`) and `LimitPassed::is(&err)` (`ErrorKind::TimedOut` with no `raw_os_error`).
  - Partial stream sends report transferred bytes via `Cancelled::moved_of(&err)` and `LimitPassed::moved_of(&err)`. Because stream framing is now indeterminate, close a stream socket after an early-terminated send, and always drop a socket whose `connect` ended early.
- **UDP (`udp_socket_bind`):** Binds a non-blocking UDP socket configured with `UdpSocketOptions` (`PKTINFO`, ECN, GRO, DF, dual-stack) and returns `(OwnedSock, UdpCapabilities)`. `recv_udp_*` fails closed if ancillary data truncates (`MSG_CTRUNC`); `send_udp_*` surfaces `UdpGsoRejected` if the kernel rejects a `gso_stride` batch so callers can disable GSO dynamically.

## Linux Kernel TLS (`SOL_TLS` and `KtlsSock`)

1. Probe kernel cipher support once via `io.ktls_probe()` (`KtlsProbe::Supported { tls12_gcm, tls13_gcm, chacha20 }` or `Unsupported`).
2. Complete the TLS 1.2/1.3 handshake in userspace, then call `io.attach_ktls_ulp(&sock)` **before** extracting secrets from `rustls` (because secret extraction consumes the userspace TLS state).
3. Extract move-only [`KtlsCipherInfo`](../../../euhedral-io/src/ktls.rs) keys (volatile-zeroized on drop, redacted `Debug`) and call `io.configure_ktls(sock, tx, rx) -> Result<KtlsSock, (io::Error, OwnedSock)>`. **Failure contract:** if `configure_ktls` fails (for example `TLS_TX` installed before `TLS_RX` failed), close the returned `OwnedSock` immediately -- never reuse it as plaintext TCP.
4. [`KtlsSock`](../../../euhedral-io/src/ktls.rs) cannot be passed to `recv_with`; receive via `recv_tls_with` / `recv_tls_frame_with` (which demuxes `TLS_GET_RECORD_TYPE` into `TlsRecvDone` and fails closed on `MSG_CTRUNC` or missing record type), send application data via `send_vectored_*(&ktls_sock, ...)`, and send TLS alerts (`close_notify`) via `send_tls_control_*`.

## Windows Handle Rules and `AsyncIo` Teardown

- **Windows IOCP association:** Every Windows file or socket handle used with `AsyncIo` must be opened for overlapped I/O (`open_path`, `socket_for`, and accepted sockets satisfy this) and can bind to **at most one `AsyncIo` instance for its entire lifetime**. Before closing a **caller-created** handle (or a handle created by a *different* `AsyncIo`), wait until zero operations are in flight on it and call `io.forget_socket(raw)` or `io.forget_file(raw)` so OS handle-value reuse is not misidentified.
- **Dropping `AsyncIo`:** Drain in-flight operations (`io.pending() == 0`) before dropping `AsyncIo`. On drop, continuations already reaped into the ready queue are dropped plainly (no lifecycle method runs), or, when they are alive and `AsyncIoOptions::dead_letters` holds a `DeadLetterHandle`, sent to that queue with `DeadLetterReason::SourceDropped`, whereas operations still in flight inside `io_uring` or Windows IOCP/`IoRing` intentionally leak their buffers (`mem::forget`) so kernel DMA cannot corrupt freed heap memory.
