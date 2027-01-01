# File, Directory, Socket, and kTLS I/O (`AsyncIo`)

[`AsyncIo`](../../../euhedral-io/src/lib.rs) is a `LatticeSource`. Submissions return at once and each completion runs as a lattice frame. Attach `Arc<AsyncIo>` with `ControlPlaneLattice::add_upstream(io.clone())`. In tests, call `io.reap()` then `io.pull(...)`. Submitting is safe from any thread.

On Linux and Android, `AsyncIo::open()` uses `io_uring` (`IoBackend::IoUring`) and falls back to `IoBackend::Positional` only when the kernel refuses it with `EPERM`, `EACCES` or `ENOSYS` (such as a container seccomp policy). Other errors, such as `ENOMEM`, fail the open. On Windows it uses `IoBackend::IoRing` on Windows 11 22H2+, or `IoBackend::Iocp` when `AsyncIoOptions::windows_ioring` is `false`.

On io_uring a thread releases its ring for reuse on exit. By default pending
operations can fail when the submitting thread exits. Call the thread-safe
`io.preserve_socket_operations_on_thread_exit()` before handing off a driver
to keep pending and future accepts, receives and sends alive. This choice
lasts for the life of that engine. Keep borrowed sockets open until completion.
Connects and file operations keep their original behavior.

## Submission, Refusal, and Continuation Contracts

Every submission has one of two outcomes:

1. **Refused before start (`Err(Refused { error, then, buf })`):** Returned for bad input (interior NUL in a path, empty `IoMemory` or `VectoredBuf`, `truncate` length `> i64::MAX`), a completed `AsyncIo`, a full limit, or an unusable handle. Nothing started, and `then` and `buf` come back untouched (`Refused` implements `Into<io::Error>` for `?`).
2. **Accepted (`Ok(())` or `Ok(OpId)`):** The continuation runs **exactly once**, whether the operation succeeded, failed, timed out or was canceled, and gives the buffer back.

Choose between two continuation forms:
- **Closure-based (`Continuation<T>` / `IoThen`):** `Box<dyn FnOnce(T) -> FrameBox + Send>`, convenient for one-off operations.
- **Reusable frame ([`IoFrame<Outcome>`](../../../euhedral-io/src/lib.rs)):** Pass a `TypedFrame<F>` (from a `FrameManager`) to the `*_frame_with` calls (`send_frame_with`, `recv_frame_with`, `accept_frame_with`, `connect_frame_with`, and the vectored, UDP and TLS variants). Completion calls `F::complete_io(&mut self, header, outcome)`, which must be short, non-blocking and non-panicking.

## Buffer Ownership: `IoBuf`, `IoMemory`, and `VectoredBuf`

| Buffer Type | Operations | Ownership & Safety Contract |
|---|---|---|
| [`IoBuf`](../../../euhedral-io/src/lib.rs) | `read`, `write`, `send`, `recv`, `recv_tls_*`, `send_udp_*`, `recv_udp_*` | `Vec<u8>` plus `filled: usize`. On Windows warning statuses (`ERROR_MORE_DATA`, `WSAEMSGSIZE`), `result` is `Err` while `filled` reports the bytes that arrived. |
| [`IoMemory`](../../../euhedral-memory/src/io.rs) (`unsafe trait`) | `read_into`, `read_into_with`, `write_from` | I/O directly into or from your own memory (`Vec<u8>`, `euhedral_memory::HostSlotLease`, `HostAllocation`). Defined in `euhedral-memory` and re-exported by `euhedral-io`. **Safety contract:** the bytes must be initialized, moving `Self` must not move the backing region (no inline arrays, no `Box<[u8]>`), and `AsyncIo` owns the region until `IoDoneOwned { buf, result, filled }` runs. `buf` is `None` only when a kernel ring broke while the device may still write; `AsyncIo` then leaks the memory on purpose. |
| [`VectoredBuf`](../../../euhedral-io/src/vectored.rs) | `send_vectored_with`, `send_vectored_frame_with` | Scatter-gather list of [`OwnedSlice`](../../../euhedral-io/src/vectored.rs) (`Bytes` or `OwnedSlice::from_io_memory`), up to `MAX_IO_SLICES` (`64`). Empty slices are ignored on push. |

## File and Directory Operations

- **Descriptor lifetime:** For `read*`, `write*`, `file_len`, `sync_data`, `sync_all`, and `truncate`, the caller must keep `RawFile` open until the continuation runs. A bad descriptor completes with `EBADF` / `ERROR_INVALID_HANDLE` instead of refusing.
- **Durable rename (`rename_durable` vs. `rename`):** `rename_durable(from, to, then)` atomically replaces `to` with `from` and flushes the destination parent directory. **Caller contract:** `rename_durable` flushes the directory entry, *not* `from`'s data blocks -- call `sync_data` or `sync_all` on `from` first if file contents must be durable before replacement becomes visible.
- **Directories:** `list` returns `Vec<DirEntry>` (`File`, `Dir`, `Symlink`, `Other`), excluding `.` and `..`, in filesystem order. `create_dir_all` creates missing parents and succeeds if the target already exists as a directory or symlink to a directory.

## Sockets, Deadlines, Cancellation, and UDP Offloads

- **Client stream sockets (`socket_for`):** Call `io.socket_for(peer_addr)` to create an unconnected `OwnedSock` ready for `connect_with` / `connect_frame_with`.
- **Timeouts and `cancel(OpId)`:** `OpOptions { limit: Option<Duration> }` bounds the whole socket operation. `io.cancel(op_id)` is non-blocking and callable from any thread. A stale `OpId` is ignored.
  - Inspect errors with `Cancelled::is(&err)` (`ErrorKind::Other`, never `Interrupted`) and `LimitPassed::is(&err)` (`ErrorKind::TimedOut` with no `raw_os_error`).
  - Partial stream sends report transferred bytes via `Cancelled::moved_of(&err)` and `LimitPassed::moved_of(&err)`. Because stream framing is now indeterminate, close a stream socket after an early-terminated send, and always drop a socket whose `connect` ended early.
- **UDP (`udp_socket_bind`):** Binds a UDP socket configured with `UdpSocketOptions` (`PKTINFO`, ECN, GRO, DF, dual-stack) and returns `(OwnedSock, UdpCapabilities)`. `recv_udp_*` fails if ancillary data is truncated. `send_udp_*` returns `UdpGsoRejected` if the kernel rejects a `gso_stride` batch, so you can turn GSO off.

## Linux Kernel TLS (`SOL_TLS` and `KtlsSock`)

1. Probe kernel cipher support once via `io.ktls_probe()` (`KtlsProbe::Supported { tls12_gcm, tls13_gcm, chacha20 }` or `Unsupported`).
2. Complete the TLS 1.2/1.3 handshake in userspace, then call `io.attach_ktls_ulp(&sock)` **before** extracting secrets from `rustls` (secret extraction consumes the userspace TLS state).
3. Extract move-only [`KtlsCipherInfo`](../../../euhedral-io/src/ktls.rs) keys (zeroized on drop, redacted `Debug`) and call `io.configure_ktls(sock, tx, rx) -> Result<KtlsSock, (io::Error, OwnedSock)>`. **Failure contract:** if `configure_ktls` fails (for example `TLS_TX` installed before `TLS_RX` failed), close the returned `OwnedSock` immediately -- never reuse it as plaintext TCP.
4. [`KtlsSock`](../../../euhedral-io/src/ktls.rs) cannot be passed to `recv_with`; receive via `recv_tls_with` / `recv_tls_frame_with`, send application data via `send_vectored_*(&ktls_sock, ...)`, and send TLS alerts (`close_notify`) via `send_tls_control_*`.

## Windows Handle Rules and `AsyncIo` Teardown

- **Windows IOCP association:** Every Windows file or socket handle used with `AsyncIo` must be opened for overlapped I/O (`open_path`, `socket_for`, and accepted sockets satisfy this) and binds to **at most one `AsyncIo` for its lifetime**. Before closing a handle you created (or one made by a different `AsyncIo`), wait until no operation is in flight on it and call `io.forget_socket(raw)` or `io.forget_file(raw)`.
- **Dropping `AsyncIo`:** Drain in-flight operations (`io.pending() == 0`) before dropping `AsyncIo`. On drop, completed continuations that have not run are dropped without a finalizer, or sent to `AsyncIoOptions::dead_letters` with `DeadLetterReason::SourceDropped` when that handle is set. Operations still in flight leak their buffers on purpose.
