# euhedral-io

Asynchronous file and socket I/O on the RustEE lattice. `AsyncIo` is a `LatticeSource` of
continuations: each operation returns at once, and its result reaches a continuation that builds the frame the source emits. See [`../wiki/using/io-and-networking/async-io.md`](../wiki/using/io-and-networking/async-io.md) for application usage and contracts, and [`../wiki/internals/crates/euhedral-io/INDEX.md`](../wiki/internals/crates/euhedral-io/INDEX.md) for this crate's implementation internals.

Its operations are reads, writes, sends, receives, accepts and connects.

It builds on [`euhedral-core`](../euhedral-core). It does not re-export it: import `Frame`, `LatticeSource` and the rest from there. `euhedral-net` builds on this crate for TCP, UDP and kTLS transport. Like the rest of the control plane it owns no thread and nothing in it waits.

## Contents

| Item | What it is |
|---|---|
| [`AsyncIo`](src/lib.rs) | A `LatticeSource` of continuations behind file and socket operations, with `AsyncIoOptions` and `IoBackend`. |
| `IoBuf`, `IoDone`, `IoThen`, `IoMemory`, `IoDoneOwned`, `OwnedSlice`, `VectoredBuf`, `IoDoneVectored`, `Refused`, `OpenSpec` (`Create`), `DirEntry`, `DirEntryKind` | The buffer, vectored buffer, result, continuation, refusal error (handing the continuation and buffer back), owned-memory contract, and directory entry types. |
| `EcnCodepoint`, `UdpSocketOptions`, `UdpCapabilities`, `UdpSendMeta`, `UdpRecvMeta`, `UdpSendDone`, `UdpRecvDone`, `UdpGsoRejected` | Non-blocking UDP socket options, probed capabilities, per-datagram metadata, and completion types. |
| `KtlsCipherInfo`, `KtlsSock`, `AsTxSock`, `KtlsProbe`, `TlsRecordType`, `TlsRecvDone` | Linux kernel TLS key material, the move-only socket type, the capability probe, and TLS control-record types. |
| `RawFile`, `RawSock`, `OwnedFile`, `OwnedSock` | The handle aliases of the platform. |
| `Continuation`, `IoFrame` | Closure-based and reusable-frame continuations for completed operations. |
| [`uring`](src/uring.rs) | The io_uring engine, on Linux and Android. |
| [`positional`](src/positional.rs) | The fallback engine, on Linux and Android, for a system that refuses io_uring. |
| [`win`](src/win/mod.rs) | The Windows engines: IoRing and completion ports. |

Feature `async-io` (default) builds all of it; without it, or on macOS (no engine yet), the crate is empty.

## `AsyncIo`

`AsyncIo` does file, directory and socket I/O that holds no worker: `read`, `read_into`, `write`, `write_from`, `send`, `recv`, `accept`,
`open_path` (and `open_file` with raw flags on Linux), `rename`, `rename_durable`, `file_len`, `sync_data`, `sync_all`,
`truncate`, `unlink`, `list`, `create_dir`, `create_dir_all`, `send_to` and `connect` each
return at once, and the operation's `IoDone` (its buffer back, and the bytes moved or the error)
reaches the `IoThen` continuation, which builds the frame the source emits. If a submission is refused
before anything starts (invalid arguments, a completed source, too many submitting threads, or an
unusable Windows handle), it returns `Err(Refused { error, then, buf })` with the continuation (and any
buffer) intact and uncalled; `From<Refused<T, B>> for io::Error` lets callers that only want the error
propagate it with `?`. Handles are the
platform's: descriptors on Linux and Android, `HANDLE`s and `SOCKET`s on Windows (the aliases
`RawFile`, `RawSock`, `OwnedFile` and `OwnedSock`). The `AsyncIo` type is the same everywhere.

**Piece size.** A read, send or write moves its bytes in pieces. `AsyncIoOptions::read_piece`, `send_piece` and `write_piece` (each 1 to `MAX_PIECE`, 2 GiB less
4 KiB; `open_with_options` refuses anything else, naming the value) set the size of a piece, and `ReadOptions::with_piece(n)` on `read_with` and
`read_into_with` sets it for one read, so one `AsyncIo` can hold buffered and direct files. All three default to `DEFAULT_PIECE` (256 KiB). For a buffered file keep the default small piece, which bounds how long
one call holds a worker. For a direct file a large piece (up to `MAX_PIECE`) is recommended. A direct file's piece must be a multiple of the device's logical block size (a multiple of 4096 is safe),
which the crate cannot check and the kernel enforces. `write_piece` has no effect on io_uring. On the positional engine a worker waits for each piece, so size it with that in mind.

`file_len(file, then)` finds the length of an open file without blocking the caller. `then` gets `io::Result<u64>`: the size at the moment it was read, or the
system's error (a bad descriptor ends with `EBADF` on Linux and Android, `ERROR_INVALID_HANDLE` (6) on Windows). The file must stay open until `then` runs. Where the length
does not fit a `usize` (a 32-bit target) it ends with an overflow error.

`sync_data(file, then)` and `sync_all(file, then)` flush an open file to storage without blocking the submitting
worker (on Windows both flush data and metadata).
`truncate(file, len, then)` shrinks or zero-extends an open file to `len` bytes. Lengths above `i64::MAX` are refused at entry with `InvalidInput`, returning `then` intact in `Refused`.
`unlink(path, then)` removes a file, never a directory; paths containing an interior
NUL byte are refused at entry. For `sync_data`, `sync_all` and `truncate`, `file` must stay open until `then` runs,
and a bad handle ends in completion with the system error (`EBADF` on Linux and Android, `ERROR_INVALID_HANDLE` (6)
on Windows) rather than failing at submission.

`rename_durable(from, to, then)` atomically replaces `to` with `from` and flushes the destination directory
entry to stable storage. Callers that want `from`'s data durable before the replacement becomes visible must still
sync `from` before calling `rename_durable`. Paths containing an interior NUL byte are refused at entry with
`InvalidInput` naming the rejected path and leaving `then` intact and uncalled. Use `rename` when parent
directory durability is not needed.

`list(path, then)`, `create_dir(path, then)` and `create_dir_all(path, then)` enumerate and create directories
asynchronously. `list` delivers `io::Result<Vec<DirEntry>>` with each entry's `OsString` name and
`DirEntryKind` (`File`, `Dir`, `Symlink`, or `Other`), excluding `.` and `..`, in unspecified filesystem order.
`create_dir` creates one directory (`AlreadyExists` if it exists, `NotFound` if its parent is missing); `create_dir_all`
creates any missing parents, succeeds if `path` is already a directory or a symlink to one, and fails if an existing
component is not a directory. Paths containing interior NUL bytes or code units are refused at entry with `InvalidInput`
and `then` untouched; an empty path is accepted and fails in completion with `NotFound`.

`socket_for(addr)` makes the socket a client's `connect` needs: a new, unconnected stream socket of the address's
family (IPv4 or IPv6), owned by the result, so that dropping it closes it. It is no operation: nothing is in
flight on it and `pending` does not count it. A connect that ended early leaves it in an unknown state: drop it.

**Reusable-frame completions, vectored sends, and `set_tcp_nodelay`.** Alongside the closure-based
`*_with` methods, `AsyncIo` provides `send_frame_with`, `recv_frame_with`, `send_vectored_frame_with`,
`accept_frame_with`, `connect_frame_with`, `send_udp_frame_with`, `recv_udp_frame_with`, `recv_tls_frame_with`,
and `send_tls_control_frame_with`. Each takes a reusable `TypedFrame<F>` where `F: IoFrame<Outcome>`; the
completion calls `F::complete_io(&mut self, header: &mut FrameHeader, outcome: Outcome)`, so a steady-state loop allocates no closure per operation. On refusal the `TypedFrame<F>` comes back untouched in `Refused`. `VectoredBuf` holds scatter-gather
`OwnedSlice` entries (at most `MAX_IO_SLICES` = 64); `OwnedSlice` wraps `bytes::Bytes`
or any `IoMemory` (`OwnedSlice::from_io_memory`). `send_vectored_with` and `send_vectored_frame_with` accept
`impl AsTxSock` (`RawSock` or `&KtlsSock`) and send the buffers in order, continuing across short writes. `set_tcp_nodelay(socket, nodelay)` synchronously sets `TCP_NODELAY`.

**Non-blocking UDP with `PKTINFO`, ECN, and GSO/GRO.** `udp_socket_bind(bind, opts)` creates, configures
(`IPV6_V6ONLY`, `SO_RCVBUF`/`SO_SNDBUF`, don't-fragment, `PKTINFO`, ECN, GRO), probes (`UdpCapabilities`), and
binds a non-blocking UDP socket. `send_udp_with` / `send_udp_frame_with` and `recv_udp_with` /
`recv_udp_frame_with` send and receive datagrams with their metadata. Receives fail closed on a truncated control message; GSO rejections (`EIO`/`EINVAL` on
Linux, `WSAEINVAL`/31 on Windows when `gso_stride` is set) map to `UdpGsoRejected`.

**Linux kernel TLS (`SOL_TLS`) and `KtlsSock`.** `ktls_probe()` reports which kernel cipher families are available
(`KtlsProbe::Supported { tls12_gcm, tls13_gcm, chacha20 }` or `Unsupported`, always `Unsupported` on Windows). Callers run `attach_ktls_ulp(&sock)`
first while userspace TLS state is still intact, then `configure_ktls(sock, tx, rx)` with move-only
`KtlsCipherInfo` (private fields, redacted `Debug`, zeroized on `Drop`) to
produce a move-only `KtlsSock` (returning `(error, sock)` on failure; if the transmit side was set before the receive side
failed, close `sock` rather than reusing it as plain TCP). `KtlsSock` cannot
be passed to plain `recv_with` / `recv_frame_with`: use `recv_tls_with` / `recv_tls_frame_with`
(which report the record type in `TlsRecvDone` and fail closed on a truncated control message or a missing
record type on a non-EOF read). Outbound TLS control records (such as `TlsRecordType::ALERT` `close_notify`) use
`send_tls_control_with` / `send_tls_control_frame_with`, while vectored application data
goes through `send_vectored_with` / `send_vectored_frame_with` on `&KtlsSock`.

**Lifecycle and reaping.** `AsyncIo` is thread safe (`Send + Sync`). Construct with `AsyncIo::attached(&lattice, options)` to attach directly to a `ControlPlaneLattice` (`source()` returns `None`), or with `AsyncIo::unattached(options)` (`open()` / `open_with_options(options)`) to drive via `source()`, `LatticeSource`, or hand-driven `AsyncIo::reap` + `pull`. In a lattice, `request` polls completions within demand and emits ready frames directly. Call `complete_gracefully` to refuse new submissions while draining in-flight operations to completion, or `complete` for immediate shutdown. On `complete` or when the last reference to an `AsyncIo` drops, every continuation frame already reaped and not yet handed out is given up in hand-out order: an alive one goes to the `AsyncIoOptions::dead_letters` handle if one is set, and any other is dropped plainly, with no lifecycle method run; operations still in flight run no continuation.

**Reads and writes with memory you own.** `read_into(file, offset, buf, then)` reads straight into, and
`write_from(file, offset, buf, then)` writes straight from, a region the caller owns, such as a pinned host
arena or mapped region, so the bytes move in place with no copy. `buf` is any `IoMemory`: an `unsafe` trait
whose implementor promises that the region is initialized, stays put when the value moves (and the move claims
no unique ownership of it, which excludes `Box<[u8]>`), and is exclusively the operation's from submission
until `then` gets the value back in an `IoDoneOwned { buf, result, filled }` (`Vec<u8>` implements it).
For `read_into`, the result is a `read`'s: `Ok(n)` with `n` the region's length or less where the file ended,
`UnexpectedEof` for a read that finds no bytes, and `filled` is the bytes that arrived. For `write_from`, the result is a `write`'s: `Ok(n)` with `n == buf.len()`
once every byte moved, or an error (`WriteZero` if nothing was written), and `filled` is the total bytes
written. The memory comes back whether the
operation succeeded or failed, and `then` always runs once submitted (on a refused submission, nothing starts
and both `buf` and `then` come back uncalled in `Refused`; an empty region is refused). The one case where
`buf` is `None` is a ring that broke while the kernel may still have been touching the region: the value is
leaked (never dropped) and `result` is the ring's failure. `read` and `write` stay as they were, for a `Vec`-backed `IoBuf`.

## Platforms

- **Linux and Android:** io_uring, or the positional fallback (below). An operation belongs to the thread that submitted it: io_uring cancels it when that thread exits.
- **Windows:** completion ports, and an IoRing for file reads and writes where the OS has a
  kernel ring (Windows 11 22H2 and later). `AsyncIoOptions { windows_ioring: false, ..AsyncIoOptions::default() }` forces the port (`IoBackend::Iocp`; otherwise `backend()` returns `IoBackend::IoRing` when a kernel ring is active).
  Windows has no asynchronous open, rename, durable rename, file length, flush, truncate or delete, so those run on the OS thread pool. Handles must be
  opened for overlapped I/O (`open_path` does, and so do Rust's sockets) and must not skip the port
  on success; a handle that would block or never complete is refused. A handle can serve one `AsyncIo`, ever.
- **macOS:** no engine yet.

### The fallback where io_uring is refused

A container or sandbox may refuse io_uring: Docker's and Podman's default seccomp profile, Kubernetes `RuntimeDefault`,
`kernel.io_uring_disabled`, gVisor. `AsyncIo::open` then does not fail: when io_uring setup is refused with
`EPERM`, `EACCES` or `ENOSYS` (and only those: any other error still fails the open), it runs on the
positional engine, and `backend()` says which engine it got. The contract is the same: continuations, short reads and
writes resubmitted for the rest, refusals delivered to the continuation, time limits and cancel, `pending`, and the
same counters.

```
use euhedral_io::{AsyncIo, AsyncIoOptions, IoBackend};

// Portable on every platform: `IoUring` or `Positional` on Linux and Android,
// `IoRing` or `Iocp` on Windows.
let io = AsyncIo::open().unwrap();
println!("asynchronous I/O runs on {} ({:?})", io.backend(), io.backend());

# #[cfg(any(target_os = "linux", target_os = "android"))]
# {
// On Linux and Android, choose the fallback on purpose (tests, or a deployment that wants it everywhere).
let io = AsyncIo::open_with_options(AsyncIoOptions {
    positional_io: true,
    ..AsyncIoOptions::default()
})
.unwrap();
assert_eq!(io.backend(), IoBackend::Positional);
# }
# #[cfg(windows)]
# {
// On Windows, force completion ports even where the OS offers a kernel IoRing.
let io = AsyncIo::open_with_options(AsyncIoOptions {
    windows_ioring: false,
    ..AsyncIoOptions::default()
})
.unwrap();
assert_eq!(io.backend(), IoBackend::Iocp);
# }
```

- **No thread, no wait.** The fallback runs under the same `AsyncIo` source and uses no thread. The calls run on the worker that reaps, so a
  file operation holds a worker for the length of its piece, and path calls (`open_path`, `rename`) for as long
  as the file system takes. It is a correct fallback, not a fast one. `attempts_per_poll` (64 by default) and `pieces_per_turn` (4) bound how much one visit does.
- **Streams.** A pipe, tty or character device cannot be read at an offset (`ESPIPE`): such an operation goes on as
  a stream, and the offset is ignored.
- **Opening a FIFO** never holds the worker. A write open with no reader stays pending and is retried, so a limit or a cancel still ends it. `open_path` therefore never waits for the other end of a FIFO.
- **A leased file** (`F_SETLEASE` held by another process): for a caller that did not ask for `O_NONBLOCK` the open is retried until the lease breaks (45 s by
  default); a limit shorter than that ends it with `LimitPassed`.
- **Everything the io_uring engine offers is offered:** reads, writes, sends,
  receives, accept, connect, datagrams, `open_path`, `open_file`, `rename`, `rename_durable`, `file_len`, `sync_data`, `sync_all`,
  `truncate`, `unlink`, and `send_with`, `recv_with`,
  `accept_with`, `connect_with` with limits and `cancel`. A limit or cancel ends an operation that waits for a socket and one between two pieces. A connect makes a blocking socket non-blocking for its
  handshake and puts its flags back when it ends. An accept on a
  blocking listener may see `EAGAIN` on a listener that another blocking accepter shares.
- **Open.** A system that allows `io_uring_setup` but refuses `io_uring_enter` with `EPERM`, `EACCES` or `ENOSYS`
  gets the fallback too. On kernels before 5.12 a refusal with `ENOMEM`
  still fails the open: it is not a permission refusal.
- **Dropping** an `AsyncIo` with unreaped operations in flight runs no continuation. Continuation frames already
  reaped and waiting in the source are given up on drop, and none
  is finalized there: an alive frame goes to the `DeadLetterHandle` in `AsyncIoOptions::dead_letters` (its
  handler runs on a lattice worker with `DeadLetterReason::SourceDropped`), and a frame that is not
  alive, or any frame when no handle is set (the default), is dropped plainly. `execute`, `do_finally`,
  `do_finally_with_error` and `recycle` never run for them.
- `AsyncIoOptions::positional_io` forces the fallback where io_uring works; `windows_ioring` does not apply to it; the piece sizes do.

### Closing handles on Windows

Sockets and files the engine makes itself (`socket_for`, accepted sockets,
`open_path`) need nothing. For a socket or file you made, call `io.forget_socket(raw)` or `io.forget_file(raw)` before
you close it, with nothing in flight on it (both do nothing elsewhere). A handle forgotten while it is still open ends every later operation on it in its completion with `InvalidInput` ("belongs to another completion port"); none hangs and no call refuses it. A handle one `AsyncIo` made and a different
`AsyncIo` uses counts as caller-made for that other one: forget it there before closing it.

### Time limits and cancel

`send_with`, `recv_with`, `accept_with` and `connect_with` take an `OpOptions { limit: Option<Duration> }`
and return an `OpId`; `cancel(id)` asks for that operation to end. Either way the continuation runs
exactly once, the buffer comes back in it, and the socket stays usable.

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

/// What a continuation makes of a result.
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

- **Three results, told apart.** A cancel ends with kind `Other` carrying `Cancelled` (not `Interrupted`,
  which means "retry": a retry loop would reissue a cancelled operation). A passed limit ends with kind
  `TimedOut` carrying `LimitPassed`, and no OS code: an `ETIMEDOUT` of the system has a code and no payload,
  and so has an operation Windows aborted (`ERROR_OPERATION_ABORTED`, which `std` also calls `TimedOut`).
  Test with `Cancelled::is`, `LimitPassed::is`, or `raw_os_error`. A kernel interruption (`EINTR`) of an
  operation that was cancelled or whose limit passed is reported as that cancel or limit.
- **The limit covers the whole operation**, every piece of a send included, counted from the call: no piece
  starts after it passed.
- **Bytes moved.** A send that ended early may have sent part of its bytes: `Cancelled::moved_of(&error)` and
  `LimitPassed::moved_of(&error)` say how many (a receive, an accept and a connect move none that they report).
  A stream on which a send ended early is no longer at a position the caller knows: close it, or resend from
  the count with the peer's agreement. A connect that ended early leaves its socket in whatever state the
  handshake had reached: close it.
- **`cancel` never blocks** and may be called from any worker. Cancelling an operation that ended, or
  with the id of another `AsyncIo`, does nothing. A cancel that loses a race with the completion leaves the
  real result.
- **Linux and Android:** a limit needs a kernel with linked timeouts (5.5) and absolute timeouts (5.6).
- **Windows:** a limit ends the operation at the first poll after it expires. Limits and cancel
  apply to socket operations on the completion port.

## Build and test

```sh
mise exec -- cargo test -p euhedral-io
```

`AsyncIo`'s tests use a scratch directory beside the test binary, under `target/`.
