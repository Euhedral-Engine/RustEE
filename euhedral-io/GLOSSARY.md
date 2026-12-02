# euhedral-io glossary

The implementation-level terms of [`euhedral-io`](README.md): the engines under `AsyncIo` and the memory
contract of an operation. What a user calls (`AsyncIo`, continuations) and how an operation proceeds are in
the [top-level glossary](../GLOSSARY.md). Paths are relative to this crate. Entries run from the portable
layer down to the platform engines.

**engine, `IoBackend`** ([`lib.rs`](src/lib.rs), [`uring`](src/uring.rs), [`positional`](src/positional.rs), [`win`](src/win/mod.rs)): the platform part of `AsyncIo`. An engine
only starts operations and finds their ends; the public API, the buffers, the continuations and the
`LatticeSource` behavior are portable and live in `src/lib.rs`. `AsyncIo::backend()` returns an
`IoBackend` (`IoUring` or `Positional` on Linux and Android; `IoRing` or `Iocp` on Windows) on every
platform where `AsyncIo` builds; macOS has no engine yet, where the crate is empty.

**pieces**: a read or a send is cut into pieces of at most the size the caller sets (`AsyncIoOptions::read_piece`,
`send_piece`, or `ReadOptions::piece` for one read; 256 KiB by default), each piece's completion submitting the
next. On the positional engine and on Windows a write goes in pieces of at most `AsyncIoOptions::write_piece`
(256 KiB by default; a write that extends a file is synchronous on NTFS). Regions read with `read_into` or
written with `write_from` are cut internally too, each piece operating at its own offset.

**IoMemory** ([`IoMemory`](src/lib.rs)): an `unsafe` trait for memory the caller owns, that
`AsyncIo::read_into` reads into or `AsyncIo::write_from` writes from. The implementor promises that the region
is initialized, stays put when the value moves, and is exclusively the operation's from submission until the
continuation gets the value back in an `IoDoneOwned` (`filled` holds the total bytes moved on completion, or
for a failed write the bytes written before the failure). The memory comes back whether the operation succeeded
or failed (or uncalled in `Refused` if the submission was refused before starting). The one exception is a ring
that broke while the kernel may still have been touching the region: the value is leaked and the result is
the ring's failure.

**Refused** ([`Refused`](src/lib.rs)): the error returned when an `AsyncIo` submission is refused before
anything starts (early argument validation, a completed source, or an engine refusal such as a path with a
NUL byte, too many submitting threads, a non-overlapped Windows handle, or a full slab). Carries `error`
(`io::Error`), the uncalled continuation `then`, and `buf` (the submitted `IoBuf` or `IoMemory`, or `()` for
operations without a buffer). Implements `From<Refused<T, B>> for io::Error` so `?` works at call sites that
only need the error. Internally, engines return `SubmitRefused { error, buf, then }` and `Then` stores typed
continuations (`Io`, `Sock`, `File`, `Unit`, `Len`, `DirList`, `Owned`) so every refusal recovers the caller's exact
values without dropping them.

**ring** ([`uring`](src/uring.rs), [`win`](src/win/mod.rs)): an io_uring (or Windows IoRing) submission and
completion queue pair. Each submitting thread has its own, so submitting never contends; an operation
belongs to the ring of the thread that submitted it.

**completion port, IoRing** ([`win`](src/win/mod.rs)): the two engines of `AsyncIo` on Windows. A
completion port collects the packets of overlapped calls and is polled with a zero timeout; IoRing is
Windows' kernel ring for file reads and writes (Windows 11 22H2 and later), used where the OS has one that
is not emulated in user mode. `AsyncIoOptions { windows_ioring: false, ..AsyncIoOptions::default() }` forces the port. Open, rename, durable rename, file length, sync, truncate and unlink
run on the OS thread pool and leave their result in a queue the poll drains. A handle joins the engine's port and can serve one
`AsyncIo`, ever.

**limit, cancel, `OpId`** ([`lib.rs`](src/lib.rs)): `OpOptions { limit }` bounds a socket operation in time
(the whole operation, every piece of a send); `cancel(OpId)` ends one on request. The `OpId` names an
operation by its `AsyncIo`, slot and generation, so a cancel that arrives after the operation ended, after its
slot was reused, or on another `AsyncIo`, finds nothing. A limit ends with `TimedOut` carrying `LimitPassed`, a
cancel with `Other` carrying `Cancelled`; both carry the bytes moved. On Linux a limit is a linked timeout and
a cancel an async cancel, which may use a reserve of the completion queue that operations may not; on Windows
a cancel is `CancelIoEx` and a limit a deadline the poll checks.

**file length** ([`lib.rs`](src/lib.rs), [`uring.rs`](src/uring.rs), [`win`](src/win/mod.rs)): `file_len` is a `Request::FileLen`. On Linux it is a `statx` of the descriptor (empty path, `AT_EMPTY_PATH`, `STATX_SIZE`) into a boxed result block that stays where the kernel writes it; the engine reads `stx_size` when the completion arrives and refuses a reply whose mask lacks the size. On Windows it is a `Kind::FileLen` on the OS thread pool, behind `Sys::file_len` (`GetFileSizeEx`); the simulated `Sys` answers from its files.

**sync, truncate, unlink** ([`lib.rs`](src/lib.rs), [`uring.rs`](src/uring.rs), [`positional.rs`](src/positional.rs), [`win`](src/win/mod.rs)): `sync_data`, `sync_all`, `truncate`, and `unlink` are `Request::{SyncData, SyncAll, Truncate, Unlink}` completing through `Then::Unit`. On io_uring they submit `IORING_OP_FSYNC` (with `DATASYNC` for `sync_data`), `IORING_OP_FTRUNCATE` (probed at engine construction via `IORING_REGISTER_PROBE`, with a no-op + `ftruncate64(2)` reap fallback on kernels before 6.9), and `IORING_OP_UNLINKAT` (flags 0, keeping the `CString` alive until completion). On the positional engine they execute `fdatasync(2)`, `fsync(2)`, `ftruncate64(2)`, and `unlink(2)` in one attempt each. On Windows they run on `Route::Pool` via `Sys::sync_file` (`FlushFileBuffers`, flushing both data and metadata), `Sys::truncate_file` (`SetFileInformationByHandle` with `FileEndOfFileInfo`, preserving the file pointer), and `Sys::unlink` (`DeleteFileW`).

**durable rename** ([`lib.rs`](src/lib.rs), [`uring.rs`](src/uring.rs), [`positional.rs`](src/positional.rs), [`win`](src/win/mod.rs)): `rename_durable` is a `Request::RenameDurable`. On Linux and Android both engines run a four-phase state machine (`renameat`/`rename` -> `openat`/`open` on the destination's parent directory with `O_RDONLY | O_DIRECTORY | O_CLOEXEC` -> full `fsync` -> `close`), retrying `EINTR` on the first three phases, never retrying `close` on `EINTR`, and always closing the parent descriptor even if `fsync` fails. On Windows it is a `Kind::RenameDurable` on the OS thread pool behind `Sys::rename_durable` (`MoveFileExW` with `MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH`).

**directory operations** ([`lib.rs`](src/lib.rs), [`linux.rs`](src/linux.rs), [`uring.rs`](src/uring.rs), [`positional.rs`](src/positional.rs), [`win`](src/win/mod.rs)): `list`, `create_dir`, and `create_dir_all` map to `Request::{ListDir, CreateDir, CreateDirAll}`. `DirEntry { name, kind }` and `DirEntryKind::{File, Dir, Symlink, Other}` represent listed entries (excluding `.` and `..`). On Linux `uring`, `create_dir` uses `IORING_OP_MKDIRAT`, `create_dir_all` steps an iterative parent stack through `IORING_OP_MKDIRAT` and `IORING_OP_STATX`, and `list` opens with `IORING_OP_OPENAT`, parses 32 KiB `getdents64` chunks between `IORING_OP_NOP` yields (resolving `DT_UNKNOWN` via `IORING_OP_STATX`), and closes via `IORING_OP_CLOSE`. On Linux `positional`, each syscall is one budgeted attempt and `list` holds an `OwnedFd`. On Windows, all three run on `Route::Pool` behind `Sys::{list_dir, create_dir, create_dir_all}`.

**`IoFrame`** ([`lib.rs`](src/lib.rs)): reusable frame trait (`IoFrame<Outcome>: Frame`) for zero-allocation completion delivery. `Then::Frame` stores a `FrameBox`, `FrameOutcomeKind`, and a static monomorphized delivery function pointer (`fn(FrameBox, RawOutcome) -> FrameBox`) that downcasts `FrameBox` to `TypedFrame<F>`, calls `F::complete_io(header, outcome)` during reap, and returns the frame without allocating a boxed closure; refusals recover `TypedFrame<F>` directly in `Refused`.

**`OwnedSlice`, `VectoredBuf`, `AsTxSock`** ([`vectored.rs`](src/vectored.rs), [`ktls.rs`](src/ktls.rs)): scatter-gather transmit buffer and sealed transmit-socket trait. `OwnedSlice` wraps `bytes::Bytes` or an `IoMemory` owner (`OwnedSlice::from_io_memory`). `VectoredBuf` stores up to `INLINE_IO_SLICES` (8) slices inline (`[MaybeUninit<OwnedSlice>; 8]`) and spills to a `Vec` up to `MAX_IO_SLICES` (64). `VectoredCursor` tracks `(slice_idx, byte_offset)` across short writes clamped to `send_piece`. `AsTxSock` is sealed and implemented for `RawSock` and `&KtlsSock`.

**UDP offload (`PKTINFO`, ECN, GSO/GRO)** ([`udp.rs`](src/udp.rs), [`uring.rs`](src/uring.rs), [`positional.rs`](src/positional.rs), [`win`](src/win/mod.rs)): `udp_socket_bind` configures and probes `UdpCapabilities`. `SendUdp` / `RecvUdp` carry an inline 256-byte aligned ancillary control buffer (`[u64; 32]`) inside each engine's pinned operation slot (`UdpMsgBuf` on `uring`, stack buffer on `positional`, `WinUdpState` on `win`), failing closed on `MSG_CTRUNC` and mapping GSO rejections to `UdpGsoRejected`.

**kernel TLS (`SOL_TLS`, `KtlsSock`, `KtlsCipherInfo`)** ([`ktls.rs`](src/ktls.rs), [`uring.rs`](src/uring.rs), [`positional.rs`](src/positional.rs), [`win`](src/win/mod.rs)): Linux `SOL_TLS` support behind a cached loopback TCP `ktls_probe`, two-step `attach_ktls_ulp` + `configure_ktls`, move-only volatile-zeroized `KtlsCipherInfo` (redacted `Debug`), and move-only `KtlsSock` typestate that cannot be passed to plain `recv_with`. `RecvTls` and `SendTlsControl` carry a 64-byte aligned `cmsg` buffer (`[u64; 8]`) for `TLS_GET_RECORD_TYPE` (failing closed on `MSG_CTRUNC` or missing cmsg on non-EOF) and `TLS_SET_RECORD_TYPE`. Windows returns `Unsupported` on real `Sys` while `win::sim` simulates record demuxing, truncation, missing cmsg, cancel, and deadlines.
