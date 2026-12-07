# Portable Front, Memory & Protocol Offloads

[`euhedral-io/src/lib.rs`](../../../../euhedral-io/src/lib.rs) implements the portable `AsyncIo` `LatticeSource` front, buffer ownership contracts, and refusal/cancellation types on top of an internal `Engine` trait.

## Reap Key-Frame vs. Demand Hand-Out Lifecycle

1. **Non-blocking submission & intact `Refused<T, B>`:** Every operation (`read*`, `write*`, `send*`, `recv*`, `accept*`, `connect*`, `open_*`, `rename*`, `file_len`, `sync_*`, `truncate`, `unlink`, `list`, `create_dir*`, UDP, kTLS) validates arguments and submits immediately. If nothing started (NUL byte in path, `truncate > i64::MAX`, empty `IoMemory` or invalid `VectoredBuf`, completed source, `> MAX_RINGS` threads, non-overlapped Windows handle, or full slab), engines return `SubmitRefused { error, buf, then }` and `Then` (`Io`, `Sock`, `File`, `Unit`, `Len`, `DirList`, `Owned`, `Frame`) reconstructs `Err(Refused { error, then, buf })` with the caller's exact continuation and buffer uncalled and unmutated. Once accepted (`Ok`), the continuation runs **exactly once**.
2. **`AsyncIo::reap` drains unconditionally; `request`/`pull` gate demand:**
   - `request` and `pull` enter `Front`'s `SourceCell` (`try_enter`; a contending `request` banks demand and sets `request_pending`) and hand out already-reaped frames from `held` (frames stopped early by a previous `pull`'s `stop` predicate) and `ready`, within demand.
   - While `pending() > 0` and the reap `KeySlot` (paced by `KeyPacing`) is at home, `request` pushes the unordered reap key frame (`pull` never pushes or hands out the reap frame).
   - `ReapFrame::execute` calls `AsyncIo::reap()`, draining **all** completed kernel operations into `Front::ready` regardless of banked demand so kernel completion rings never back up, multi-piece reads/writes advance immediately, and manual `reap()` + `pull()` loops stay live. `Front::ready` remains naturally bounded by in-flight submissions.
3. **Final `AsyncIo` drop contract:**
   - Continuation frames already reaped into `held` or `ready` are given up in hand-out order: an alive frame goes to `AsyncIoOptions::dead_letters` (a `DeadLetterHandle`) when set, any other is dropped plainly, and no lifecycle method runs on the dropping thread (each drop or send is wrapped in `catch_unwind` so a panicking frame never aborts or strands remaining frames).
   - Unreaped operations still in flight in a kernel engine (`uring` or `win`) run **no** continuation and deliberately leak (`mem::forget`) their buffers so in-flight kernel DMA never writes into freed heap memory (`positional` frees its buffers because no kernel async DMA is active).

## Zero-Allocation `IoFrame<Outcome>` and `IoMemory` Contracts

- **Monomorphized `IoFrame<Outcome>` ([`src/lib.rs`](../../../../euhedral-io/src/lib.rs)):** Closure-based `Continuation<T>` (`Box<dyn FnOnce(T) -> FrameBox + Send>`) allocates per operation. Hot socket loops use `*_frame_with` (`recv_frame_with`, `send_vectored_frame_with`, `accept_frame_with`, `connect_frame_with`, `send_udp_frame_with`, `recv_udp_frame_with`, `recv_tls_frame_with`, `send_tls_control_frame_with`), passing a pooled `TypedFrame<F>` (`F: IoFrame<Outcome>`). `Then::Frame` stores `(FrameBox, FrameOutcomeKind, fn(FrameBox, RawOutcome) -> FrameBox)`: during `reap()`, the static monomorphized function downcasts `FrameBox` back to `TypedFrame<F>`, borrows `(&mut FrameHeader, &mut F)` via `parts_mut()`, calls `F::complete_io(header, outcome)` in `O(1)`, and queues the `FrameBox` with **zero heap allocations** (verified by [`tests/frame_io_alloc.rs`](../../../../euhedral-io/tests/frame_io_alloc.rs)).
- **`unsafe trait IoMemory` (`read_into`, `write_from`):** Defined in [`euhedral-memory/src/io.rs`](../../../../euhedral-memory/src/io.rs) and re-exported from `euhedral-io`, implemented unconditionally for `Vec<u8>`, `HostSlotLease`, and `HostAllocation`. Implementors guarantee:
  1. The region `[as_mut_ptr(), len())` is fully initialized (`len > 0`).
  2. Moving `Self` by value neither relocates the backing bytes **nor** asserts unique Stacked/Tree Borrows aliasing over the pointee (**`Box<[u8]>` is unsound and excluded** because moving `Box` invalidates raw pointers held by the kernel/slab under Miri!).
  3. Exclusive ownership belongs to `AsyncIo` from submission until `IoDoneOwned { buf: Option<M>, result, filled }` is delivered (`buf` is `None` **only** if a kernel ring broke while the kernel might still touch the memory, in which case `M` is `mem::forget`ted).

## Piece Sizing and Scatter-Gather `VectoredBuf` (`src/vectored.rs`)

- **Piece bounds (`DEFAULT_PIECE = 256 KiB`, `MAX_PIECE = 2 GiB - 4 KiB`):** `AsyncIoOptions::{read_piece, send_piece, write_piece}` (`1..=MAX_PIECE`, validated at open) bound per-step kernel work:
  - Buffered `io_uring` / Windows reads copy from the page cache synchronously during submission on the submitting worker, so `256 KiB` bounds worker hold time; `O_DIRECT` reads should pass `ReadOptions::with_piece` up to `MAX_PIECE` (aligned to the block device's logical sector size, e.g. `4096`).
  - `write_piece` slices writes on `positional` and Windows (because file-extending writes on NTFS are synchronous); `io_uring` leaves writes whole up to `MAX_PIECE`.
- **`VectoredBuf` & `OwnedSlice` ([`src/vectored.rs`](../../../../euhedral-io/src/vectored.rs)):**
  - `OwnedSlice` wraps `bytes::Bytes`, bridging arbitrary `M: IoMemory` safely via `OwnedSlice::from_io_memory` (caching `(ptr, len)` once before `Bytes::from_owner` so `euhedral-net` creates zero-copy `Piece`s without `unsafe`).
  - `VectoredBuf` stores up to `INLINE_IO_SLICES` (`8`) slices inline (`[MaybeUninit<OwnedSlice>; 8]`), spilling up to `MAX_IO_SLICES` (`64`, `<= IOV_MAX`). Zero-length slices are ignored on push; empty buffers, `> 64` slices, or `total_bytes > MAX_PIECE` return `Err(Refused)`.
  - `VectoredCursor` advances `(slice_idx, byte_offset)` across short writes, clamping each kernel window to `send_piece`. `AsTxSock` is sealed and implemented only for `RawSock` and `&KtlsSock`.

## UDP Offloads (`src/udp.rs`) and Linux Kernel TLS (`src/ktls.rs`)

### Non-Blocking UDP (`PKTINFO`, ECN, GSO/GRO)

- `udp_socket_bind(bind, opts)` configures `IPV6_V6ONLY`, `SO_RCVBUF`/`SO_SNDBUF`, PMTUD don't-fragment, `IP_PKTINFO`/`IPV6_RECVPKTINFO`, `IP_RECVTOS`/`IPV6_RECVTCLASS`, and `UDP_GRO` / Windows `UDP_RECV_MAX_COALESCED_SIZE`, and probes `UDP_SEGMENT` / Windows `UDP_SEND_MSG_SIZE` to return exact `UdpCapabilities`.
- Each in-flight UDP op embeds an inline **256-byte (`[u64; 32]`) aligned `cmsg` buffer** plus `sockaddr_storage`. Receives fail closed if `MSG_CTRUNC` is set; GSO rejections (`EIO`/`EINVAL` on Linux, `WSAEINVAL`/31 on Windows when `gso_stride.is_some()`) surface `UdpGsoRejected` so QUIC callers latch `gso_disabled` and retransmit single datagrams without dropping the connection.

### Linux `SOL_TLS` (`KtlsProbe`, `KtlsCipherInfo`, `KtlsSock`)

1. **Cached capability probe (`ktls_probe`):** Uses a `OnceLock<KtlsProbe>` testing ephemeral `127.0.0.1:0` TCP socket pairs -- **one fresh socket per cipher family** (`tls12_gcm`, `tls13_gcm`, `chacha20`) because Linux `do_tls_setsockopt_conf` allows `TLS_TX` only once per socket and `TCP_ULP = "tls"` works only on `AF_INET`/`AF_INET6` `SOCK_STREAM`. Returns `KtlsProbe::Unsupported` on Windows with zero syscalls.
2. **Two-step attach (`attach_ktls_ulp` -> `configure_ktls`):** Callers run `attach_ktls_ulp(&sock)` **before** consuming `rustls::Connection::dangerous_extract_secrets(self)` so `ENOENT`/`EPERM` ULP failures fall back cleanly to userspace TLS. `configure_ktls(sock, tx, rx)` installs `TLS_TX` then `TLS_RX` (note: Linux `linux/tls.h` splits TLS 1.3 AES-GCM's 12-byte implicit IV into `4B salt + 8B iv`, identical to TLS 1.2!), scrubs temporary C structs via `write_volatile`, and returns `Result<KtlsSock, (io::Error, OwnedSock)>` (if `TLS_TX` succeeded before `TLS_RX` failed, callers **must close** `sock` rather than reusing it as plain TCP).
3. **Key zeroization & typestate:** `KtlsCipherInfo` is `!Clone`, formats as `KtlsCipherInfo([REDACTED])`, and scrubs `key`/`salt`/`iv`/`seq` on `Drop` via `write_volatile` + `compiler_fence(SeqCst)`. `KtlsSock` hides `RawSock` from `recv_with`, forcing `recv_tls_*` (`[u64; 8]` 64B `cmsg` parsing `TLS_GET_RECORD_TYPE`, failing closed on `MSG_CTRUNC` or missing non-EOF `cmsg`) and `send_tls_control_*` (`TLS_SET_RECORD_TYPE`), while allowing vectored application TX via `AsTxSock`.

## Deadlines and Cancellation (`OpOptions`, `OpId`, `Cancelled`, `LimitPassed`)

- `OpId` packs `(engine_id, lane/slot, generation)` so canceling a completed op, a reused slot, or another `AsyncIo`'s `OpId` is a safe no-op.
- **Three distinct error shapes:**
  1. `Cancelled::is(&err)` -> `io::ErrorKind::Other` carrying `Cancelled` (never `Interrupted`, which retry loops would reissue!).
  2. `LimitPassed::is(&err)` -> `io::ErrorKind::TimedOut` carrying `LimitPassed` with `raw_os_error() == None`.
  3. Kernel `ETIMEDOUT` or Windows `ERROR_OPERATION_ABORTED` -> carries `Some(raw_os_error)` and no `LimitPassed` payload.
- Partial multi-piece sends ended early report exact bytes transmitted via `Cancelled::moved_of(&err)` / `LimitPassed::moved_of(&err)`.
