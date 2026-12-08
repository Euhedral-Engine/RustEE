# Unified HTTP/1.1, HTTP/2, and HTTP/3 Architecture for `euhedral-net` (Design)

Date: 2026-12-08. Status: implemented Shape A architecture.
Target crates: `euhedral-data-structures` (layer 1), `euhedral-io` (layer 6), and `euhedral-net` (layer 7).

## Purpose and Scope

This document specifies the complete redesign of `euhedral-net` (and its supporting socket/TLS
primitives in `euhedral-io`) into a production-grade, lattice-native HTTP transport crate covering
**HTTP/1.1, HTTP/2, and HTTP/3**, for both **server and client**, on Linux, Android, and Windows.

The design unifies six capability areas under one execution model:

1. **Full protocol coverage across HTTP/1.1, HTTP/2, and HTTP/3** on both server and client, with
   shared message, piece, flow-control, cancellation, and error types.
2. **Strict bidirectional HTTP/1.1 chunked transfer coding** (incremental split-safe decoding and
   encoding, bounded hex chunk sizes, integer-overflow refusal, configurable trailer handling with
   forbidden-trailer enforcement, `Transfer-Encoding` + `Content-Length` refusal, bare-LF and
   request-smuggling resistance).
3. **Caller-chosen server error replies** so every server-generated 4xx/5xx status (`400`, `408`,
   `411`, `413`, `414`, `421`, `431`, `500`, `501`, `503`, `505`, and protocol-level equivalents)
   can carry caller-formatted headers, content type, and non-contiguous body pieces.
4. **Non-contiguous, piece-based request and response bodies** (`Piece` and `PieceChain`) streamed
   end-to-end through vectored socket sends without flattening into one contiguous buffer.
5. **Graceful server stop versus active streams**, coordinating listener closure, HTTP/1.1
   `Connection: close`, HTTP/2 two-phase `GOAWAY`, HTTP/3 `GOAWAY`, active-stream drain signaling
   (`is_draining` / `on_drain`), and bounded deadline escalation to stream cancellation
   (`kill_switch` / `on_cancel` / `RST_STREAM` / `STOP_SENDING`).
6. **Full streaming client capabilities**, including a caller-sized keep-alive and multiplexed
   connection pool, incremental piece delivery, chunked and read-to-close bodies, TLS 1.2/1.3,
   range requests (`206 Partial Content`, `Content-Range`, `200` fallback when `Range` is ignored,
   truncation/overrun detection on pooled sockets), redirects with structural cross-origin
   credential stripping, caller-supplied refusal/retry policy hooks (`429`, `503`, `401`, `403`,
   transport resets, parsed `Retry-After`, with zero hardcoded schedules or retry counts),
   in-flight request/stream cancellation, and cancellable non-blocking DNS resolution.

---

## 1. Approved Architectural Decisions and Standing Contracts

### 1.1 Approved Architectural Decisions

1. **Clean API replacement (`ES-10`):** Supersede the HTTP/1.1-only callback `serve`, `Responder`,
   `ReplyStream`, `request`, and contiguous `Vec<u8>` message bodies with the unified
   `EuhedralHttpServer<H>`, `EuhedralHttpClient`, `HttpFrame`, `Piece` / `PieceChain`, and
   `StreamHandle` architecture modeled on Java `Euhedral-Execution/euhedral-spring-core`'s gRPC
   transport pair, while retaining and extending the pure sans-IO HTTP/1.1 `parse` and `write`
   primitives.
2. **Protocol engine boundary:** Implement HTTP/1.1, HTTP/2 (RFC 9113 + RFC 7541 HPACK), and HTTP/3
   framing (RFC 9114 + RFC 9204 QPACK) as first-party, safe (`#![forbid(unsafe_code)]`), sans-IO
   state machines in `euhedral-net`, paired with runtime-free `quinn-proto` for sans-IO QUIC
   (RFC 9000/9001/9002) and `rustls` for TLS 1.2/1.3. Async-runtime crates (`tokio`, `hyper`,
   `h2`, `h3`, `quinn`, `mio`) are forbidden.
3. **Hardware crypto and Bazel/Windows gate:** Use `rustls` + `aws-lc-rs` (AES-NI, VAES/VPCLMULQDQ,
   SHA-NI, ARMv8 Crypto) validated in Milestone 0 against both Gitea's hermetic `bazel` job and
   `bazel-windows`'s 260-character MSVC `link.exe` path ceiling, with `ring` as the contingency
   provider if `aws-lc-sys` exceeds the Windows path budget or requires external build tools not
   present in the Bazel sandbox. `TlsClientConfig` trusts zero root certificates implicitly: the
   caller supplies explicit trust anchors or a verifier.
4. **Hardware/kernel TLS offload (Linux kTLS) with userspace fallback:** Perform TLS 1.2/1.3
   handshakes in userspace via `rustls` (`enable_secret_extraction = true`), then install
   bidirectional Linux `SOL_TLS` (`TLS_TX` + `TLS_RX`, automatically engaging NIC inline hardware
   TLS offload `NETIF_F_HW_TLS_TX`/`NETIF_F_HW_TLS_RX` or kernel AES-NI crypto) with
   `IORING_OP_RECVMSG` (`TLS_GET_RECORD_TYPE` control message) for TLS 1.3 post-handshake control
   records, falling back per socket to userspace `rustls` when unavailable (`TlsOffloadMode::Auto`,
   `RequireKtls`, `UserspaceOnly`).
5. **`euhedral-io` owns all OS `unsafe`; `euhedral-net` keeps `unsafe_code = "forbid"`:** Extend
   `euhedral-io` across `uring`, `positional`, `win`, and `win::sim` with pooled-frame completions,
   vectored socket sends (`send_vectored_with`), UDP sockets with GSO/GRO/ECN/`PKTINFO` batching,
   Linux kTLS ULP/cipher setup and record-type `recvmsg`, and `TCP_NODELAY`.
6. **Zero-lock `#[inline]` Shape A lattice integration:** Parameterize
   `EuhedralHttpServer<H: HttpService>` and client response handlers over concrete traits so
   `TypedFrame<HttpFrame<...>>::execute` monomorphizes and inlines without extra `dyn` vtables.
   Per-connection TCP sources (`TcpConnSource<H>`, `ClientConnSource<P>`) and per-socket QUIC
   sources (`QuicEndpointSource<H>`, `ClientQuicSource<P>`) attach directly to
   `ControlPlaneLattice` (letting multi-worker handle shuffling and per-handle `try_acquire()`
   distribute connections without manual sharding), emit ready frames through a shared
   `ReadyQueue` (`pull()` directly for unordered frames with zero core-queue hops, and `request()`
   via `DownstreamSlot::fast_receiver()` for both ordered and unordered frames), and also expose
   explicit `StreamSourceHandle` / `ClientResponseSource` `LatticeSource`s for custom subgraphs.
7. **Two-stage configurable graceful server stop:** `StopPolicy` stops intake, emits HTTP/2
   two-phase `GOAWAY` / HTTP/3 `GOAWAY` / HTTP/1.1 `Connection: close`, signals `is_draining` and
   `on_drain` to active streams, and arms a caller-configured `drain_limit` on each source's
   `Clock`-driven `Timeouts`, escalating on timeout (or `stop_now`) to `kill_switch`, `on_cancel`,
   `RST_STREAM`, `STOP_SENDING`, and socket close, then delivers `stopped` waiters from
   `StopBarrier`'s own `ReadyQueue`.
8. **Pluggable, cancellable non-blocking DNS:** Provide a `DnsResolver` trait backed by a
   first-party sans-IO RFC 1035 / RFC 6891 EDNS0 UDP+TCP resolver (`AsyncDnsResolver` / `DnsActor`
   on `Station`) over `AsyncIo` and `Clock`-driven `Timeouts`, emitting result and stop frames
   directly through its own `Station` `ReadyQueue` with zero `QueueIngestSink`, instant `OpId`
   and timer cancellation, zero helper threads, and zero external DNS crates.

### 1.2 Non-Negotiable RustEE Standing Rules

Every module, public signature, and test in this design is bound by five workspace-wide contracts:

- **No policy in RustEE (`ES-5`, `ES-11`):** Every cap, timeout, window size, table size, control
  frame budget, pool limit, redirect rule, drain deadline, ALPN list, DNS retry/TTL bound, and
  client retry/refusal decision is caller-configured with a documented default. Every constructor or
  entry boundary validates ranges up front and includes the rejected value in its error message.
  Client retry/refusal handling contains zero hardcoded backoff curves, jitter formulas, status
  lists, or retry counts.
- **Safety invariants are structurally enforced:** Every correctness, framing, memory, concurrency,
  kTLS transition, flow-control, and credential-stripping invariant is enforced by a named type,
  ownership boundary, state-machine transition, or compile-time lint (Section 11) -- never by
  caller discipline or prose warnings alone.
- **Refusal contract (`ES-8`, `ES-12`):** Every refusing boundary (`AsyncIo` submissions,
  `StreamHandle::send_pieces`, `DnsResolver::resolve`, `FrameSink::offer`, config builders) returns
  the caller's input untouched (`Err(Refused { error, .. })`) with zero side effects, never
  executing, finalizing, dropping, or mutating refused frames, continuations, or buffers.
- **Lock-free, wait-free, zero-allocation hot path (`ES-15`, `ES-16`, `ES-20`, `ES-21`, `SE-4`):**
  Workers never block, spin-wait on peers, spawn threads, or acquire locks on per-request,
  per-frame, per-piece, or per-packet paths. `LifecycleMutex` and `LifecycleRwLock` appear only on
  cold start/stop/reload paths and abort debug builds if entered inside a `HotScope`. Steady-state
  request, stream, and packet processing performs zero heap allocations after pool warm-up.
- **Deterministic verification (`ES-19`, `ES-23`):** Free variables (TCP read/chunk split points,
  UDP packet batch sizes, worker count, arrival interleaving) never alter protocol outcomes. Unit
  and integration tests drive order with sans-IO byte feeds, simulated `Sys`, `StepClock`, and
  explicit gates -- never wall-clock sleeps or timing bounds.

---

## 2. Layering, Dependencies, Cargo Features, and Bazel Integration

### 2.1 Workspace Crate Layering

`tests/layering.rs` enforces a strict DAG across all workspace manifests (`theirs < own`):

```text
Layer 7: euhedral-net
            |    |    \
Layer 6: euhedral-io   |
            |    |     |
Layer 5: euhedral-memory
            |    |
Layer 4: euhedral-graph
            |
Layer 3: euhedral-core
            |
Layer 2: euhedral-hardware-utils
            |
Layer 1: euhedral-data-structures
            |
Layer 0: euhedral-hashing
```

Key consequences enforced by `layering.rs`:

- `euhedral-net` (layer 7) depends on `euhedral-hashing` (0), `euhedral-data-structures` (1),
  `euhedral-hardware-utils` (2, dev-dependency and optional placement helpers), `euhedral-core` (3),
  `euhedral-graph` (4, `Clock` and `Sequencer`), and `euhedral-io` (6, `AsyncIo` and `IoMemory`).
- `euhedral-net` uses `euhedral-data-structures`'s lock-free `MpscQueue` / `PointerMpscQueue`
  (zero `MpmcQueue` anywhere in `euhedral-net/src/`), `ClaimCell`, `ClosableCount`, single-owner
  collections (`Slab`, `IndexedHeap`, `ListHead`, `ListLink`, `IndexPool`, and power-of-two
  backward-shift `U32SlotMap` using `euhedral_hashing::hasher_api::mix32`), its own bounded
  `BufferPool` of `Bytes` slabs, and `euhedral-io::OwnedSlice::from_io_memory` so callers holding
  `IoMemory` regions can wrap them in `Piece::from_owned_memory(...)` with zero `unsafe` in
  `euhedral-net`.
- `euhedral-io` (layer 6) gains zero upward dependencies; its socket, UDP, vectored, and kTLS
  operations depend only on `bytes` and its existing `libc`, `io-uring`, and `windows-sys` crates.

### 2.2 External Dependency Audit and Selection

RustEE's current `Cargo.lock` contains 34 third-party packages (44 total entries including the 10
workspace members: `libc`, `io-uring`, `windows-sys`, `log`, `ash`, `libloading`, and `loom`'s
test-only graph). Every new dependency for `euhedral-net` must be strictly sans-IO, runtime-free,
compatible with `MODULE.bazel`'s `supported_platform_triples` (`x86_64-unknown-linux-gnu` and
`x86_64-pc-windows-msvc`, as well as Cargo builds on `aarch64` Linux/macOS), and buildable by
`rules_rust` 0.75.0 `crate_universe`.

| Capability | Chosen Dependency / Approach | Why Selected / Alternatives Rejected |
|---|---|---|
| Byte slice refcounting | `bytes` (`1.x`, `default-features = false`, `std`) | Required by `quinn-proto` and `rustls` zero-copy APIs; gives `Piece` O(1) slice/split without `unsafe` in `euhedral-net`. |
| TLS 1.2 & TLS 1.3 | `rustls` (`0.23.x`, `default-features = false`, `std`, `tls12`, `logging`) + `rustls-pki-types` + `rustls-webpki` | Pure sans-IO `ServerConnection` / `ClientConnection`, exposes `enable_secret_extraction` for Linux kTLS `SOL_TLS`, and plugs directly into `quinn-proto` for RFC 9001 QUIC TLS 1.3. |
| Hardware crypto | `aws-lc-rs` (primary) or `ring` (`0.17.x`, contingency) | `aws-lc-rs` provides AES-NI, VAES + VPCLMULQDQ, SHA-NI, and ARMv8 Crypto assembly; gated in Milestone 0 on Bazel Linux + Windows 260-char path budget, with `ring` as immediate drop-in fallback. |
| QUIC (RFC 9000-9002) | `quinn-proto` (`0.11.x`, `default-features = false`, `rustls-aws-lc-rs` or `rustls-ring`) | Pure sans-IO state machine (`Endpoint`, `Connection`, `Streams`) with zero `tokio` dependency. `quinn` (runtime wrapper) and `quiche` (BoringSSL C++/Go build) are rejected. |
| HTTP/1.1 | First-party (`euhedral-net::proto::h1`) | Zero external crates; strict smuggling-resistant parser, chunked codec, and vectored writer. |
| HTTP/2 + HPACK | First-party (`euhedral-net::proto::h2`) | `h2` crate depends on `tokio` and `futures` (disqualified). First-party sans-IO engine runs under Miri and binds directly to `Slab<H2Stream>` and `request(demand)`. |
| HTTP/3 + QPACK | First-party (`euhedral-net::proto::h3`) | `h3` crate depends on async poll traits. First-party sans-IO RFC 9114 + RFC 9204 codec over `quinn-proto` streams is compact, zero-alloc, and Miri-testable. |
| DNS (RFC 1035/EDNS0) | First-party (`euhedral-net::dns`) | `hickory-proto` pulls ~25 transitive crates (`url`, `idna`, `ipnet`); first-party RFC 1035/6891 A/AAAA/CNAME wire codec is ~400 LOC of safe Rust. |
| Test X.509 fixtures | Static pre-generated DER/PEM test vectors (or dev-only `rcgen` if needed, preferring checked-in deterministic fixtures) | Checked-in deterministic test certificates avoid adding dev-only crypto keygen crates to `Cargo.lock` and keep certificate bytes constant across runs. |

### 2.3 Cargo Manifests, Feature Worlds, and Bazel Integration

`@euhedral_build//bazel-gen` (`bazel_gen.toml`) builds three feature worlds (`production`,
`testing`, `cuda_testing`) and requires that every member built alone links workspace dependencies
with the exact same features as the `production` world. Therefore:

- **`euhedral-io/Cargo.toml`:** Keeps `default = ["async-io"]`. No new feature flags are needed;
  vectored sends, UDP sockets, and `TCP_NODELAY` build under `async-io` on Linux, Android, and
  Windows, while kTLS `SOL_TLS` operations compile on Linux/Android and return a typed
  `Unsupported` error on Windows so callers can use portable `TlsOffloadMode::Auto` without `#[cfg]`.
- **`euhedral-net/Cargo.toml`:** Enables HTTP/1.1, HTTP/2, HTTP/3, TLS, and DNS in its default
  feature set (`default = ["tls", "http2", "http3"]`, where `http3` implies `tls`) so the
  `production` and `testing` worlds in `BUILD.bazel` match identically without creating divergent
  feature splits across workspace consumers. A `testing` feature on `euhedral-net` (enabled via
  self `dev-dependencies`, matching `euhedral-graph`'s `testing` pattern) exposes deterministic
  test harnesses (`FakeTransport`, `FakeDnsServer`, deterministic QUIC CID/clock seeds) only in the
  `testing` world.
- **Milestone 0 Bazel + Windows 260-Char Path Gate:**
  - As documented in `docs/bazel/architecture.md`, `bazel-windows` links doc tests from runfiles paths up
    to 256 of MSVC `link.exe`'s 260-character limit (`C:/b/execroot/_main/bazel-out/w-dbg/...` with
    `euhedral-data-structures` as the longest workspace package name). `euhedral-net` is 12
    characters (12 shorter than `euhedral-data-structures`), leaving headroom for `euhedral-net`'s
    own targets, while third-party `cargo_build_script` outputs live under
    `external/rules_rust++crate+crates__<pkg>-<ver>/...`.
  - Milestone 0 adds `rustls`, `aws-lc-rs`, `quinn-proto`, and `bytes` to `euhedral-net/Cargo.toml`,
    runs `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update` and `bazel run //:gazelle`,
    and verifies both Gitea's hermetic `bazel` job (`arbiter-docker-bazel`, no network, no external
    CMake dependency unless hermetic) and `bazel-windows` (`windows_x86_64` with `C:/b`).
  - **Decision gate:** If `aws-lc-sys` passes both `bazel` and `bazel-windows`, `aws-lc-rs` stays
    locked as the sole crypto backend. If `aws-lc-sys` fails hermetic sandbox compilation or exceeds
    260 characters on Windows MSVC, Milestone 0 switches `rustls` and `quinn-proto` to `ring`
    (`rustls-ring`, pure `cc` with pre-assembled x86_64/aarch64 `.S`/`.asm` objects and short paths)
    in the same PR before any protocol code builds on top of it. `euhedral-net`'s internal TLS
    wrapper isolates the `CryptoProvider` initialization in one function (`tls::provider()`), so no
    higher layer ever names `aws_lc_rs` or `ring` directly.

---

## 3. `euhedral-io` Layer-6 Extensions

All operating-system socket calls, `msghdr`/`iovec`/`cmsghdr` pointers, `WSABUF` arrays, `SOL_TLS`
kernel structures, and overlapped handle states live inside `euhedral-io` (`src/lib.rs`,
`src/uring.rs`, `src/positional.rs`, `src/win/mod.rs`, `src/win/real.rs`, `tests/unit/win/sim.rs`). Every
`unsafe` block in `euhedral-io` carries a `// SAFETY:` comment naming the invariant that guarantees
soundness, while `euhedral-net` retains `#![forbid(unsafe_code)]`.

### 3.1 Zero-Allocation Pooled-Frame Completions (`IoFrame`)

Today `AsyncIo` takes `Continuation<T> = Box<dyn FnOnce(T) -> FrameBox + Send>`, which forces two
heap allocations per socket operation in a station-driven caller: one `Box` for the closure and one
`FrameBox` (`Post::new`) inside the closure. To eliminate both allocations on hot socket loops while
keeping existing closure APIs intact for cold/file callers:

```rust
/// A reusable frame that receives an AsyncIo operation's outcome directly on reap without
/// allocating a boxed closure.
pub trait IoFrame<Outcome>: Frame {
    /// Stores `outcome` into `self` inside `AsyncIo::reap` right before `AsyncIo` queues this
    /// frame for hand-out. Must be O(1), non-blocking, and non-panicking.
    fn complete_io(&mut self, header: &mut FrameHeader, outcome: Outcome);
}
```

- Internally, `euhedral_io::Then` gains a variant:
  ```rust
  Frame {
      frame: FrameBox,
      deliver: fn(FrameBox, RawOutcome) -> FrameBox,
  }
  ```
- `TypedFrame<F>` (where `F: IoFrame<Outcome>`) converts to `FrameBox` in O(1) (8-byte pointer move,
  zero allocation). On completion, `conclude` invokes the monomorphized static function pointer
  `deliver(frame, outcome)`, which downcasts `frame` via `FrameBox::downcast::<F>()` into
  `TypedFrame<F>`, borrows `(&mut FrameHeader, &mut F)` disjointly via `TypedFrame::parts_mut()`,
  calls `F::complete_io(header, outcome)`, and converts back via `into_box()` into `Front::ready`
  with zero allocation.
- On submission refusal (`Err(Refused { error, then, buf })`), `FrameBox::downcast::<F>()` recovers
  the exact `TypedFrame<F>` in O(1) without heap allocation and hands both `then: TypedFrame<F>` and
  `buf` back to the caller untouched (`ES-8`).
- Every new and existing hot socket operation on `AsyncIo` provides a `*_frame` counterpart
  (`recv_frame_with`, `send_vectored_frame_with`, `recv_tls_frame_with`,
  `send_tls_control_frame_with`, `recv_udp_frame_with`, `send_udp_frame_with`,
  `connect_frame_with`, `accept_frame_with`).

### 3.2 Vectored Non-Contiguous Socket Send (`send_vectored_with`)

To transmit HTTP/1.1 headers + chunk framing + body pieces or HTTP/2 frame headers + payload pieces
in one kernel submission without copying into a contiguous `Vec<u8>`:

```rust
/// Maximum non-contiguous slices in one inline vectored submission without heap spilling.
pub const INLINE_IO_SLICES: usize = 8;
/// Maximum total slices accepted in one vectored submission (`<= IOV_MAX` on Linux and Windows).
pub const MAX_IO_SLICES: usize = 64;

/// An owned byte slice participating in a vectored socket send.
///
/// Safety invariant enforced by `euhedral-io`: the backing `Bytes` buffer cannot relocate or drop
/// while `OwnedSlice` lives inside the engine's `OpSlab` or Windows `Overlapped` slot.
pub struct OwnedSlice(Bytes);

impl OwnedSlice {
    pub fn from_bytes(bytes: Bytes) -> Self { Self(bytes) }
    pub fn into_bytes(self) -> Bytes { self.0 }

    /// Bridges an owned `IoMemory` (`Send + 'static`) region into an immutable refcounted
    /// `OwnedSlice` (`Bytes`) inside `euhedral-io` (caching `(as_mut_ptr(), len())` once in an
    /// `IoMemoryOwner<M>` wrapper before freezing into `Bytes::from_owner`), so `euhedral-net`
    /// implements `Piece::from_owned_memory` with `#![forbid(unsafe_code)]`.
    pub fn from_io_memory<M: IoMemory>(mem: M) -> Self { /* safe wrapper over Bytes::from_owner */ }
}

/// Non-contiguous buffer list owned by the kernel from submission until `IoDoneVectored`.
pub struct VectoredBuf {
    slices: [MaybeUninit<OwnedSlice>; INLINE_IO_SLICES], // encapsulated behind safe API in euhedral-io
    overflow: Vec<OwnedSlice>,                           // empty whenever slice count <= 8; capped at MAX_IO_SLICES
    count: usize,
    total_bytes: usize,
}

pub struct IoDoneVectored {
    pub buf: VectoredBuf,
    pub result: io::Result<usize>,
}
```

Sharing `bytes` (`1.x`, zero transitive dependencies, pure Rust, no `build.rs`) at layer 4
(`euhedral-io`) and layer 5 (`euhedral-net`) lets `OwnedSlice` wrap `Bytes` directly with zero
trait-object erasure and adds zero extra packages to `Cargo.lock` because `quinn-proto` already
depends on `bytes` `1.x`.

Engine behavior across platforms:

- **Validation & Refusal:** `count == 0`, `count > MAX_IO_SLICES` (`<= IOV_MAX`), `total_bytes == 0`,
  or `total_bytes > MAX_PIECE` (`(i32::MAX as usize) & !4095`, preventing `i32` CQE result overflow)
  is refused at entry before touching the engine, returning `Err(Refused { error, then, buf })` with
  all slices intact (empty `0`-byte slices are ignored when pushed to `VectoredBuf`).
- **Piece Clamping (`send_piece`):** All three engines (`uring`, `positional`, and `win`) clamp each
  individual kernel submission window across the `(slice_idx, byte_offset)` cursor to at most
  `AsyncIoOptions::send_piece` bytes, bounding per-call kernel copy time identically to `send_with`.
- **Linux `uring`:** Populates `[libc::iovec; INLINE_IO_SLICES]` (or `Box<[libc::iovec]>` when
  `8 < count <= MAX_IO_SLICES`) and `libc::msghdr` **in place** inside `OpSlab::open`'s
  `build(user_data, &mut op)` callback after `op` rests at its stable `OpCell` address (never taking
  self-referential pointers before moving `op`), then submits
  `opcode::SendMsg::new(Fd(sock), msghdr_ptr).flags(MSG_NOSIGNAL)`. On short send or multi-piece
  window advance, `reap` updates the `(slice_idx, byte_offset)` cursor in place under `State::Busy`
  and resubmits via `OpCell::begin_resubmit` until all `total_bytes` move, an error occurs,
  `LimitPassed` fires, or `Cancelled` is observed.
- **Linux `positional`:** Registers `EPOLLOUT` on the engine's `epoll` instance and calls
  `libc::sendmsg(fd, &hdr, MSG_NOSIGNAL | MSG_DONTWAIT)`, advancing the `(slice_idx, byte_offset)`
  cursor across short writes up to `send_piece` per attempt.
- **Windows `win` (`RealSys` and `SimSys`):** Builds `[WSABUF; INLINE_IO_SLICES]` (or
  `Box<[WSABUF]>`) in place inside the pinned `Overlapped` operation slot and calls
  `WSASend(sock, wsabufs_ptr, count, ...)`, resubmitting across `send_piece` windows or partial
  completions. `Buf::Vectored` is handled in `Buf::leak()` (`std::mem::forget` on teardown of an
  in-flight kernel operation so Windows never reads freed slice memory). `SimSys` validates buffer
  pointers, simulates configurable short/complete sends, and supports `CancelIoEx`.

### 3.3 UDP Sockets, `PKTINFO`/ECN Metadata, and GSO/GRO Offload

QUIC (`quinn-proto`) and async DNS require non-blocking UDP sockets with address, ECN, local-IP,
and segmentation/coalescing metadata:

```rust
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EcnCodepoint {
    Ect0 = 0b10,
    Ect1 = 0b01,
    Ce   = 0b11,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpSocketOptions {
    pub dual_stack: bool,
    pub recv_buf_bytes: Option<usize>,
    pub send_buf_bytes: Option<usize>,
    pub dont_fragment: bool,
    pub enable_pktinfo: bool,
    pub enable_ecn: bool,
    pub enable_gro: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpSendMeta {
    pub peer: SocketAddr,
    pub local_ip: Option<IpAddr>,
    pub ecn: Option<EcnCodepoint>,
    /// Segment size for UDP GSO (`UDP_SEGMENT` / Windows `USO`). `None` sends a single datagram.
    pub gso_stride: Option<NonZeroU16>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UdpRecvMeta {
    pub peer: SocketAddr,
    pub local_ip: Option<IpAddr>,
    pub ecn: Option<EcnCodepoint>,
    /// Coalesced segment stride reported by kernel `UDP_GRO` / Windows `URO`, or `len` for single.
    pub gro_stride: u16,
    pub bytes_received: usize,
}
```

Public methods on `AsyncIo`:

- `udp_socket_bind(&self, bind: SocketAddr, opts: UdpSocketOptions) -> io::Result<(OwnedSock, UdpCapabilities)>`:
  - Creates a `SOCK_DGRAM | SOCK_CLOEXEC` socket on Linux/Android or overlapped `WSA_FLAG_OVERLAPPED`
    UDP socket on Windows, configures `IPV6_V6ONLY`, `IP_MTU_DISCOVER` (`IP_PMTUDISC_DO`) /
    `IPV6_MTU_DISCOVER` / Windows `IP_DONTFRAGMENT`, `IP_PKTINFO` / `IPV6_RECVPKTINFO`, `IP_RECVTOS` /
    `IPV6_RECVTCLASS`, and `UDP_GRO` / Windows `UDP_RECV_MAX_COALESCED_SIZE`.
  - Probes GSO (`UDP_SEGMENT` on Linux, `UDP_SEND_MSG_SIZE` on Windows) and returns `UdpCapabilities
    { max_gso_segments: u16, gro_supported: bool, pktinfo_supported: bool, ecn_supported: bool }` so
    `quinn-proto`'s `EndpointConfig` / connection state learns the exact kernel offload capabilities
    at startup (`ES-5`) instead of guessing.
- `send_udp_with` / `send_udp_frame_with`:
  - Submits `IORING_OP_SENDMSG` (Linux `uring`), `sendmsg` (Linux `positional`), or `WSASendMsg` /
    `WSASendTo` (Windows `win`) with inline `sockaddr_storage` and `cmsg` buffer encoding
    `IP_PKTINFO`/`IPV6_PKTINFO`, `IP_TOS`/`IPV6_TCLASS`, and `UDP_SEGMENT` (`gso_stride`).
  - If the kernel rejects a GSO batch with `EIO` or `EINVAL` (for example, a virtual NIC/loopback
    route change that disables segmentation offload mid-process), the completion surfaces a typed
    `UdpGsoRejected` `io::Error` payload so the QUIC endpoint latches `gso_disabled = true` on that
    socket and retransmits as single datagrams without dropping the connection.
- `recv_udp_with` / `recv_udp_frame_with`:
  - Submits `IORING_OP_RECVMSG` / `recvmsg` / `WSARecvMsg` (with `LPFN_WSARECVMSG` and
    `LPFN_WSASENDMSG` loaded once at socket/engine initialization via
    `WSAIoctl(SIO_GET_EXTENSION_FUNCTION_POINTER, WSAID_WSARECVMSG / WSAID_WSASENDMSG)`, falling back
    to `WSARecvFrom` when `PKTINFO`/`ECN`/`URO` are disabled) with a 128-byte `sockaddr_storage` and
    **256-byte (`[u64; 32]`) aligned `cmsg` control buffer** inside the `OpSlab` / `Overlapped` slot
    (ample headroom above the 88-byte worst case of `IPV6_PKTINFO` + `IPV6_TCLASS` + `UDP_GRO`),
    checking `MSG_CTRUNC` and parsing peer address, local IP, ECN bits, and `UDP_GRO` stride on
    completion. Supports `OpOptions { limit }` and `cancel(OpId)`.

### 3.4 Linux Hardware/Kernel TLS (`SOL_TLS`), `KtlsSock`, and Control-Record `sendmsg`/`recvmsg`

Linux `SOL_TLS` attaches an inline TLS Upper Layer Protocol (`TCP_ULP = "tls"`) to a connected TCP
socket. When the egress/ingress NIC advertises `NETIF_F_HW_TLS_TX` or `NETIF_F_HW_TLS_RX`, the
Linux kernel programs the NIC's hardware crypto engine directly; otherwise the kernel encrypts and
decrypts records in kernel space using CPU AES-NI/VAES instructions during the socket copy.

`euhedral-io` exposes safe, platform-portable, typestate-enforced kTLS primitives:

```rust
/// Opaque, move-only kernel TLS key material. Not `Clone`; fields are private so secret bytes can
/// never be copied unzeroized or formatted in logs.
pub struct KtlsCipherInfo {
    inner: KtlsCipherInner,
}

enum KtlsCipherInner {
    // `/usr/include/linux/tls.h`: `TLS_CIPHER_AES_GCM_{128,256}_IV_SIZE = 8`, `SALT_SIZE = 4`
    // for BOTH TLS 1.2 and TLS 1.3 (the 12-byte TLS 1.3 implicit IV splits into 4B salt + 8B iv).
    Tls12Aes128Gcm { key: [u8; 16], salt: [u8; 4], iv: [u8; 8], seq: u64 },
    Tls12Aes256Gcm { key: [u8; 32], salt: [u8; 4], iv: [u8; 8], seq: u64 },
    Tls12ChaCha20Poly1305 { key: [u8; 32], iv: [u8; 12], seq: u64 },
    Tls13Aes128Gcm { key: [u8; 16], salt: [u8; 4], iv: [u8; 8], seq: u64 },
    Tls13Aes256Gcm { key: [u8; 32], salt: [u8; 4], iv: [u8; 8], seq: u64 },
    Tls13ChaCha20Poly1305 { key: [u8; 32], iv: [u8; 12], seq: u64 },
}

impl fmt::Debug for KtlsCipherInfo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("KtlsCipherInfo([REDACTED])")
    }
}

impl Drop for KtlsCipherInfo {
    fn drop(&mut self) { /* zeroizes key, salt, iv, seq via write_volatile + compiler_fence(SeqCst) */ }
}

/// Owned socket typestate proving bidirectional `SOL_TLS` (`TLS_TX` + `TLS_RX`) is installed.
/// Cannot be passed to `AsyncIo::recv_with` (compile error), structurally enforcing `recv_tls_*`.
pub struct KtlsSock(OwnedSock);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KtlsProbe {
    Supported { tls12_gcm: bool, tls13_gcm: bool, chacha20: bool },
    Unsupported,
}

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TlsRecordType(pub u8);

impl TlsRecordType {
    pub const CHANGE_CIPHER_SPEC: Self = Self(20);
    pub const ALERT: Self = Self(21);
    pub const HANDSHAKE: Self = Self(22);
    pub const APPLICATION_DATA: Self = Self(23);
}

pub struct TlsRecvDone {
    pub buf: IoBuf,
    pub result: io::Result<(usize, TlsRecordType)>,
}
```

Five structural rules govern `euhedral-io`'s kTLS implementation:

1. **Startup kernel capability probe (`AsyncIo::ktls_probe(&self) -> KtlsProbe`):** Cached once in a
   `OnceLock<KtlsProbe>` on Linux/Android using ephemeral connected `127.0.0.1:0` TCP (`AF_INET`,
   `SOCK_STREAM`) socket pairs -- one fresh socket per cipher family because Linux `net/tls`
   (`do_tls_setsockopt_conf`) allows `TLS_TX` to be set only once per socket and `TCP_ULP = "tls"`
   is valid only on TCP sockets (never `AF_UNIX`). On Windows, returns `KtlsProbe::Unsupported` with
   zero syscalls.
2. **Two-step ULP attach before `rustls` secret consumption (`AsyncIo::attach_ktls_ulp(&OwnedSock)`
   then `AsyncIo::configure_ktls(sock: OwnedSock, tx: KtlsCipherInfo, rx: KtlsCipherInfo) ->
   Result<KtlsSock, (io::Error, OwnedSock)>`):**
   - `rustls::Connection::dangerous_extract_secrets(self)` **consumes** the `rustls` connection by
     value. Calling `dangerous_extract_secrets` before verifying the socket accepts `TCP_ULP = "tls"`
     would destroy the session if `setsockopt(SOL_TCP, TCP_ULP, "tls")` failed (`ENOENT` or
     container policy).
   - Therefore `AsyncIo::attach_ktls_ulp` runs **first** while `rustls::Connection` is still intact.
     Only after `attach_ktls_ulp` succeeds and the negotiated cipher matches `KtlsProbe` does
     `euhedral-net` extract secrets and call `configure_ktls`, which installs both `TLS_TX` and
     `TLS_RX`, scrubs temporary stack `tls12_crypto_info_*` structs via `write_volatile`, and wraps
     the `OwnedSock` in `KtlsSock` (returning `(err, sock)` untouched if kernel installation fails).
3. **Control-record demuxing via `recv_tls_with` / `recv_tls_frame_with(&self, sock: &KtlsSock, ...)`:**
   - On a `TLS_RX` socket, reading a non-`ApplicationData` TLS 1.3 post-handshake record
     (`NewSessionTicket`, `KeyUpdate`, `Alert`) with plain `recv()` fails with `EIO`. Because
     `KtlsSock` does not expose `RawSock` to `AsyncIo::recv_with`, callers **must** use
     `recv_tls_with` / `recv_tls_frame_with`.
   - `recv_tls_with` submits `IORING_OP_RECVMSG` (or `recvmsg` on `positional`) with a 64-byte
     aligned `cmsg` buffer in `OpCell`, fails closed if `msg_flags & MSG_CTRUNC != 0` or the
     `SOL_TLS` / `TLS_GET_RECORD_TYPE` cmsg is missing on a non-EOF read, and delivers
     `(bytes_read, TlsRecordType)` in `TlsRecvDone` (`Ok((0, TlsRecordType::APPLICATION_DATA))` on
     clean TCP EOF).
4. **Outbound TLS control records via `send_tls_control_with` / `send_tls_control_frame_with(&self,
   sock: &KtlsSock, record_type: TlsRecordType, payload: IoBuf, ...)`:**
   - Submits `IORING_OP_SENDMSG` (or `sendmsg` on `positional`) with a `SOL_TLS` /
     `TLS_SET_RECORD_TYPE` control message carrying `record_type.0` (for example,
     `TlsRecordType::ALERT` with 2-byte `[1, 0]` `close_notify` payload on graceful TLS shutdown or
     `[2, desc]` fatal alert). This ensures kTLS servers and clients emit authentic TLS
     `close_notify` alerts rather than bare TCP FINs.
5. **Vectored application TX directly into `KtlsSock`:** `send_vectored_with` /
   `send_vectored_frame_with` accept `impl AsTxSock` (implemented for both `RawSock` and `&KtlsSock`):
   the kernel frames and encrypts scatter-gather `iovec` slices as `ApplicationData` records (or
   offloads them to the NIC) with zero userspace ciphertext buffer.

### 3.5 TCP Socket Tuning (`set_tcp_nodelay`)

`AsyncIo::set_tcp_nodelay(&self, sock: RawSock, nodelay: bool) -> io::Result<()>` sets `IPPROTO_TCP`
/ `TCP_NODELAY` on Linux/Android and Windows (`SimSys` records the flag for unit assertions). Both
`EuhedralHttpServer` and `EuhedralHttpClient` expose `tcp_nodelay: bool` (default `true`) in their
configs (`ES-5`), eliminating Nagle and delayed-ACK interaction stalls on chunked pieces and HTTP/2
frames.

---

## 4. Unified `euhedral-net` Architecture (Modeled on Java `Euhedral-Execution`)

### 4.1 Mapping from Java `euhedral-spring-core` gRPC to RustEE `euhedral-net`

`euhedral-net` directly adapts the transport architecture of Java
`Euhedral-Execution/euhedral-spring-core` (`EuhedralGrpcServer`, `EuhedralGrpcClient`,
`EuhedralGrpcServerHandler`, `EuhedralGrpcClientHandler`, `GrpcFrame`, `GrpcUtils`) to RustEE's
ownership, `SourceCell`, `TypedFrame`, and lock-free hot-path invariants:

| Java `euhedral-spring-core` Component | RustEE `euhedral-net` Counterpart | RustEE Adaptation and Hot-Path Improvement |
|---|---|---|
| `GrpcFrame.CommunicationMethod` (`SINGLE_RESPONSE`, `CLIENT_STREAM`, `SERVER_STREAM`, `BIDI`) | `CommunicationMethod` (`SingleResponse`, `ClientStream`, `ServerStream`, `Bidi`) | Identical 4-shape taxonomy governing auto-completion and stream-credit rules across HTTP/1.1, HTTP/2, and HTTP/3. |
| `GrpcFrame` (`AbstractFrame`, `respond`, `complete`, `sendError`, `doFinallyWithError`, `replace`) | `HttpFrame<C>` inside `TypedFrame<HttpFrame<C>>` | Thin 8-byte `TypedFrame` pointer (`FrameHead` at offset 0); `C` is monomorphized so `execute` inlines with zero extra `dyn` vtable dispatch; `do_finally_with_error` emits error reply/reset and recycles to `FrameManager`. |
| `GrpcMessage` (`headers` + `ByteString` + `isOrdered`) | `InboundEvent` (`RequestHead` / `ResponseHead` + `PieceChain` + `Headers` trailers + `ordered: bool`) | Zero-copy non-contiguous `PieceChain` and pooled `Headers` (sliced into receive `Piece`s) instead of copying payloads into a contiguous byte array. |
| `EuhedralGrpcServer` (`processSingle` via `SingleUseSource.wrap`, `processStream` via `addUpstream`) | `EuhedralHttpServer<H: HttpService>` + per-connection `TcpConnSource<H>` / `QuicEndpointSource<H>` + `StopBarrier` | Each accepted TCP connection attaches one `TcpConnSource<H>` directly to `ControlPlaneLattice` (distributing work via multi-worker handle shuffling and per-handle `try_acquire()` without manual sharding); unordered `HttpFrame<H>`s and woken waiters pull straight out of `ReadyQueue` (`pull()`), while ordered frames and the single `KeySlot` drain via `request()` + `DownstreamSlot::fast_receiver()`. Optional `StreamSourceHandle` exposes a dedicated `LatticeSource` per stream for custom subgraphs. |
| `EuhedralGrpcServerHandler` (`LatticeSource`, `FrameManager`, `MpmcQueue` `responseQueue`, `onReady`, `pending`, `killSwitch`) | `TcpConnState` / `ActiveStream` inside `SourceCell` + `FrameManager` + `MpscQueue<OutboundCmd>` + `ReadyQueue` | Drains outbound responses/pieces in bounded batches on socket send readiness (`drain(..., batch_limit)`), tracks per-stream demand credit, flips `Arc<AtomicBool>` `kill_switch` on peer cancel/reset/close, and emits ready frames/waiters through `ReadyQueue` with zero `MpmcQueue` and zero `QueueIngestSink`. |
| `EuhedralGrpcClient` + `EuhedralGrpcClientHandler` + `ServerHandle` (`send`, `cancel`, `onError`) | `EuhedralHttpClient<P>` + `ClientCoordinator<P>` + per-connection `ClientConnSource<P>` / `ClientQuicSource<P>` + `ClientStopSource` + `ClientStreamHandle` | Adds caller-configured keep-alive/H2/H3 connection pooling, non-blocking DNS, redirects, range parsing, caller-supplied `RetryPolicy`, and unified `DirectReadyDelivery` / `BufferedSourceDelivery` across parallel per-connection sources. |

### 4.2 Module Layout of `euhedral-net`

```text
euhedral-net/src/
  lib.rs              // Public exports, `#![forbid(unsafe_code)]`, README doctest harness
  piece.rs            // `Piece`, `PieceChain`, `BufferPool` (recycled slab of `Bytes`)
  message.rs          // `Version`, `Method`, `HeaderName`, `KnownHeader`, `HeaderList`, `RequestHead`,
                      // `ResponseHead`, `ByteRange`, `ContentRange`, `RetryAfter`, `Authority`
  frame.rs            // `CommunicationMethod`, `ServerInbound`, `HttpFrame<C>`, `ServerResponder`,
                      // `DetachedResponder`, `ServerStreamSender`, `ClientStreamHandle`,
                      // `CancelHandle`, `DrainHandle`, `PeerEofHandle`, `StreamTxBudget`,
                      // `ClaimCell`-backed `FrameNotifySlot`, `StreamSourceHandle`
  station.rs          // `ReadyQueue`, `WeakReadySink`, `Station<T>`, `Drive`, `Post<T>`
  timeouts.rs         // Per-source `Timeouts<E>` min-heap and `Timer` cancellation handles
  error.rs            // `ProtocolError`, `Refused`, `RefuseReason`, `ServerErrorOrigin`,
                      // `StreamAbortReason`, `StreamClientError`, `ErrorReplyFormatter`
  parse.rs            // Pure sans-IO HTTP/1.1 incremental `RequestParser`, `ResponseParser`,
                      // strict chunked decoder, trailer policy, smuggling defenses
  write.rs            // Pure sans-IO HTTP/1.1 head, chunked, and vectored piece encoder
  proto/
    mod.rs            // Shared protocol helpers and feature-gated exports
    huffman.rs        // Canonical RFC 7541 Huffman encoder/decoder shared by HPACK and QPACK
    h1.rs             // HTTP/1.1 connection engine (keep-alive, pipelining, 100-continue, linger)
    h2/
      mod.rs          // HTTP/2 connection & stream state machine (`Slab<H2Stream>`, flow control)
      frame.rs        // RFC 9113 9-byte binary frame parser and vectored encoder
      hpack.rs        // RFC 7541 static table, bounded ring dynamic table, Huffman codec
    h3/
      mod.rs          // HTTP/3 connection & stream state machine over `quinn_proto::Connection`
      frame.rs        // RFC 9114 variable-length integer and frame codec (`DATA`, `HEADERS`, `GOAWAY`)
      qpack.rs        // RFC 9204 static table, optional dynamic table, encoder/decoder stream state
  tls.rs              // `TlsServerConfig`, `TlsClientConfig`, `TlsOffloadMode`, sans-IO `rustls`
                      // handshake driver, lossless Linux kTLS transition, QUIC `rustls` bridge
  dns.rs              // `DnsResolver` trait, RFC 1035/EDNS0 wire codec, `DnsCache`, `DnsResolverConfig`
  dns/
    async_resolver.rs // `AsyncDnsResolver` / `DnsActor` (`Station`-backed, pullable, zero `QueueIngestSink`)
  server/
    mod.rs            // `EuhedralHttpServer`, `HttpServerConfig`, `StopPolicy`, `StopBarrier`, `HttpServerHandle`
    listener.rs       // `TcpListenerSource<H>` (`Station`-backed TCP accept attaching `TcpConnSource<H>`)
    conn.rs           // Per-connection `TcpConnSource<H>` `LatticeSource` (plain/TLS/kTLS, ALPN h1/h2)
    h1.rs             // HTTP/1.1 dispatch, `euhedral_graph::Sequencer` pipelining (`H1Pipeline`), RFC 9112 barriers
    h2.rs             // HTTP/2 stream dispatch, flow-control credit replenishment, outbound encoding
    tls_io.rs         // TCP and TLS/kTLS `IoFrame` adapters and transport state for `TcpConnSource<H>`
    quic.rs           // UDP QUIC/HTTP/3 `QuicEndpointSource<H>` `LatticeSource`
  client/
    mod.rs            // `ClientConfig`, `CallOptions`, `NetError`, `ClientResponseHandler`, `ClientResponseSource`
    pool.rs           // Caller-sized H1/H2/H3 `ConnectionPool` (`CleanH1Conn`, `Slab`, `ListHead`, `IndexedHeap`)
    range.rs          // `RangeFallbackPolicy`, `BodyAccounting`, `validate_range_response`
    redirect.rs       // `RedirectConfig`, `CredentialStripRule`, `RedirectSanitizer`
    retry.rs          // `RetryPolicy`, `RetryContext`, `RetryTrigger`, `RetryDecision`
    delivery.rs       // Unified `DirectReadyDelivery<R>` + generic `BufferedSourceDelivery<E>` + `CallState`
    tls_io.rs         // TCP/TLS/kTLS `IoFrame` adapters and transport state for `ClientConnSource<P>`
    conn.rs           // Per-connection TCP/TLS `ClientConnSource<P>` `LatticeSource` (H1/H2)
    h3.rs             // Per-UDP-family QUIC/HTTP/3 `ClientQuicSource<P>` `LatticeSource`
    coordinator.rs    // `ClientCoordinator<P>`, `ClientStopSource`, and public `EuhedralHttpClient<P>`
```

### 4.3 Non-Contiguous Pieces (`Piece`, `PieceChain`) and Zero-Allocation Message Heads

To eliminate contiguous body flattening and per-header `String` allocations on hot paths:

```rust
/// An immutable, O(1)-clonable byte slice backed by `bytes::Bytes` (pooled slab slice, static
/// slice, or caller-provided buffer). Never copies payload bytes on clone or sub-slice.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Piece(Bytes);

impl Piece {
    /// Wraps a caller-owned `euhedral_io::IoMemory` region (such as `euhedral_memory::HostSlotLease`
    /// or `HostAllocation`) with zero byte copies and `#![forbid(unsafe_code)]` in `euhedral-net`
    /// by delegating to `euhedral_io::OwnedSlice::from_io_memory(mem).into_bytes()`.
    pub fn from_owned_memory<M: IoMemory>(mem: M) -> Self {
        Self(OwnedSlice::from_io_memory(mem).into_bytes())
    }
}

/// A non-contiguous sequence of `Piece`s transmitted via vectored scatter-gather I/O without
/// flattening into a single buffer.
#[derive(Clone, Debug, Default)]
pub struct PieceChain {
    inline: [Piece; 2],
    inline_len: u8,
    overflow: Vec<Piece>, // empty whenever segment count <= 2
    total_bytes: usize,
}
```

- **`PieceChain` operations (`#[inline]`):** `empty()`, `single(piece)`, `push(piece)` (ignores
  0-byte pieces so empty pieces never emit false zero-length HTTP/1.1 chunks), `len_bytes()`,
  `is_empty()`, `advance(consumed_bytes)` (consumes a prefix in place across segment boundaries),
  and `drain_into_vectored(&mut self, out: &mut VectoredBuf, max_bytes: usize)` (moves slices
  directly into `euhedral_io::VectoredBuf` with zero byte copies).
- **`BufferPool`:** Each `TcpConnSource`, `QuicEndpointSource`, `ClientConnSource`, and
  `ClientQuicSource` holds a bounded free-list pool of fixed-size slab blocks (`BytesMut` blocks
  carved into `Bytes` slices and reclaimed when refcount returns to 1). Steady-state receives read
  into a pooled block, freeze the filled prefix as a `Piece`, and retain the remaining tail
  capacity for the next read.
- **Zero-allocation `Headers`, `RequestHead`, and `ResponseHead`:**
  - `KnownHeader` (`#[repr(u8)]`) enumerates the 72 standard HTTP/1.1, HPACK, and QPACK header names
    (`Host`, `ContentLength`, `ContentType`, `TransferEncoding`, `Connection`, `Accept`,
    `Authorization`, `Cookie`, `SetCookie`, `Range`, `ContentRange`, `Location`, `RetryAfter`,
    `CacheControl`, `Te`, `Trailer`, `Expect`, `AltSvc`, `Upgrade`, `UserAgent`, etc.).
  - `HeaderName` is `Known(KnownHeader) | Custom(Piece)` (validated lowercase ASCII token bytes),
    giving O(1) integer comparison for known headers and zero-copy slicing from the receive `Piece`
    for custom headers.
  - `HeaderValue` wraps a validated `Piece` (`0x09` or `0x20..=0x7e`, plus `sensitive: bool` for
    never-indexed HPACK/QPACK encoding and redirect credential scrubbing).
  - `Headers` stores `Vec<HeaderField>` inside the pooled `HttpFrame<C>`. On frame recycle via
    `Recycler::recycle_owned` and re-checkout via `FrameManager::get()`, `headers.clear()` drops
    `Piece` refcounts while keeping the `Vec` allocation warm for the next request or response.
  - `Version` expands cleanly to `Http10`, `Http11`, `Http2`, and `Http3`.

### 4.4 The Four `CommunicationMethod` Shapes and `HttpFrame<C>`

```rust
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommunicationMethod {
    /// Complete or bounded single request -> single complete response.
    SingleResponse = 0,
    /// Incremental request pieces -> single complete response.
    ClientStream   = 1,
    /// Single request -> incremental response pieces (and optional trailers).
    ServerStream   = 2,
    /// Full-duplex incremental request pieces <-> incremental response pieces.
    Bidi           = 3,
}

pub enum ServerInbound {
    /// Complete unary request (`SingleResponse` or `ServerStream` whose request body fit at once).
    Request {
        head: RequestHead,
        body: PieceChain,
        trailers: Option<Headers>,
    },
    /// Opening head of a `ClientStream` or `Bidi` stream before body pieces finish arriving.
    StreamOpen {
        head: RequestHead,
    },
    /// Next body chunk(s) of an active `ClientStream` or `Bidi` stream.
    StreamData {
        pieces: PieceChain,
        end_stream: bool,
    },
    /// Trailing headers terminating the request stream.
    StreamTrailers {
        trailers: Headers,
    },
    /// Peer reset or transport abort on an already-opened stream.
    StreamAborted {
        reason: StreamAbortReason,
    },
}
```

`HttpFrame<C>` uses an explicit `#[repr(C)]` layout inside `TypedFrame<HttpFrame<C>>` so the
compiler can never reorder cold payload fields ahead of the 24-byte hot dispatch prefix:

```rust
#[repr(C)]
pub struct HttpFrameHot {
    pub method: CommunicationMethod, // 1 byte
    pub inbound_tag: u8,             // 1 byte
    pub flags: u16,                  // 2 bytes (ordered, end_of_stream, response_committed)
    pub consumed_bytes: u32,         // 4 bytes (payload bytes credited on recycle)
    pub stream_token: StreamToken,   // 8 bytes: packed (conn_slot_or_id, stream_gen_id)
} // 16 bytes total

#[repr(C)]
pub struct HttpFrame<C> {
    hot: HttpFrameHot,               // bytes 40..56 of the first 64B cache line (after 40B FrameHead)
    context: C,                      // bytes 56..64 when size_of::<C>() <= 8 (e.g., Arc<Service>)
    inbound: ServerInbound,          // reused in place; `Headers` Vec capacity retained
    responder: ServerResponder,      // lock-free producer handle + stream token + flags
    recycler: Recycler<Self>,        // returns `TypedFrame<Self>` to `FrameManager` + credits window
}

const _: () = {
    assert!(std::mem::offset_of!(HttpFrame<Arc<()>>, inbound) <= 24);
};
```

Shared `FrameManager` checkout contract (avoiding `FrameFactory::replace` sticky-unordered hazard):

- In `euhedral-core`, `FrameFactory` holds a single fixed `id_hash` and `FrameFactory::replace`
  records `was_parallel = !frame.header().is_ordered()` *before* invoking `replace`, unconditionally
  calling `randomize_hash` if a recycled frame was ever unordered. On a shared per-shard
  `FrameManager` serving both `ordered: true` and `ordered: false` routes across many streams,
  `FrameFactory::replace` would permanently randomize subsequent `ordered: true` streams.
- Therefore `euhedral-net` checks out pooled frames directly via `FrameManager::get()` (without
  `FrameFactory`) and explicitly overwrites the header on every checkout:
  ```rust
  *frame.header_mut() = FrameHeader::with_kill_switch(stream_id_hash, Some(kill_switch));
  if !ordered {
      frame.header_mut().randomize_hash(shard_rng_next());
  }
  ```
  This atomically resets `origin`, `id_hash`, the `ordered` bit, and `kill_switch` on every reuse.

Execution and finalizer contract (mirroring `GrpcFrame.java`):

- **`Frame::execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError>` (`#[inline]`):**
  Calls `self.context.execute_frame(header, self.hot.method, &mut self.inbound, &mut self.responder)`.
  Because `C` is a concrete generic parameter on `HttpFrame<C>`, LLVM inlines the caller's handler
  body directly inside `execute_erased::<HttpFrame<C>>` -- only `FrameBox`'s single vtable call
  exists on the worker hot loop.
- **Auto-completion by `CommunicationMethod`:** Calling `responder.respond(head, pieces)` on a
  `SingleResponse` or `ClientStream` frame automatically marks the response stream complete (just as
  `GrpcFrame.respond` calls `complete()` for `SINGLE_RESPONSE` and `CLIENT_STREAM`). Calling
  `responder.open_stream(head)` on `ServerStream` or `Bidi` returns a `ServerStreamSender` whose
  `send_pieces(pieces)`, `send_trailers(trailers)`, `complete()`, and `reset(code)` push lock-free
  commands to the connection's bounded outbound queue.
- **`Frame::do_finally` and `Frame::do_finally_with_error`:**
  - `do_finally` clears transient `PieceChain` handles, preserves `Headers` capacity, credits
    `self.hot.consumed_bytes` back to the stream's atomic flow-control window (Section 4.7), and
    returns `frame` via `Recycler::recycle_owned`. If a terminal `SingleResponse`/`ClientStream`
    frame finished without sending a response (and was not canceled), `responder` automatically
    queues a caller-formatted `500` error reply.
  - `do_finally_with_error(frame, error)` (invoked when `execute` returns `FrameError::Failed` or
    panics under `AbstractExecutor::run`) delegates to `responder.fail_from_frame(&error)` -- which
    emits a caller-formatted `500` reply if response headers were not sent yet, or
    `RST_STREAM(INTERNAL_ERROR)` / `H3_INTERNAL_ERROR` / chunked stream cut if response headers
    were already sent -- and then credits consumed bytes and recycles the frame.

### 4.5 `EuhedralHttpServer<H: HttpService>` and Shape A `LatticeSource` Dispatch

```rust
pub trait HttpService: Clone + Send + Sync + 'static {
    /// Inspects the parsed request head before body frames are emitted, choosing the
    /// `CommunicationMethod`, whether frames of this stream must stay ordered on one CPU
    /// (`ordered: true` by default) or spread unordered across cores, optional per-route body
    /// limits, or an immediate early response (for example, refusing `Expect: 100-continue` with
    /// `401`/`413`/`404` before reading the body).
    fn classify(&self, head: &RequestHead) -> RouteDecision;

    /// Runs on a lattice worker for each `HttpFrame` emitted for an accepted request or stream.
    fn execute_frame(
        &self,
        header: &mut FrameHeader,
        method: CommunicationMethod,
        inbound: &mut ServerInbound,
        responder: &mut ServerResponder,
    ) -> Result<(), FrameError>;
}
```

How `EuhedralHttpServer<H>` schedules connections directly on `ControlPlaneLattice` (Shape A):

1. **Startup / Cold Path (`ES-2`, `ES-5`):** `EuhedralHttpServer::serve(...)` (or
   `serve_with_listener(...)`) validates `HttpServerConfig` (including `max_connections`,
   `outbound_drain_batch` default `32`, `max_outbound_cmds` default `1024`,
   `max_stream_tx_bytes` default `Some(1 MiB)`, `max_h1_pipelined_requests` default `16`, and
   protocol limits), binds the TCP listener (for HTTP/1.1 + HTTP/2) and/or UDP socket (for HTTP/3),
   and attaches `TcpListenerSource<H>`, `QuicEndpointSource<H>`, and `StopBarrier` directly to
   `ControlPlaneLattice`.
2. **Per-Connection TCP Sources (`TcpConnSource<H>`):** Rather than manual connection sharding,
   `TcpListenerSource<H>` (`Station`-backed with `AcceptIoFrame`) accepts sockets via
   `AsyncIo::accept_frame_with`, enforces `max_connections`, and spawns + attaches one
   per-connection `TcpConnSource<H>` directly to `ControlPlaneLattice`. Multi-worker Fisher-Yates
   handle shuffling and per-handle `try_acquire()` distribute active connections automatically
   across all workers with zero manual sharding policy.
3. **Shared `ReadyQueue`, `WeakReadySink`, and `Station<T>` (`src/station.rs`):**
   - `ReadyQueue` (`PointerMpscQueue<FrameBox>` + single-frame `peeked: Option<FrameBox>` inside
     `SourceCell` + `ClosableCount` drain-before-complete guard) is shared by `Station<T>`,
     `TcpConnSource<H>`, `QuicEndpointSource<H>`, `StopBarrier`, `ClientCoordinator<P>`,
     `ClientConnSource<P>`, `ClientQuicSource<P>`, and `ClientStopSource`.
   - `LatticeSource::pull(consumer, stop, demand)` drains ready frames (unordered `HttpFrame`s,
     woken stream waiters, DNS completions, stop waiters) directly with zero core-queue hops,
     stopping before any frame where `stop(&frame)` returns `true` and retaining it in `peeked`
     without banking demand, taking `KeySlot`, or executing protocol work.
   - `LatticeSource::request(demand)` first drains both ordered and unordered ready frames
     (starting with `peeked`) via `DownstreamSlot::fast_receiver()`, then pushes the single
     reusable `KeySlot` frame only if remaining demand > 0 and inbox/outbound/timer work is due.
     No `KeyFrame::execute()` ever calls `downstream.push()` directly; protocol execution only
     enqueues ready frames into `ReadyQueue`.
   - External stream handles (`CancelHandle`, `DrainHandle`, `PeerEofHandle`, `StreamTxBudget`)
     and `ClientStopSource`'s `cancel_waiters` hold a `WeakReadySink` (`Weak<ReadyQueue>`) rather
     than a strong `Arc<ReadyQueue>` so undrained frames inside a `ReadyQueue` can never form a
     reference cycle on immediate `complete()`.
4. **Inside `TcpConnSource<H>` and `QuicEndpointSource<H>` (`SourceCell`):**
   - Owns plain connection state (`TcpConnState<H>` / `QuicState<H>`), a `FrameManager` for
     recycled `HttpFrame<H>`s, a `BufferPool`, per-source `Clock`-driven `Timeouts`, and two
     distinct lock-free inbound queues:
     - **`OutboundCmd` queue (`MpscQueue::bounded(config.max_outbound_cmds)`):** Carries caller
       `respond` / `send_pieces` / `send_trailers` / `reset` commands. When full or closed,
       `ServerResponder` / `DetachedResponder` / `ServerStreamSender` returns `Err(Refused)`
       immediately with caller `PieceChain`/`HeaderList` untouched.
     - **`ControlInbox` (`MpscQueue::with_pool`):** Dedicated non-refusable internal queue carrying
       bounded-cardinality lifecycle, I/O completion, and credit events (`StreamCreditReplenished`,
       `ReloadTls`, stop/drain escalation). Separating `ControlInbox` from `OutboundCmd` ensures
       window credits and shutdown transitions are never blocked when caller outbound queues fill.
   - The source's key frame drains `ControlInbox` first, drains up to `outbound_drain_batch`
     outbound commands per pump turn, issues coalesced `AsyncIo::send_vectored_frame_with` writes,
     and enqueues ready `HttpFrame<H>`s into `ReadyQueue`.
5. **Optional Per-Stream `LatticeSource` (`StreamSourceHandle`):** When `HttpService::classify`
   returns `RouteDecision::AttachSubgraph` for a `ClientStream` or `Bidi` endpoint, `euhedral-net`
   constructs a `StreamSourceHandle` implementing `LatticeSource` directly (`pull()` + `request()`
   via `DownstreamSlot::fast_receiver()`), translating downstream demand directly into that single
   stream's H2 `WINDOW_UPDATE` / H3 stream credit / H1 `recv` gate.

### 4.6 `EuhedralHttpClient<P>`, Per-Connection Sources, and Unified Response Delivery

`EuhedralHttpClient<P>` is parameterized over `P: RetryPolicy = NoRetryPolicy` (monomorphized, zero
`dyn` retry dispatch) and mirrors `EuhedralGrpcClient` (`unaryRequest`, `clientStream`,
`serverStream`, `bidirectionalStream`, `ServerHandle`) across HTTP/1.1, HTTP/2, and HTTP/3:

- **Per-connection client source topology (`src/client/`):**
  - **`ClientCoordinator<P>` (`client/coordinator.rs`):** `Station`-backed `LatticeSource` owning
    `ConnectionPool`, DNS dispatch, call deadlines, retry/backoff timers, redirect transitions,
    active call routing, and post-close backpressured deliveries.
  - **`ClientConnSource<P>` (`client/conn.rs`):** One per-connection `LatticeSource` attached
    directly to `ControlPlaneLattice` per live TCP/TLS HTTP/1.1 or HTTP/2 connection, owning its
    own `SourceCell<ConnState<P>>`, `AsyncIo` recv/send loop (`client/tls_io.rs`), TLS/kTLS state,
    `ReadyQueue`, and H1/H2 codec so independent connections progress in parallel across workers.
    Pre-wire races against an idle H1 socket closed by the peer or an H2 connection entering drain
    bounce the call back to `ClientCoordinator<P>` without committing wire bytes or consuming a
    caller retry attempt.
  - **`ClientQuicSource<P>` (`client/h3.rs`):** One per-UDP-family (IPv4 / IPv6) `LatticeSource`
    attached directly to `ControlPlaneLattice` for client QUIC / HTTP/3 connections, GRO/GSO
    datagram I/O, and multiplexed `IndexedHeap<Instant>` timers.
  - **`ClientStopSource` (`client/coordinator.rs`):** Dedicated `LatticeSource` holding two
    `ReadyQueue`s (`cancel_waiters` handed to `CancelHandle` via `WeakReadySink`, plus
    `stop_waiters` for `EuhedralHttpClient::stop` frames) and a `ClosableCount` intake guard so
    concurrent call submitters settle cleanly before shutdown completes, with zero `QueueIngestSink`.
- **Unified response delivery (`client/delivery.rs`):**
  - **`DirectReadyDelivery<R>`:** Used by callback-based calls (`unary`, `client_stream`,
    `server_stream`, `bidi_stream`). Emits ordered `SourceEventFrame<R>`s straight into the owning
    source's `ReadyQueue` (no per-call `MpscQueue`, no drain-frame indirection, no `QueueIngestSink`).
  - **`BufferedSourceDelivery<E: ResponseFrameEncoder>`:** Single generic adapter backing both
    `server_stream_source` (`HandlerEventEncoder<R>`) and `bidi_stream_source` (`RawEventEncoder`),
    buffering and flushing response frames into `ClientResponseSource` (`StreamSourceHandle`) under
    downstream demand with backpressure.

```rust
pub trait ClientResponseHandler: Send + 'static {
    /// Invoked when a non-final `1xx` informational head arrives (bounded by `max_interim_responses`).
    fn on_interim_head(&mut self, _head: ResponseHead) {}
    /// Invoked once when the final response status and headers arrive.
    fn on_head(&mut self, head: ResponseHead, header: &mut FrameHeader) -> Result<(), FrameError>;
    /// Invoked incrementally as each batch of response body `Piece`s arrives under lattice demand.
    fn on_pieces(&mut self, pieces: PieceChain, header: &mut FrameHeader) -> Result<(), FrameError>;
    /// Invoked once when the response completes cleanly (carrying optional validated trailers).
    fn on_complete(&mut self, trailers: Option<Headers>, header: &mut FrameHeader) -> Result<(), FrameError>;
    /// Invoked once if the call fails, resets, times out, or is canceled.
    fn on_error(&mut self, error: NetError);
}

impl<P: RetryPolicy> EuhedralHttpClient<P> {
    /// Unary request -> single response (with incremental piece delivery to `handler`).
    pub fn unary<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, CallOptions, R)>>;

    /// Streaming request body -> single response.
    pub fn client_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, CallOptions, R)>>;

    /// Single request -> streaming response pieces delivered under lattice demand.
    pub fn server_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, CallOptions, R)>>;

    /// Full-duplex streaming request pieces <-> streaming response pieces.
    pub fn bidi_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, CallOptions, R)>>;
}
```

`ClientStreamHandle` (the RustEE counterpart to `EuhedralGrpcClient.ServerHandle`):

- `cancel_handle(&self) -> CancelHandle`: returns a clonable `CancelHandle` sharing the call's
  `kill_switch` and cancellation slot so callers can still cancel in-flight response reception even
  after `complete(self)` or `error(self, ...)` consumes `ClientStreamHandle` by value.
- `send_pieces(&self, pieces: PieceChain) -> Result<(), Refused<PieceChain>>`: non-blocking enqueue
  to the stream's bounded `MpscQueue::bounded` outbound queue; returns `Err(Refused { error, buf:
  pieces })` untouched if the stream was closed, canceled, or its caller-configured
  `max_pending_send_bytes` / `max_outbound_cmds` cap is full.
- `send_trailers(&self, trailers: Headers) -> Result<(), Refused<Headers>>`: sends trailing headers
  and marks the request stream half-closed (`END_STREAM` / final `0\r\n` chunk + trailers).
- `complete(self)`: half-closes the request stream cleanly (`0\r\n\r\n` on H1 chunked, empty `DATA`
  with `END_STREAM` on H2, `finish()` on H3 `SendStream`).
- `cancel(&self)`: sets the call's shared `kill_switch`, cancels any in-flight DNS `OpId`, connect
  `OpId`, or retry deadline wait, or sends `RST_STREAM(CANCEL)` / `STOP_SENDING`+`RESET_STREAM` (or
  closes an H1 socket mid-transfer).
- `error(self, cause: StreamClientError)`: aborts the stream with an explicit error code (`RST_STREAM`
  / `RESET_STREAM`) and notifies local frames if not yet completed.
- **Demand-driven response consumption:** The caller can either supply a concrete
  `ClientResponseHandler` (receiving pooled `HttpFrame`s for `on_head`, each `on_pieces` batch as it
  arrives -- **never** waiting for the whole response body -- and `on_complete`) OR call
  `server_stream_source(...)` / `bidi_stream_source(...)` to get `(ClientStreamHandle,
  Arc<ClientResponseSource>)` where `ClientResponseSource` implements `LatticeSource` directly.

### 4.7 Demand-Driven Backpressure (`SE-1`) Across Protocols

`LatticeSource::request(demand)` controls upstream network flow across all three HTTP versions
without head-of-line or recycle-wakeup deadlocks:

1. **Shard / Stream Credit Accounting:** Every active receiving stream maintains `frame_credit` (how
   many `HttpFrame`s downstream has demanded) and `byte_window` (configured `stream_recv_window_bytes`).
2. **HTTP/1.1:** Each connection reads at most `read_chunk` bytes per `recv_frame_with`. When the
   active stream's `frame_credit == 0` or unconsumed queued bytes reach `stream_recv_window_bytes`,
   `ConnState` withholds issuing the next `recv_frame_with`, letting TCP's kernel receive window
   apply natural TCP zero-window backpressure to the peer. Replenishing `demand` immediately re-arms
   `recv_frame_with`.
3. **HTTP/2 (Decoupled Connection Window + Non-Refusable Recycle Wakeup):**
   - **Connection receive window (`stream_id == 0`):** Replenished as valid `DATA` frames parse off
     the wire (accumulated and emitted as connection `WINDOW_UPDATE` once crossing
     `conn_window_update_threshold`), while total buffered bytes across the connection remain
     strictly bounded by `max_concurrent_streams * stream_recv_window_bytes` (and
     `H2Config::conn_recv_window_bytes`). Consequently, one slow or paused stream (`frame_credit == 0`)
     stalls **only** its own stream window and can never starve healthy sibling streams on the same
     connection.
   - **Padding accounting:** On RFC 9113 `PADDED` `DATA` frames, the `1 + pad_len` non-payload
     bytes are credited immediately upon frame parse to both connection and stream replenishment
     accumulators so padding never leaks window capacity.
   - **Stream receive window (`stream_id > 0`) & cross-worker wakeup:** Payload bytes are credited
     back to the stream window only when the carrying `HttpFrame` finishes `execute` and runs
     `do_finally` on a worker. `do_finally` atomically adds `frame.hot.consumed_bytes` to the
     stream's shared `recycled_bytes: AtomicU32`; whenever the accumulated count crosses
     `window_update_threshold` (`initial_stream_window / 2` default) and flips `credit_queued:
     AtomicBool` from `false` to `true`, the worker pushes `ControlEvent::StreamCreditReplenished {
     conn_slot, stream_id }` into the shard's non-refusable `ControlInbox` and wakes the shard's
     `KeySlot`. Thus even when the peer's stream window is `0` (zero incoming socket events) and the
     caller `OutboundCmd` queue is completely full, frame recycling deterministically wakes the
     shard to emit `WINDOW_UPDATE`.
4. **HTTP/3 (QUIC):** `quinn-proto` only sends `MAX_STREAM_DATA` to the peer as bytes are read out
   of `conn.recv_stream(id).read(...)`. `QuicEndpointSource` reads chunks from `quinn-proto`'s
   `RecvStream` **only** while the stream has positive `frame_credit` and stream buffer space (while
   keeping connection-level `MAX_DATA` sized to prevent single-stream starvation), and frame recycle
   wakes `QuicEndpointSource` via its `ControlInbox` + `KeySlot` to resume reading paused streams.

### 4.8 Shared Kill Switch (`Arc<AtomicBool>`), `ClaimCell` Waiters, and `StreamTxBudget`

Every request/stream allocates or reuses (when the previous switch stayed `false`) an
`Arc<AtomicBool>` `kill_switch` installed on every `HttpFrame` of that stream via
`FrameHeader::with_kill_switch(stream_id_hash, Some(kill_switch.clone()))`:

- **Triggers that set `kill_switch` (`SeqCst` via `FrameNotifySlot::trigger`):**
  - Peer TCP RST / premature EOF before request/response framing ends.
  - Peer HTTP/2 `RST_STREAM` or connection `GOAWAY` with error / stream ID above `last_stream_id`.
  - Peer HTTP/3 `RESET_STREAM`, `STOP_SENDING`, or connection close.
  - Client `CancelHandle::cancel()` / `ClientStreamHandle::cancel()`.
  - Server graceful stop `drain_limit` expiration or `ServerHandle::stop_now`.
- **Automatic lattice effect:** RustEE's `AbstractExecutor::run` checks `frame.is_alive()` before
  `execute`: any queued `HttpFrame` of a killed stream skips `execute` and goes straight to
  `do_finally` -> `recycle`.
- **`ClaimCell`-backed `FrameNotifySlot` (`CancelHandle`, `DrainHandle`, `PeerEofHandle`):**
  - Rather than allocating bounded-1 `MpmcQueue`s per handle, each notification handle embeds an
    inline `ClaimCell<Option<FrameBox>>` paired with its atomic flag (`kill_switch`, `draining`,
    or `peer_eof`) via `SeqCst` Dekker handoff and an optional `WeakReadySink` (`Weak<ReadyQueue>`)
    pointing at the owning source's `ReadyQueue` (zero `MpmcQueue` and zero `QueueIngestSink`).
  - `DrainHandle` (`is_draining` / `on_drain`) signals graceful server stop without falsely
    claiming peer cancellation.
  - `PeerEofHandle` (`is_peer_eof` / `on_peer_eof`) signals peer half-close (TCP `FIN` or TLS
    `close_notify`) distinct from cancellation so half-closed HTTP/1.1 streaming responses can
    finish cleanly.
- **`ClaimCell`-backed `StreamTxBudget` (`on_writable`):**
  - Tracks per-stream unsent response bytes lock-free (`unsent_bytes: AtomicUsize`,
    `closed: AtomicBool`, cap `HttpServerConfig::max_stream_tx_bytes` default `Some(1 MiB)`).
  - Stores `(min_free_bytes, FrameBox)` atomically together inside a single
    `ClaimCell<Option<(usize, FrameBox)>>` paired with `has_waiter: AtomicBool` and a
    `WeakReadySink`, eliminating both per-stream `MpmcQueue` allocation and split-threshold races
    on concurrent re-arm and byte release.

---

## 5. TLS 1.2/1.3, Hardware kTLS Offload, and QUIC Crypto Architecture

### 5.1 Explicit Caller Configuration (`TlsServerConfig` and `TlsClientConfig`)

In compliance with "No policy in RustEE", `euhedral-net` ships zero implicit root certificates and
zero hidden security defaults:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlsOffloadMode {
    /// Attempt bidirectional Linux kTLS (`TLS_TX` + `TLS_RX`) when kernel and cipher support it;
    /// fall back seamlessly per socket to userspace `rustls` (CPU AES-NI/VAES/ARMv8 Crypto).
    /// Note: Linux `SOL_TLS` does not support in-place mid-stream `KeyUpdate` rekeying; choose
    /// `UserspaceOnly` when live mid-stream TLS 1.3 `KeyUpdate` without connection retirement is required.
    Auto,
    /// Require bidirectional Linux kTLS on every TCP TLS connection; close/fail the handshake with
    /// `NetError::KtlsUnavailable` if the kernel or negotiated cipher cannot enable kTLS.
    RequireKtls,
    /// Always run TLS record encryption/decryption in userspace via `rustls` (supports live
    /// bidirectional TLS 1.3 `KeyUpdate` in place).
    UserspaceOnly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AlpnProtocol {
    Http3,  // b"h3" (UDP QUIC only)
    Http2,  // b"h2"
    Http11, // b"http/1.1"
}
```

- **`TlsClientConfig`:** Requires the caller to pass an explicit `ClientTrust` (`RootStore(Arc<RootCertStore>)`
  loaded from caller PEM/DER anchors, or `CustomVerifier(Arc<dyn ServerCertVerifier>)`). Configures
  `alpn_protocols: Vec<AlpnProtocol>` (validated non-empty; `Http3` rejected on TCP-only config),
  `tls_versions` (TLS 1.3 + 1.2 default for TCP; TLS 1.3 required for QUIC), optional client mTLS
  identity, SNI enablement, `session_resumption_capacity`, `enable_0rtt: bool` (`false` by default;
  when opted in, restricted strictly to idempotent methods), `max_post_handshake_tickets: usize`
  (default `8`; excess tickets close the connection to prevent ticket-flood DoS),
  `ktls_tx_rekey_retire_records: u64` (default `1 << 23`, validated strictly below RFC 8446 section
  5.5's `2^24.5` AES-GCM confidentiality bound), `handshake_limit: Option<Duration>`, and
  `offload: TlsOffloadMode` (default `TlsOffloadMode::Auto`).
- **`TlsServerConfig`:** Takes caller certificate chain(s) + private key (or SNI `ResolvesServerCert`
  callback), optional client-cert mTLS verifier (`WebPkiClientVerifier`), `alpn_protocols` (default
  `[Http2, Http11]` on TCP, `[Http3]` on QUIC), `session_ticket_keys` / stateful cache cap,
  `enable_0rtt: bool` (`false` default), `max_post_handshake_tickets: usize` (default `8`),
  `ktls_tx_rekey_retire_records: u64` (default `1 << 23`), `handshake_limit`, and
  `offload: TlsOffloadMode`.
- **Safe, lock-free live TLS reload (`ES-7`, `#![forbid(unsafe_code)]`):** `ServerHandle::reload_tls(Arc<TlsServerConfig>)`
  enqueues `ControlEvent::ReloadTls(Arc<TlsServerConfig>)` onto every TCP shard's and QUIC
  endpoint's non-refusable `ControlInbox` and wakes its `KeySlot`. Each shard swaps its local
  `Arc<TlsServerConfig>` inside its single-writer `SourceCell` -- requiring zero locks, zero
  `AtomicPtr` raw-pointer dereferences, and zero use-after-free hazard while existing connections
  keep their established sessions.
- Both configs set `rustls_config.enable_secret_extraction = (offload != TlsOffloadMode::UserspaceOnly)` at construction (`ES-5`).

### 5.2 Race-Free TCP TLS Handshake and Linux kTLS (`SOL_TLS`) Cutover State Machine

Every TCP TLS connection progresses through an explicit four-state `TlsState` inside `ConnState`:

```text
Handshaking(Box<rustls::Connection>)
  -> (if UserspaceOnly or cipher unsupported) Userspace(Box<rustls::Connection>)
  -> (if Auto/RequireKtls and cipher supported) DrainingForKtls(Box<rustls::Connection>)
  -> CuttingOver
  -> KernelOffload(KtlsSock)
```

1. **Record-Aligned Sans-IO Handshake (`TlsState::Handshaking`):**
   - Incoming ciphertext read via `AsyncIo::recv_frame_with` into `raw_cipher_buf` is framed at
     5-byte TLS record headers (`content_type: u8, legacy_version: u16, length: u16`) and fed into
     `tls.read_tls(...)` + `tls.process_new_packets()?` **one complete TLS record at a time** until
     `!tls.is_handshaking()`. Outbound handshake flights drain via `tls.write_tls(&mut buf)` into
     `AsyncIo::send_vectored_frame_with`, bounded by `handshake_limit`.
   - As soon as `!tls.is_handshaking()`, `tls.alpn_protocol()` selects `ConnProtocol::Http2` (`b"h2"`)
     or `ConnProtocol::Http11` (`b"http/1.1"` or `None` when HTTP/1.1 is permitted); any unconfigured
     ALPN token fails the connection immediately.
   - Next, `ConnState` checks `io.ktls_probe()` against `tls.negotiated_cipher_suite()`
     (`TLS13_AES_128_GCM_SHA256`, `TLS13_AES_256_GCM_SHA384`, `TLS13_CHACHA20_POLY1305_SHA256`, or
     TLS 1.2 ECDHE equivalents). If unsupported, `Auto` transitions directly to
     `TlsState::Userspace(tls)` and `RequireKtls` fails with `NetError::KtlsUnavailable`.
2. **Quiescent Drain Before Cutover (`TlsState::DrainingForKtls`):**
   - Because `rustls::Connection::dangerous_extract_secrets(self)` consumes `rustls::Connection` by
     value, `TLS_TX` and `TLS_RX` can never be installed separately across an incomplete `rustls`
     record, nor while an `AsyncIo` userspace-ciphertext send or plain `recv` is still in flight in
     the kernel (which would double-encrypt unsent handshake/ticket bytes on `TLS_TX` or race plain
     `recv` against `TLS_RX`).
   - Therefore `DrainingForKtls` enforces three drain rules:
     1. **Drain coalesced complete records:** Any complete post-handshake TLS records that arrived
        behind `Finished` in `raw_cipher_buf` (for example, a coalesced `PRI * HTTP/2.0` preface,
        `GET /`, or `NewSessionTicket`) are fed record-by-record through `tls.read_tls` +
        `tls.process_new_packets()`, draining `tls.reader()` into HTTP `ReadBuf` and advancing
        `rustls`'s `rx_seq`.
     2. **Finish at most one straddling record, then hold `recv`:** If a single partial TLS record
        (`1..total_record_len` bytes) is already buffered at the tail of `raw_cipher_buf`,
        `DrainingForKtls` issues `recv_frame_with` capped to the exact `missing_record_bytes` needed
        to complete and decrypt that one record, and issues **zero** further plain `recv` operations
        once `raw_cipher_buf.is_empty()`.
     3. **Flush all userspace TX to completion:** Any remaining outbound handshake or initial ticket
        bytes in `tls.wants_write()` are submitted via `send_vectored_frame_with`, and new HTTP
        outbound frames stay queued in `ConnState` until `in_flight_tx` reaps to `None`.
3. **Atomic Cutover Guard (`TlsState::CuttingOver -> KernelOffload(KtlsSock)`):**
   - `DrainingForKtls` enters `CuttingOver` via a non-panicking runtime guard (never `assert!` on
     peer network state) **if and only if**:
     ```rust
     raw_cipher_buf.is_empty()
         && !tls_has_unread_plaintext
         && !tls.wants_write()
         && in_flight_tx.is_none()
         && in_flight_rx.is_none()
     ```
   - **Step 1 (Attach ULP Before Consuming `rustls`):** Calls `io.attach_ktls_ulp(&sock)`. If the
     kernel refuses (`ENOENT` / `EPERM` / `EOPNOTSUPP`), `tls` has **not** been consumed yet, so
     `Auto` transitions losslessly to `TlsState::Userspace(tls)` (and `RequireKtls` fails with
     `NetError::KtlsUnavailable`).
   - **Step 2 (Extract Secrets & Install Bidirectional `SOL_TLS`):** Calls
     `tls.dangerous_extract_secrets()` (consuming `tls` once), splits each 12-byte TLS 1.3 AES-GCM
     implicit IV into `salt: [u8; 4]` + `iv: [u8; 8]` matching `/usr/include/linux/tls.h`, and calls
     `io.configure_ktls(sock, tx_info, rx_info) -> Result<KtlsSock, (io::Error, OwnedSock)>`.
     `KtlsCipherInfo::drop` zeroizes key material, and `ConnState` enters
     `TlsState::KernelOffload(ktls_sock)`, where `KtlsSock` makes accidental plain `recv_with` calls
     a compile error.

### 5.3 Post-Handshake TLS 1.3 Control Records, `close_notify`, and `KeyUpdate` Retirement

In `TlsState::KernelOffload(KtlsSock)`, all reads use `AsyncIo::recv_tls_frame_with(&ktls_sock, ...)`,
returning `(bytes_read, TlsRecordType)`, and control writes use
`AsyncIo::send_tls_control_frame_with(&ktls_sock, record_type, ...)`:

- **`TlsRecordType::APPLICATION_DATA` (`23`):** Plaintext bytes are already decrypted in place in
  `IoBuf` by NIC hardware or kernel `SOL_TLS`; pass straight to the HTTP/1.1 or HTTP/2 parser.
- **`TlsRecordType::ALERT` (`21`):** Parse the 2-byte `[level, description]` plaintext alert:
  - `[1, 0]` (`warning` / `close_notify`): treat as clean cryptographic EOF (satisfying
    authenticated read-to-close termination on HTTP/1.0 and HTTP/1.1).
  - Any other alert: abort connection with `NetError::TlsAlert(description)` and evict from pool.
- **Outbound `close_notify` on Graceful Close:** Whenever a `KernelOffload(KtlsSock)` connection
  closes cleanly (after response completion, HTTP/1.1 read-to-close response end, or HTTP/2 final
  `GOAWAY` drain), `ConnState` transmits a 2-byte `[1, 0]` `close_notify` alert via
  `send_tls_control_frame_with(&ktls_sock, TlsRecordType::ALERT, ...)` before closing the socket, so
  our own and third-party strict TLS peers never see an unauthenticated TCP FIN (`NetError::TlsTruncated`).
- **`TlsRecordType::HANDSHAKE` (`22`):** Inspect TLS 1.3 handshake message type byte:
  - `NewSessionTicket` (`4`): bounded on both client and server by `max_post_handshake_tickets`
    (default `8`; exceeding the budget closes the connection with `ProtocolError::TooManyTlsTickets`);
    discarded when resumption is disabled or parsed when session tickets are enabled.
  - `KeyUpdate` (`24`): neither `rustls 0.23` (`dangerous_extract_secrets` exposes only derived
    `(key, iv)`, not `application_traffic_secret_N`) nor Linux `net/tls` (`do_tls_setsockopt_conf`
    returns `-EBUSY` on any second `TLS_TX`/`TLS_RX` `setsockopt`) supports in-place kernel rekeying.
    Because subsequent peer records are encrypted under the rotated RX key, `ConnState` immediately
    latches `rx_stopped_on_key_update = true` (issuing zero further `recv_tls_frame_with` reads),
    initiates a clean connection drain on the still-valid `TLS_TX` key (sending HTTP/2
    `GOAWAY(last_stream_id, NO_ERROR)` or HTTP/1.1 `Connection: close` so active responses finish),
    emits outbound `close_notify` via `send_tls_control_frame_with`, and closes/retires the socket
    (pooled clients open a fresh connection transparently for subsequent calls).
- **Proactive TX Record Retirement:** `ConnState` increments `tx_records_sent` on outbound writes
  and initiates the same graceful connection retirement (`GOAWAY(NO_ERROR)` / pool eviction +
  `close_notify`) once `tx_records_sent >= ktls_tx_rekey_retire_records`, retiring the socket well
  before AEAD sequence exhaustion. Workloads requiring uninterrupted mid-stream `KeyUpdate` select
  `TlsOffloadMode::UserspaceOnly`.
- **Unexpected record types:** Immediately emit fatal `unexpected_message` alert (`[2, 10]`) via
  `send_tls_control_frame_with` and close with `ProtocolError::UnexpectedTlsRecord`.

### 5.4 HTTP/3 / QUIC TLS 1.3 and UDP Offload

Linux kTLS (`SOL_TLS`) is a TCP ULP and cannot be used for QUIC because RFC 9001 carries raw TLS 1.3
handshake messages inside QUIC `CRYPTO` frames without TLS record headers and protects QUIC packets
individually with AEAD + header protection over UDP.

For HTTP/3, hardware acceleration combines two mechanisms:

1. **CPU Hardware Crypto Offload:** `quinn_proto::crypto::rustls::QuicServerConfig` and
   `QuicClientConfig` share the exact same `rustls` crypto provider (`aws-lc-rs` AES-NI / VAES +
   VPCLMULQDQ / SHA-NI / ARMv8 Crypto) configured in `TlsServerConfig` / `TlsClientConfig`, giving
   hardware-accelerated AES-128-GCM / AES-256-GCM packet and header protection with zero duplicate
   TLS configuration.
2. **Kernel/NIC UDP GSO & GRO Batching:** `QuicEndpointSource` sizes `quinn-proto`'s transmit buffer
   to `max_gso_segments * max_udp_payload_size` (up to 64 segments per `sendmsg` via `UDP_SEGMENT`
   on Linux / `USO` on Windows) and receives coalesced datagram trains via `UDP_GRO` / `URO`,
   cutting per-packet syscall and `io_uring` SQE/CQE overhead by an order of magnitude while staying
   100% inside `euhedral-io`'s safe `AsyncIo` boundary.

---

## 6. Wire Protocol Engines (HTTP/1.1, HTTP/2 + HPACK, HTTP/3 + QPACK)

Every protocol codec in `euhedral-net::proto` is a pure, deterministic sans-IO state machine owned
inside a `SourceCell` (`ES-1`, `ES-20`). None touches sockets, clocks, or locks directly; arbitrary
1-byte to multi-megabyte buffer splits produce bit-identical protocol events (`ES-23`).

### 6.1 HTTP/1.1 Engine (`proto::h1`, `parse`, `write`)

#### 6.1.1 Strict Request-Smuggling Defenses (Retained and Extended)

`RequestParser` and `ResponseParser` enforce RFC 9112 strictness wherever leniency could let two
intermediaries disagree on message boundaries:

- Line endings must be exact `\r\n`; bare `\n` and interior `\r` fail with `ParseError::BadLineEnding` (`400`).
- Up to `max_leading_empty_lines` (default 4, configurable) leading `\r\n` lines before a request
  start line are skipped; more fail with `ParseError::BadRequestLine` (`400`).
- Obsolete header line folding (`SP`/`HTAB` at line start) fails with `ParseError::ObsoleteFolding` (`400`).
- Whitespace between header name and `:` fails with `ParseError::SpaceBeforeColon` (`400`).
- Header names must be RFC 9110 `tchar` tokens; values must be `0x09` or `0x20..=0x7e` (non-ASCII
  `obs-text` `0x80..=0xff` and control characters are refused).
- Multiple `Host` lines, missing `Host` on HTTP/1.1, percent-escapes or sub-delimiters in registered
  host names, `IPvFuture`, or ports above `65535` fail with `ParseError::BadHost` (`400`). Routing
  always uses `RequestHead::authority()` (target authority wins over `Host`, RFC 9112 section 3.2.2).
- Identical duplicate `Content-Length` headers coalesce per RFC 9110 section 8.6, whereas
  **conflicting** duplicate `Content-Length` values or non-digit bytes fail with
  `ParseError::ConflictingContentLength` or `BadContentLength` (`400`).
- **Any** co-occurrence of `Transfer-Encoding` and `Content-Length` in one request or response fails
  immediately with `ParseError::TransferEncodingWithContentLength` (`400`), closing the connection.
- When `Limits::allow_chunked_requests` (`true` by default) is configured `false`, a request
  carrying `Transfer-Encoding: chunked` without `Content-Length` is refused with
  `ParseError::LengthRequired` (`411 Length Required`).
- On HTTP/1.0, any `Transfer-Encoding` header fails with `ParseError::BadTransferEncoding` (`400`).
- On HTTP/1.1, `Transfer-Encoding` whose final non-empty coding is not `chunked` (or that repeats
  `chunked` twice, e.g., `chunked, chunked`, or contains an unknown transfer coding before `chunked`
  since compression transfer codings are not negotiated) fails with `ParseError::BadTransferEncoding`
  (`400` on requests; `NetError::Malformed` on client responses).
- Informational `1xx` responses (`100`, `102`, `103`) on client `ResponseParser` (as well as HTTP/2
  and HTTP/3 response streams) are bounded by `Limits::max_interim_responses` (default `4`; excess
  fails with `NetError::TooManyInterimResponses`). Unsolicited `101 Switching Protocols` is refused
  on HTTP/1.1 and unconditionally fails with `PROTOCOL_ERROR` / `H3_MESSAGE_ERROR` on HTTP/2 and HTTP/3.

#### 6.1.2 Strict Bidirectional Chunked Transfer Coding

Both `RequestParser` (server inbound) and `ResponseParser` (client inbound) decode `chunked` bodies
through a shared, zero-copy `ChunkedDecoder` state machine:

```text
ChunkSizeStart -> ChunkSizeHex -> ChunkExt -> ChunkSizeLf
               -> ChunkData { remaining } -> ChunkDataCr -> ChunkDataLf -> (loop to ChunkSizeStart)
               -> (when size == 0) TrailerLine -> Complete
```

Invariants of `ChunkedDecoder` (configurable via `Limits`):

1. **Bounded hex digits (`Limits::max_chunk_hex_digits`, default `16`, range `1..=16`):**
   - Every ASCII hex digit (`0-9`, `a-f`, `A-F`) increments `digit_count` (leading zeros included,
     so `000000000000000001` cannot stall or bypass the digit bound).
   - Exceeding `max_chunk_hex_digits`, encountering any non-hex byte (including `+`, `-`, or
     leading/trailing whitespace around the hex digits: only exact `1*HEXDIG [chunk-ext] CRLF` is
     accepted, refusing BWS), or overflowing `u64` / `usize` fails immediately with
     `ParseError::BadChunkSize` (`400`).
2. **Cumulative body limit (`Limits::max_body_bytes`):**
   - Checked **as soon as `chunk_size` finishes parsing**, before reading `ChunkData`:
     `decoded_bytes.checked_add(chunk_size)` exceeding `max_body_bytes` fails immediately with
     `ParseError::BodyTooLarge` (`413` if headers were not yet answered, or connection close if
     already streaming).
3. **Chunk extensions (`Limits::max_chunk_ext_bytes`, default `0`):**
   - Default `0` refuses any `;` chunk extension with `ParseError::ChunkExtensionRefused` (`400`),
     eliminating chunk-extension smuggling discrepancies across proxies.
   - Callers that need extensions set `max_chunk_ext_bytes > 0`, which validates strict RFC 9112
     `chunk-ext` grammar (`; token [ "=" ( token / quoted-string ) ]`, zero bare `\r` or `\n`)
     within the byte budget and discards extension metadata.
4. **Zero-copy piece slicing in `ChunkData`:**
   - Given an input `Piece` (or slice), `ChunkData` slices `min(input.len(), remaining)` directly as
     a `Piece` with zero copy and decrements `remaining`.
   - `ChunkDataCr` and `ChunkDataLf` require exact `\r\n` immediately after `remaining == 0`; any
     extra byte fails with `ParseError::BadChunkFraming` (`400`).
5. **Trailers (`TrailerPolicy`):**
   - `Limits::trailer_policy`:
     - `TrailerPolicy::Refuse` (default for strict APIs that use no trailers): any non-empty line
       after `0\r\n` fails with `ParseError::TrailersRefused` (`400`), while `0\r\n\r\n` completes.
     - `TrailerPolicy::Ignore { max_bytes, max_headers }`: parses and validates trailer syntax and
       forbidden-name rules within budgets, then discards them.
     - `TrailerPolicy::Accept { max_bytes, max_headers }`: parses, validates, and delivers `Headers`
       in `StreamTrailers` / `Request.trailers` / `Response.trailers`.
   - **Forbidden trailer headers (enforced in both `Ignore` and `Accept`):** RFC 9110 section 6.5.1
     forbids framing, routing, authentication, and control headers in trailers. `ChunkedDecoder`
     unconditionally refuses `Transfer-Encoding`, `Content-Length`, `Host`, `Connection`,
     `Keep-Alive`, `TE`, `Trailer`, `Upgrade`, `Authorization`, `Proxy-Authorization`, `Cookie`,
     `Set-Cookie`, `Expect`, `Range`, `Content-Range`, `Cache-Control`, and `Max-Forwards` in a
     trailer section with `ParseError::ForbiddenTrailerHeader` (`400`), preventing trailer-based
     header injection.

#### 6.1.3 Vectored Non-Contiguous HTTP/1.1 Writer

`write.rs` extends to encode directly into `VectoredBuf` without copying payload `Piece`s:

- **Fixed-length message (`write_vectored_response` / `write_vectored_request`):** Serializes only
  the status/request line and headers (plus `Content-Length: <body.len_bytes()>`) into a small
  reusable connection `head_scratch` `BytesMut` (typically 256-1024 bytes), pushes that `Piece` as
  slice `0` of `VectoredBuf`, and appends the caller's non-contiguous `PieceChain` slices (`1..=N`)
  directly behind it.
- **Chunked message (`write_vectored_chunks`):** Formats each non-empty `Piece`'s `<hex_len>\r\n`
  into a tiny stack/scratch prefix slab (`<= 18` bytes per chunk), interleaves
  `[prefix_piece, payload_piece, Piece::from_static(b"\r\n")]` into `VectoredBuf`, and appends
  `0\r\n` + validated trailers + `\r\n` on `complete()`. Payload `Piece` bytes are never copied.

#### 6.1.4 HTTP/1.1 Pipelining via `euhedral_graph::Sequencer` (`server/h1.rs`)

`TcpConnSource<H>` supports concurrent execution of pipelined HTTP/1.1 unary requests while
guaranteeing strict RFC 9112 in-order wire responses:

- **Configurable bound (`HttpServerConfig::max_h1_pipelined_requests`, default `16`):** Must be at
  least `1` (`0` is refused at startup with `HttpServerConfigError::ZeroMaxH1PipelinedRequests`).
  Setting it to `1` serializes pipelined requests one at a time.
- **Unordered pullable execution + `H1Pipeline` response ordering:** Eligible pipelined unary
  requests (`CommunicationMethod::SingleResponse` without `Transfer-Encoding: chunked`,
  `Expect: 100-continue`, or `Upgrade`) register a `Slot<H1SequencedOut>` in `H1Pipeline` (backed
  by `euhedral_graph::Sequencer<Arc<Ticket<H1SequencedOut>>>`) and emit into `TcpConnSource`'s
  `ReadyQueue` as unordered pullable `HttpFrame<H>`s. Workers may execute them in parallel in any
  order, and `Sequencer` delivers concluded `H1SequencedOut` items strictly in request arrival
  order for wire encoding.
- **RFC 9112 pipelining barriers (`DeferredH1Barrier`):** Parsing pauses and holds a
  `DeferredH1Barrier` whenever a request carries `Connection: close`, `Upgrade`,
  `Expect: 100-continue`, chunked or streaming framing (`ClientStream`/`ServerStream`/`Bidi`),
  `AttachSubgraph`, or a parse error, waiting until all preceding pipelined responses drain cleanly
  out of `H1Pipeline` before starting the barrier request or trailing error reply.

#### 6.1.5 Caller-Chosen Server Error Replies (`ErrorReplyFormatter`)

Whenever the server itself generates an error response (before or instead of a handler response), it
consults a caller-configured `ErrorReplyFormatter` on `ServerConfig`:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ServerErrorOrigin {
    Parse(ParseError),        // 400, 411, 413, 414, 431, 505
    ReadTimeout,              // 408
    MisdirectedAuthority,     // 421 (TLS SNI / certificate authority mismatch on H2/H3)
    UnsupportedMethodOrProto, // 501, 505
    ServiceUnavailable,       // 503 (for example, caller overload admission refusal)
    HandlerFailed,            // 500 (Frame::execute returned FrameError::Failed or panicked)
    ResponderDropped,         // 500 (terminal Responder dropped without answering)
}

pub struct ErrorReplyContext<'a> {
    pub status: u16,
    pub origin: ServerErrorOrigin,
    pub version: Version,
    /// Present whenever request headers were validly parsed prior to the error (e.g., 413, 421, 500).
    pub request_head: Option<&'a RequestHead>,
}

pub struct ErrorReply {
    pub status: u16,          // defaults to `ctx.status`; clamped to 400..=599
    pub headers: Headers,     // e.g., `Content-Type: application/json`, custom correlation headers
    pub body: PieceChain,     // caller's non-contiguous or static error payload
}

pub trait ErrorReplyFormatter: Send + Sync + 'static {
    fn format_error(&self, ctx: &ErrorReplyContext<'_>) -> ErrorReply;
}
```

- **Default formatter (`DefaultErrorFormatter`):** Emits empty body and status line only, matching
  minimal wire behavior when no custom formatter is configured.
- **Structural invariants enforced on caller `ErrorReply`:**
  1. **Panic and invalid-output containment (`ES-9`):** `ErrorReplyFormatter::format_error` executes
     inside `std::panic::catch_unwind(AssertUnwindSafe(...))` (`#[cold] #[inline(never)]`). If the
     caller's formatter panics, returns `status` outside `400..=599`, or includes any invalid or
     forbidden framing/connection header (`content-length`, `transfer-encoding`, `connection`,
     `keep-alive`, `proxy-connection`, `upgrade`, `te`, pseudo-headers, or CR/LF bytes), the server
     falls back cleanly to a minimal status-only reply of `ctx.status` and increments
     `Counters::error_format_fallbacks` (never aborting the connection shard or emitting invalid
     HTTP/1.1, HTTP/2, or HTTP/3 headers).
  2. **HEAD body suppression:** Because `status` is always in `400..=599`, whenever
     `ctx.request_head` had `Method::Head`, the encoder records `Content-Length: <body.len_bytes()>`
     and omits the body bytes automatically.
  3. On HTTP/1.1 framing errors (`Parse`, `ReadTimeout`), the server always forces
     `Connection: close` and transitions to bounded `linger`, regardless of what `request_head` asked.
  4. The exact same `ErrorReplyFormatter` formats server-generated 4xx/5xx replies on **HTTP/2** and
     **HTTP/3** (`HEADERS` + `DATA` with `END_STREAM`), giving uniform error bodies across all three
     HTTP versions.

### 6.2 HTTP/2 Engine (`proto::h2`, RFC 9113 + RFC 7541 HPACK)

#### 6.2.1 Binary Framing and Connection Preface

- Server requires exact 24-byte `PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n` client preface followed
  immediately by a `SETTINGS` frame (`stream_id == 0`, no `ACK`); any mismatch sends `GOAWAY(PROTOCOL_ERROR)` and closes. Supports both TLS ALPN `h2` and cleartext `h2c` prior-knowledge when enabled in `ServerConfig` / `ClientConfig`.
- Client always sends `SETTINGS_ENABLE_PUSH = 0` in its opening `SETTINGS` frame and refuses any
  `PUSH_PROMISE` frame from the server with `GOAWAY(PROTOCOL_ERROR)`. Server similarly refuses any
  `PUSH_PROMISE` from the client with `GOAWAY(PROTOCOL_ERROR)`.
- 9-byte frame header parser enforces `length <= local_max_frame_size` (`16,384..=16,777,215`,
  RFC 9113 section 4.2 -> `FRAME_SIZE_ERROR`), stream-ID parity (client odd, server even), and
  stream state transitions (`Idle`, `Open`, `HalfClosedLocal`, `HalfClosedRemote`, `Closed`).
- `CONTINUATION` frames are accepted **only** immediately following an incomplete `HEADERS` block on
  the exact same `stream_id` with no interleaved frames of any type (even `PING` or `SETTINGS` ->
  `PROTOCOL_ERROR`), bounded by `H2Config::max_continuation_frames` (default 16) and
  `Limits::max_header_bytes`.

#### 6.2.2 HPACK Encoder and Decoder (`proto::h2::hpack`)

- **Static table:** 61-entry compile-time lookup table indexed by `1..=61` and reverse-indexed via
  `KnownHeader` (`O(1)` lookup without hashing).
- **Dynamic table:** Ring buffer `VecDeque<HpackEntry>` (32-byte RFC 7541 overhead per entry)
  strictly bounded by `min(peer_header_table_size, config.max_hpack_table_bytes)`. Dynamic table
  size updates (`0x20..=0x3f`) are valid only at the start of a header block and never above the
  negotiated `SETTINGS_HEADER_TABLE_SIZE` (`COMPRESSION_ERROR`).
- **Huffman codec:** Table-driven 256-symbol canonical Huffman encoder and fast state-table decoder
  that refuses padding longer than 7 bits, padding bits not all `1`s, EOS (`256`) decoded inside
  data, and variable-length integer overflow (`COMPRESSION_ERROR`).
- **Sensitive headers:** `Authorization`, `Proxy-Authorization`, `Cookie`, `Set-Cookie`, and any
  `HeaderField { sensitive: true }` are always encoded with HPACK *Literal Header Field Never
  Indexed* (`0x10` prefix) so intermediaries never cache secrets in dynamic tables.

#### 6.2.3 RFC 9113 Header Validation, Multiplexing, Signed Send Windows, and Flood Defenses

- **Strict RFC 9113 section 8 validation:**
  - Uppercase ASCII bytes in header names -> `PROTOCOL_ERROR`.
  - Pseudo-headers (`:method`, `:scheme`, `:authority`, `:path` on requests; `:status` on responses)
    must appear before all regular headers, appear at most once each, be non-empty (`:path` non-empty
    except `OPTIONS *` or `CONNECT`), and include no unknown pseudo-header.
  - Connection-specific headers (`connection`, `keep-alive`, `proxy-connection`, `transfer-encoding`,
    `upgrade`, and `te` with any value other than `"trailers"`) -> `PROTOCOL_ERROR`.
  - Declared `content-length` is tracked per stream; if `DATA` bytes received before `END_STREAM`
    exceed or fall short of `content-length`, the stream is reset (`PROTOCOL_ERROR`) and never
    delivered as complete.
- **Signed `i32` Stream Send Windows (`RFC 9113 section 6.9.2`):**
  - Each `H2Stream::send_window` is stored as a signed `i32` (while `conn_send_window` is `i32`
    initialized to `65_535`). When the peer sends a new `SETTINGS_INITIAL_WINDOW_SIZE` (`<= 2^31 - 1`,
    else `FLOW_CONTROL_ERROR`), every open or `HalfClosedRemote` stream adjusts its `send_window` by
    `delta = (new_initial as i64) - (old_initial as i64)`: if `send_window as i64 + delta > i32::MAX as i64`,
    the connection fails with `FLOW_CONTROL_ERROR`; if `send_window` becomes `<= 0` (including
    negative values after a window reduction), the stream unlinks from the writable ring until peer
    `WINDOW_UPDATE` brings `send_window > 0`.
- **Zero-Allocation Stream Multiplexing (`Slab<H2Stream>` + `U32SlotMap` + `ListHead`):**
  - Active streams live in `Slab<H2Stream>` capped by `max_concurrent_streams`, indexed in O(1) by
    `euhedral_data_structures::collections::U32SlotMap` -- a reusable fixed-capacity open-addressing
    `u32 -> usize` (`stream_id -> slab_key`) table pre-sized to
    `(2 * max_concurrent_streams).checked_next_power_of_two()` hashing keys via
    `euhedral_hashing::hasher_api::mix32` with bitmask indexing (`hash & mask`) and
    **backward-shift deletion** (zero tombstones, preventing probe-chain degradation across
    millions of streams on long-lived connections).
  - Streams with outbound `HEADERS`/`DATA`/trailers queued and `send_window > 0` sit in an
    intrusive `ListHead` round-robin ring (`ListLink` inside `H2Stream`). Each write pass pops the
    front stream, frames up to `min(peer_max_frame_size, conn_send_window as u32,
    stream_send_window as u32, config.fair_quantum_bytes)` (`H2Config::fair_quantum_bytes`, default
    `16_384`) into `VectoredBuf`, and re-appends the stream to the tail if more bytes remain --
    guaranteeing fair bandwidth sharing with **zero allocations**.
- **Caller-Configured Control-Frame Flood Budgets (`H2FloodConfig`):**
  - Rapid-reset (`HEADERS` immediately followed by `RST_STREAM`), `PING` flood, `SETTINGS` flood,
    empty `DATA` frame flood, and `PRIORITY` flood are tracked via sliding-credit counters configured
    in `H2Config` (refusing abusive peers with `GOAWAY(ENHANCE_YOUR_CALM)` and closing the socket).

### 6.3 HTTP/3 + QUIC Engine (`proto::h3`, RFC 9114 + RFC 9204 QPACK + `quinn-proto`)

#### 6.3.1 `QuicEndpointSource` Sans-IO Event Loop, Endpoint Events, and `IndexedHeap` Timers

`QuicEndpointSource` is a `LatticeSource` wrapping `quinn_proto::Endpoint`,
`conns: Vec<Option<QuicConn>>` (indexed directly by `quinn_proto::ConnectionHandle(usize)` `.0`,
never by an independent `Slab` whose indices diverge from `Endpoint`'s internal slab on out-of-order
close), and an endpoint-local `IndexedHeap<Instant>`:

1. **UDP Ingress (`recv_udp_frame_with`):** Splits GRO-coalesced datagram trains by `gro_stride` and
   feeds each datagram with `(now, peer, local_ip, ecn, BytesMut, &mut response_buf)` to
   `endpoint.handle(...)`.
   - Whenever `endpoint.handle(...)`, `endpoint.accept(...)`, `endpoint.refuse(...)`, or
     `endpoint.retry(...)` populates `response_buf` with an outbound stateless reset, retry, or
     version-negotiation `Transmit`, `QuicEndpointSource` immediately queues that `Transmit` via
     `AsyncIo::send_udp_frame_with`.
   - `DatagramEvent::ConnectionEvent(handle, event)` routes directly to `conns[handle.0].as_mut()` ->
     `conn.handle_event(event)`.
   - `DatagramEvent::NewConnection(incoming)` checks `active_conns < max_connections` and
     `StopPolicy`: calls `endpoint.accept(incoming, now, &mut response_buf, server_cfg)` and stores
     `conns[handle.0] = Some(quic_conn)` when open, or calls `endpoint.refuse(incoming, &mut response_buf)`
     / `endpoint.retry(...)` per `QuicServerConfig::retry_token_policy`.
2. **Bidirectional `EndpointEvent` + Connection Poll Loop:** For each touched `handle`:
   - **Endpoint event pump (mandatory for handle reclamation and CID rotation):** Drains
     `while let Some(ep_ev) = conn.poll_endpoint_events()`, passes `(handle, ep_ev)` to
     `endpoint.handle_event(handle, ep_ev)`, and if `ep_ev.is_drained()` removes `conns[handle.0] =
     None` (reclaiming the slot in lockstep with `Endpoint`), or else feeds any returned
     `ConnectionEvent` back into `conn.handle_event(conn_ev)`.
   - **Transmit drain:** Drains `conn.poll_transmit(now, max_gso_datagrams, &mut tx_buf)` into
     `AsyncIo::send_udp_frame_with` with `UdpSendMeta { peer, local_ip, ecn, gso_stride }`.
   - **Protocol event drain:** Polls `conn.poll()` for `Event::HandshakeDataReady`,
     `Event::Connected`, `Event::Stream(StreamEvent::Opened | Readable | Writable | Finished |
     Stopped)`, and `Event::ConnectionLost`.
   - **Zero-allocation multiplexed deadline heap (`IndexedHeap<Instant>`):** Because
     a `Wait::Until` park costs one parked frame per deadline, `QuicEndpointSource` never
     parks one per connection per packet. Instead, it updates `handle.0`'s deadline in
     an endpoint-local `IndexedHeap<Instant>` (`O(log N)` in-place `update`/`remove`, zero heap
     allocation) from `conn.poll_timeout()`, and re-arms at most **one** shared endpoint
     `Wait::Until` park only when the heap root (`peek_min`) moves earlier than the
     currently armed timer (or after the timer fires and invokes `conn.handle_timeout(now)` for all
     entries with `deadline <= now`).

#### 6.3.2 HTTP/3 Stream Framing, Critical Streams, GREASE, 0-RTT, and QPACK (`proto::h3`)

- **Unidirectional Critical & Unknown Streams (`RFC 9114 section 6.2`):**
  - On connection start, opens local HTTP/3 Control Stream (`0x00`, sending `SETTINGS` as its first
    frame) and QPACK Encoder (`0x02`) / Decoder (`0x03`) streams.
  - Tracks peer unidirectional stream types: a second Control, Encoder, or Decoder stream from the
    peer fails with `H3_STREAM_CREATION_ERROR` (`0x0103`); missing `SETTINGS` as the first
    control-stream frame fails with `H3_MISSING_SETTINGS` (`0x010a`); and **peer FIN or reset on any
    opened Control, QPACK Encoder, or QPACK Decoder stream immediately closes the connection with
    `H3_CLOSED_CRITICAL_STREAM` (`0x0104`)**.
  - Unknown unidirectional stream types (including RFC 9114 GREASE `0x1f * N + 0x21`) are ignored /
    aborted via `STOP_SENDING(H3_STREAM_CREATION_ERROR)` per RFC 9114 section 6.2.3 without closing
    the connection.
- **Frame & `SETTINGS` Validation (`RFC 9114 sections 7.2.4, 7.2.8`):**
  - `HEADERS` (`0x01`) -> QPACK decode -> strict RFC 9114 section 4.3 validation (lowercase names,
    pseudo-header rules, connection-header prohibitions, and `content-length` match).
  - `DATA` (`0x00`) -> zero-copy `Piece` slices read directly from `quinn-proto` `Chunks` (`read(true)`)
    within stream demand credit.
  - HTTP/2 reserved frame types (`0x02` `PRIORITY`, `0x06` `PING`, `0x08` `WINDOW_UPDATE`, `0x09`
    `CONTINUATION`, plus `0x05` `PUSH_PROMISE` from a client) or `DATA` before `HEADERS` / after
    trailers fail immediately with `H3_FRAME_UNEXPECTED` (`0x0105`). Unknown/GREASE frame types skip
    `frame_len` bytes cleanly without error.
  - Unknown/GREASE `SETTINGS` identifiers are ignored, while HTTP/2 forbidden setting identifiers
    (`0x00`, `0x02`, `0x03`, `0x04`, `0x05`) or duplicate setting identifiers fail immediately with
    `H3_SETTINGS_ERROR` (`0x0109`).
- **HTTP/3 `GOAWAY` Semantics (`>=`):** On HTTP/3 `GOAWAY(id)`, `id` denotes the first
  client-initiated bidirectional stream ID not processed by the server (`RFC 9114 section 5.2`);
  therefore all streams with `stream_id >= id` are rejected with `H3_REQUEST_REJECTED` (`0x010b`)
  and reported as `guaranteed_unprocessed = true` to the client's `RetryPolicy`.
- **0-RTT Early Data Policy:** Disabled by default (`enable_0rtt: false`). When explicitly enabled in
  `TlsClientConfig` / `TlsServerConfig`, client 0-RTT is restricted structurally to safe idempotent
  methods (`GET`, `HEAD`, `OPTIONS`) with `CallOptions::allow_0rtt == true`, server requests carry
  `RequestHead::is_early_data()`, and `425 Too Early` feeds into `RetryPolicy`.
- **QPACK (`proto::h3::qpack`):**
  - 99-entry RFC 9204 Appendix A static table (`O(1)` index by `KnownHeader` + common value).
  - Configurable dynamic table (`H3Config::qpack_max_table_capacity` and `qpack_blocked_streams`).
    Defaults to `0` (static table + Huffman literals, zero cross-stream head-of-line blocking, zero
    dynamic state per connection); when configured `> 0`, bounds blocked streams via `ListHead` and
    enforces `QPACK_DECOMPRESSION_FAILED` / `QPACK_ENCODER_STREAM_ERROR` on invalid references.

#### 6.3.3 `Alt-Svc` Discovery Hook (No Silent Upgrade Policy)

- **Server:** `ServerConfig::alt_svc: Option<HeaderValue>` optionally appends `Alt-Svc` (for example
  `h3=":443"; ma=86400`) to HTTP/1.1 and HTTP/2 responses.
- **Client:** Parses `Alt-Svc` into typed `AltSvcRecord { alpn, host, port, max_age, persist }` and
  passes it to an optional caller `AltSvcPolicy` hook (`Ignore` by default -- RustEE never silently
  switches protocols or ports behind the caller's back).

---

## 7. Full Streaming Client Capabilities (`client::*`)

### 7.1 Keep-Alive and Multiplexed Connection Pool (`ConnectionPool`)

`EuhedralHttpClient` manages persistent connections across HTTP/1.1, HTTP/2, and HTTP/3 with zero
hardcoded limits (`PoolConfig` validated at construction):

```rust
pub struct PoolConfig {
    /// Maximum idle HTTP/1.1 / HTTP/2 / HTTP/3 connections retained per origin. `0` disables idle pooling.
    pub max_idle_per_origin: usize,
    /// Global cap on idle connections across all origins (`LRU` eviction on overflow).
    pub max_total_idle: usize,
    /// Maximum total (active + connecting + idle) connections per origin (`0` refuses all).
    pub max_connections_per_origin: usize,
    /// Global cap on total (active + connecting + idle) connections across all origins (`0` refuses all),
    /// preventing file-descriptor exhaustion when calling many distinct origins concurrently.
    pub max_total_connections: usize,
    /// Maximum concurrent streams per active HTTP/2 connection (clamped to peer SETTINGS).
    pub max_h2_streams_per_conn: u32,
    /// Maximum concurrent streams per active HTTP/3 connection (clamped to QUIC peer stream credits).
    pub max_h3_streams_per_conn: u32,
    /// Idle eviction timeout armed as a work-pool deadline wait. `None` keeps idle sockets until peer closes or LRU evicts.
    pub idle_timeout: Option<Duration>,
    /// Optional maximum age of any pooled connection before graceful retirement (`GOAWAY` / close).
    pub max_connection_age: Option<Duration>,
    /// Maximum queued call waiters per origin when `max_connections_per_origin` is saturated (`0` refuses at once).
    pub max_pending_acquires_per_origin: usize,
}
```

Pool safety and selection rules:

1. **Origin Isolation (`PoolKey`):** Keyed by `(Scheme, Host, u16 port, TlsProfileId, AlpnPreference)`.
   HTTP/2 and HTTP/3 connection reuse across authorities **never** coalesces two hostnames onto one
   connection unless they have the exact same `(Scheme, Host, Port, TlsProfileId)` (eliminating
   cross-origin TLS coalescing bugs by construction).
2. **Multiplexed vs Exclusive Checkout (`CleanH1Conn` Typestate):**
   - **HTTP/2 & HTTP/3:** Active connections stay in the origin's `IndexedHeap` ordered by active
     stream count. A new call acquires a stream slot in O(log K) on the least-loaded healthy
     connection with `active_streams < min(config_cap, peer_max_streams)`.
   - **HTTP/1.1 (`CleanH1Conn` move-only typestate):** Checked out as an exclusive `H1ActiveConn`
     lease (`1` in-flight request at a time -- client never pipelines unsafe requests).
     `ConnectionPool::release_h1(&mut self, conn: CleanH1Conn)` accepts **only** the move-only
     `CleanH1Conn` token, whose sole private constructor `H1ActiveConn::into_clean_idle(self) ->
     Result<CleanH1Conn, DirtyH1Close>` consumes `H1ActiveConn` and succeeds **if and only if**: (a)
     request body finished cleanly, (b) response framing reached exact completion (`Content-Length`
     bytes == 0 remaining or `0\r\n\r\n` chunk end), (c) `response.keep_alive()` is true, and (d)
     zero unexpected trailing bytes arrived in `ReadBuf`. Any early drop, error, cancel,
     read-to-close, or short/long body consumes `H1ActiveConn` without producing a `CleanH1Conn`
     and closes the socket (emitting `close_notify` when clean TLS), making accidental pooling of a
     tainted HTTP/1.1 connection a **compile error**.
3. **Stale Idle Connection Race:** Before dispatching on a leased idle H1 connection, `ConnState`
   checks whether its idle watch `recv` observed `EOF`/`Err` (stale server close); if so, it evicts
   that socket and immediately tries the next idle socket or opens a fresh connection without
   consuming a caller retry attempt (because `bytes_committed_to_wire == false`).

### 7.2 Incremental Body Pieces, Chunked, and Read-to-Close Responses

- **Never whole-body buffered:** Even on `unary(...)`, `ResponseParser` / H2 / H3 delivers `Piece`s
  into a `PieceChain` incrementally; on `server_stream(...)` and `bidi_stream(...)`, each incoming
  `DATA` frame or decoded chunk / `recv` slice is handed to `ClientResponseHandler` (or pushed from
  `ClientResponseSource` within `request(demand)`) immediately as it arrives.
- **Read-to-close responses:** Controlled by `CallOptions::allow_read_to_close: bool` (default
  `true` for HTTP/1.0 and HTTP/1.1 responses carrying `Connection: close` with neither
  `Content-Length` nor `Transfer-Encoding`). Over TLS, read-to-close requires a cryptographic TLS
  `close_notify` alert before TCP EOF unless `CallOptions::allow_unauthenticated_eof` is explicitly
  set (`false` by default, preventing TLS truncation attacks). Read-to-close sockets consume
  `H1ActiveConn` directly on EOF and can never construct `CleanH1Conn`.

### 7.3 Range Requests (`RangeSpec`, `ContentRange`, `RangeOutcome`)

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteRange {
    /// `bytes=start-end` (inclusive; validated `start <= end` at construction).
    Inclusive { start: u64, end: u64 },
    /// `bytes=start-`
    From { start: u64 },
    /// `bytes=-suffix_len` (`suffix_len > 0`)
    Suffix { len: NonZeroU64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContentRange {
    /// `bytes start-end/complete_length` (or `None` when `/ *`).
    Bytes { start: u64, end: u64, complete_length: Option<u64> },
    /// `bytes */complete_length` (valid on 416 Range Not Satisfiable).
    Unsatisfied { complete_length: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeFallbackPolicy {
    /// Deliver the `200 OK` full representation incrementally, marking `RangeOutcome::IgnoredFullBody`.
    AcceptFullBody,
    /// Immediately cancel/reset the stream upon seeing `200 OK` without buffering or reading the
    /// unwanted full body, returning `Err(NetError::RangeIgnoredByServer)`.
    AbortOnFullBody,
}
```

Range structural enforcement:

1. Outbound `RequestHead::with_range(ByteRange)` formats exact `Range: bytes=...` syntax.
2. When `CallOptions::range` is set and response headers arrive:
   - **`206 Partial Content`:** Requires a valid `Content-Range: bytes start-end/...` header
     (`start <= end`; if `complete_length` is `Some(total)`, enforces `end < total`; if
     `Content-Length` is present, enforces `content_length == end - start + 1` without overflow).
     Any mismatch fails immediately with `NetError::InvalidContentRange` and closes/resets.
   - **`200 OK` (server ignored `Range`):** Enforces `CallOptions::range_fallback`: either delivers
     `RangeOutcome::IgnoredFullBody` incrementally or cancels/resets the stream before reading body
     frames (`AbortOnFullBody`).
   - **`416 Range Not Satisfiable`:** Parses optional `Content-Range: bytes */total` and surfaces
     `RangeOutcome::Unsatisfiable { complete_length }`.
3. **Short or Long `Content-Length` on Kept Connections:**
   - **Short body (EOF before `remaining == 0`):** Fails the call with
     `NetError::TruncatedBody { expected, received }` and drops `H1ActiveConn` (closing the socket).
   - **Long body (extra bytes in `ReadBuf` after `remaining == 0` on a non-pipelined client socket):**
     `H1ActiveConn::into_clean_idle` refuses `CleanH1Conn` construction (`DirtyH1Close`) and closes
     the socket after delivering the exact `expected` bytes (or fails with
     `NetError::FramingOverrun` if `strict_framing_overrun` is enabled), structurally preventing
     trailing garbage bytes from ever being parsed as the status line of a subsequent pooled call.

### 7.4 Redirects and Cross-Origin Credential Stripping (`RedirectConfig`)

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CredentialStripRule {
    /// Strip credentials whenever `(scheme, host_ascii_lowercase, effective_port)` differs OR on any
    /// `https` -> `http` scheme downgrade (default).
    CrossOriginOrSchemeDowngrade,
    /// Strip credentials on every redirect, even same-origin.
    AlwaysStrip,
    /// Strip credentials on any `https` -> `http` downgrade or whenever exact ASCII-lowercase host
    /// equality fails (`!prev.host.eq_ignore_ascii_case(&next.host)`, no trailing-dot normalization,
    /// zero Public Suffix List dependency), preserving credentials across port changes on the exact
    /// same host only when explicitly opted in.
    SameHostPreservePortChange,
}

pub struct RedirectConfig {
    /// Maximum redirect hops (`0` disables automatic redirect following and delivers 3xx as-is).
    pub max_redirects: usize,
    /// Default `false`: refuses TLS-to-cleartext (`https` -> `http`) downgrade redirects with
    /// `NetError::HttpsToHttpRedirectRefused`.
    pub allow_https_to_http: bool,
    pub credential_rule: CredentialStripRule,
    /// Additional caller header names stripped alongside `Authorization`, `Cookie`, and `Proxy-Authorization`.
    pub extra_sensitive_headers: Vec<HeaderName>,
}
```

Redirect rules:

- Only `301`, `302`, `303`, `307`, and `308` with a valid `Location` URI (resolved against the
  current request URI per RFC 3986 section 5.2) are eligible when `max_redirects > 0`.
- **Scheme-downgrade guard:** If `prev.scheme == Https && next.scheme == Http` and
  `!config.allow_https_to_http`, `RedirectSanitizer::next_request` immediately refuses the redirect
  with `Err(NetError::HttpsToHttpRedirectRefused)` before opening any cleartext connection.
- **Method & body transition (`RFC 9110 section 15.4`):**
  - `303 See Other` preserves `Method::Head` when the request method was `HEAD` (RFC 9110 section
    15.4.4) and rewrites all other methods to `Method::Get`, dropping any request body and stripping
    `Content-Length`, `Content-Type`, `Content-Encoding`, `Content-Language`, `Content-Location`,
    `Transfer-Encoding`, and `Digest`.
  - `301` and `302` rewrite `Method::Post` to `Method::Get` (dropping body and representation
    headers) while preserving `GET` and `HEAD`.
  - `307` and `308` preserve method and body: for `SingleResponse` / `ServerStream`, the retained
    `PieceChain` replays in O(1) (`Clone` of `Piece`s, zero byte copy); for `ClientStream` / `Bidi`
    where chunks already streamed out without a replay buffer, redirect following stops and returns
    `Err(NetError::RedirectRequiresReplay { status, location })` (or delivers the `307`/`308` head
    if configured).
- **Structural Credential Sanitizer (`RedirectSanitizer::next_request`):** Sole private constructor
  of redirected `RequestHead`s. Always rewrites `Host` / `:authority` to `next_origin`, and computes
  `must_strip` by dispatching **all three** `CredentialStripRule` variants:
  - `CredentialStripRule::AlwaysStrip => true`,
  - `CredentialStripRule::CrossOriginOrSchemeDowngrade => prev_origin != next_origin || is_https_to_http`,
  - `CredentialStripRule::SameHostPreservePortChange => is_https_to_http || !prev.host.eq_ignore_ascii_case(&next.host)`.
  Whenever `must_strip` is `true`, it unconditionally removes `Authorization`, `Cookie`,
  `Proxy-Authorization`, every `HeaderField` marked `sensitive: true`, and every header in
  `extra_sensitive_headers`.

### 7.5 Caller-Supplied Refusal and Retry Policy Hook (`RetryPolicy`)

RustEE implements **zero** built-in retry schedules, status lists, or retry counts. Instead,
`EuhedralHttpClient<P>` parses wire signals (including RFC 9110 `Retry-After`) and hands complete
factual context to the caller's `P: RetryPolicy`:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetryAfter {
    /// `Retry-After: 120` (delta-seconds).
    Delay(Duration),
    /// `Retry-After: Wed, 21 Oct 2026 07:28:00 GMT` (IMF-fixdate parsed to Unix epoch seconds).
    HttpDate { unix_seconds: u64 },
}

pub enum RetryTrigger<'a> {
    /// Server answered with an HTTP status (e.g., 429, 503, 401, 403, 408, 421, 425, 502, 504).
    Response {
        status: u16,
        retry_after: Option<RetryAfter>,
        headers: &'a Headers,
    },
    /// Transport / protocol failure before a final response head was accepted.
    Transport {
        stage: CallStage,
        /// `true` when guaranteed unprocessed by peer: DNS/connect failure, HTTP/2 `REFUSED_STREAM` or
        /// `GOAWAY` with `stream_id > last_peer_stream_id`, or HTTP/3 `H3_REQUEST_REJECTED` or
        /// `GOAWAY` with `stream_id >= first_unaccepted_bidi_stream_id`.
        guaranteed_unprocessed: bool,
        error: &'a NetError,
    },
}

pub struct RetryContext<'a> {
    pub attempt: u32,                // 1 for the initial attempt
    pub elapsed: Duration,
    pub remaining_deadline: Option<Duration>,
    pub method: &'a Method,
    pub is_idempotent_method: bool,
    pub body_replayable: bool,
    pub bytes_committed_to_wire: bool,
    pub trigger: RetryTrigger<'a>,
}

pub enum RetryDecision {
    /// Do not retry; deliver this response or error to the caller now.
    DoNotRetry,
    /// Drain/discard the refused attempt, wait `delay` as a `Wait::Until` park (`Duration::ZERO`
    /// retries immediately as a frame), optionally replace matching headers (for example, refreshing
    /// an expired `401`/`403` `Authorization` token), and dispatch the next attempt.
    Retry {
        delay: Duration,
        header_updates: Option<Headers>,
    },
}

pub trait RetryPolicy: Send + Sync + 'static {
    fn decide(&self, ctx: &RetryContext<'_>) -> RetryDecision;
}
```

- **`NoRetryPolicy` (default):** Always returns `RetryDecision::DoNotRetry`.
- **Header Replacement (No Duplicate Credentials):** When `header_updates: Some(updates)` is
  supplied, every `HeaderName` present in `updates` removes all prior fields of that `HeaderName` on
  the next attempt's `RequestHead` before inserting `updates` (preventing duplicate `Authorization`
  headers after a `401` refresh).
- **Structural Guard Against Non-Replayable Retries:** Even if a buggy caller `RetryPolicy` returns
  `RetryDecision::Retry` when `ctx.body_replayable == false` (an active `ClientStream`/`Bidi` that
  already consumed unbuffered chunks), the call state machine structurally refuses the retry and
  delivers `NetError::RetryNotReplayable`.
- **Bounded HTTP/1.1 Retry Drain (`CallOptions::max_retry_drain_bytes`, default `65_536`):** When
  retrying after an HTTP/1.1 error response (`429`/`503`/`401`), `H1ActiveConn` discards the unread
  response body to reuse the socket **only** if its remaining bounded length is
  `<= max_retry_drain_bytes`; otherwise `H1ActiveConn` drops (closing the socket immediately) and
  the retry runs on another pooled or fresh connection without stalling on a large error body.
- **Deadline Guard & Cancellable Backoff Timer:** If `ctx.remaining_deadline` is `Some(rem)` and
  `delay >= rem`, the call fails immediately with `NetError::DeadlineExceeded` without arming a
  doomed timer. Otherwise, a non-zero `delay` arms a `Wait::Until(now + delay)` park of `retry_frame` on the work pool and
  keeps the parked frame's cancel in the call's cancel slot; `CancelHandle::cancel()` finishes the call as
  `NetError::Canceled` at once, and the cancelled parked frame stays held until the earlier deadlines pass.

### 7.6 Cancellable Non-Blocking DNS Resolver (`dns::*`)

`std::net::ToSocketAddrs` and `libc::getaddrinfo` block OS threads and cannot be canceled in flight.
`euhedral-net::dns` provides a lattice-native, non-blocking, immediately cancellable resolver:

```rust
pub struct DnsResolverConfig {
    pub servers: Vec<SocketAddr>,
    pub query_timeout: Duration,
    pub max_attempts_per_server: u32,
    pub family_preference: IpFamilyPreference,
    pub edns_udp_payload_size: u16, // default `1232` (range `512..=4096`), avoiding IP fragmentation
    pub max_cname_hops: u8,         // default `8`
    pub cache_capacity: usize,      // `0` disables caching
    pub min_ttl: Duration,
    pub max_ttl: Duration,
}

pub trait DnsResolver: Send + Sync + 'static {
    /// Resolves `host` without blocking, invoking `then` once with the resolved IP addresses or
    /// `DnsError`, and returning a `DnsCancelHandle` that cancels the in-flight lookup at once.
    fn resolve(
        &self,
        host: &str,
        port: u16,
        cancel: &Arc<AtomicBool>,
        deadline: Option<Instant>,
        then: DnsContinuation,
    ) -> Result<DnsCancelHandle, Refused<DnsContinuation>>;
}
```

Built-in `AsyncDnsResolver` architecture (`src/dns.rs` + `src/dns/async_resolver.rs`):

- **Native `Station` delivery (zero `QueueIngestSink`):** `AsyncDnsResolver::start(lattice, io,
  clock, config)` attaches `DnsActor` (`Station<DnsActor>`) directly to `ControlPlaneLattice`.
  Query completion continuation frames and `stop` waiter frames are emitted straight into
  `Station`'s `ReadyQueue` (`pull()` directly for unordered frames, `request()` via
  `DownstreamSlot::fast_receiver()` for both ordered and unordered frames), and `Station::finish()`
  drains all already-emitted frames before detaching when stopped or when the last handle drops.

1. **Fast Paths & Safe Config Reload (`ES-7`, `#![forbid(unsafe_code)]`):**
   - IPv4 (`127.0.0.1`) and bracketed/plain IPv6 (`[::1]`) literals parse synchronously in O(1) with
     zero network traffic.
   - Static hosts table (`/etc/hosts` on Unix, `%SystemRoot%\System32\drivers\etc\hosts` on Windows,
     or caller-supplied map) and `DnsResolverConfig` live in an `Arc<DnsConfigSnapshot>` inside the
     resolver's single-writer `SourceCell`. Live reload (`AsyncDnsResolver::reload_config`) pushes
     `ControlEvent::ReloadDns(Arc<DnsConfigSnapshot>)` via the resolver's `ControlInbox` -- zero
     locks, zero `unsafe`, and zero `AtomicPtr` UAF hazard.
   - Optional caller-sized `DnsCache` (`cache_capacity == 0` disables caching; positive capacity
     stores bounded entries clamped to `[min_ttl, max_ttl]`).
2. **RFC 1035 + RFC 6891 EDNS0 Sans-IO Codec (`#![forbid(unsafe_code)]`):**
   - Encodes `A` (`1`) and `AAAA` (`28`) queries with randomized 16-bit `txid` and EDNS0 `OPT`
     record advertising `config.edns_udp_payload_size` (`1232` default).
   - Strict response parser verifies packet length `>= 12`, `QR == 1`, `txid == expected_txid`,
     `QDCOUNT == 1` with exact case-insensitive question name/type/class match, and decodes `A`,
     `AAAA`, and `CNAME` (`5`) records up to `config.max_cname_hops` (`8` default).
   - **Monotonically decreasing compression-pointer loop & length defense:** Checking
     `ptr_offset < current_cursor_offset` alone is insufficient because reading a label advances
     `current_cursor_offset` forward (which would allow a cycle like `19 -> 14 -> label(5) -> 19`).
     Therefore `dns::decode_name` tracks `min_visited_offset: usize` (initialized to the name's
     starting offset) and enforces on every `0xC0` pointer jump: (a) `12 <= ptr_offset && ptr_offset
     < min_visited_offset`, setting `min_visited_offset = ptr_offset` on each jump (strictly
     monotonically decreasing toward byte 12), (b) `jumps <= 16`, and (c) total decoded wire name
     length `<= 255` octets (`<= 63` octets per label) -- failing immediately with
     `DnsError::MalformedPacket`.
3. **UDP Source Verification, TCP Fallback, and Instant Cancellation:**
   - Binds a fresh ephemeral non-blocking UDP socket per query via `AsyncIo::udp_socket_bind`
     matching the target nameserver's address family (`0.0.0.0:0` for IPv4, `[::]:0` with
     `dual_stack: false` for IPv6, giving OS source-port randomization alongside the 16-bit `txid`)
     and issues `send_udp_frame_with` + `recv_udp_frame_with` bounded by `config.query_timeout`.
   - **UDP peer verification:** On `recv_udp_frame_with`, discards any datagram where
     `meta.peer != expected_server_addr` and re-arms `recv_udp_frame_with` until `query_timeout`,
     rejecting off-path unsolicited datagrams.
   - If a verified response sets `TC == 1` (truncated), seamlessly opens a TCP connection via
     `AsyncIo::connect_frame_with` to `expected_server_addr`, writes the 2-byte big-endian length
     prefix + query, and reads the full response.
   - **Cancellation:** `DnsCancelHandle::cancel()` sets `cancel`, calls `io.cancel(active_op_id)` on
     every active `A`/`AAAA` UDP or TCP operation, and cancels any pending deadline wait, closing
     ephemeral sockets and delivering `DnsError::Canceled` on the very next `AsyncIo` reap.

---

## 8. Server Graceful Stop and Active-Stream Drain State Machine

`ServerConfig::stop_policy` (overridable per call via `ServerHandle::stop_with(policy, stopped)`)
eliminates ambiguous shutdown hangs across HTTP/1.1, HTTP/2, and HTTP/3:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StopPolicy {
    /// How long active requests and streams may run after `stop` before being forcibly canceled.
    /// `None` waits indefinitely for active streams to end on their own; `Some(Duration::ZERO)`
    /// cancels immediately (`stop_now`).
    pub drain_limit: Option<Duration>,
    /// Grace interval between initial max-ID `GOAWAY` and final accepted-boundary `GOAWAY` on both
    /// HTTP/2 and HTTP/3 so client requests already in flight on the wire are not raced.
    pub goaway_rtt_grace: Duration,
    /// Socket close-linger cap while stopping (bounds half-close read discard on HTTP/1.1).
    pub stop_linger_limit: Duration,
    /// Whether `stop` immediately sets `draining` and fires `on_drain` on active streams.
    pub signal_active_streams: bool,
}
```

Deterministic four-phase shutdown cascade (`ES-6`, idempotent):

1. **Phase 1 -- Stop Intake:**
   - Listener cancels its in-flight `accept_with` (`OpId`) and closes the listening TCP socket once
     that `OpId` reaps; QUIC endpoint stops accepting new `Incoming` handshakes (`endpoint.refuse`,
     transmitting the refusal packet).
   - Idle HTTP/1.1 connections (and connections still awaiting headers or `100 Continue` bodies)
     close immediately (emitting TLS `close_notify` when applicable).
2. **Phase 2 -- Two-Phase Protocol Drain Announcement & Stream Drain Signal:**
   - **HTTP/1.1:** Active requests/streams mark their pending/ongoing response `Connection: close`.
   - **HTTP/2:** Sends initial `GOAWAY(last_stream_id = 0x7fff_ffff, NO_ERROR)` + `PING`; when the
     `PING` `ACK` arrives or `goaway_rtt_grace` expires on the connection's `Clock`-driven
     `Timeouts`, sends final `GOAWAY(last_accepted_stream_id, NO_ERROR)` and refuses any stream
     with `stream_id > last_accepted_stream_id` via `RST_STREAM(REFUSED_STREAM)`
     (`guaranteed_unprocessed = true`).
   - **HTTP/3:** Sends initial `GOAWAY(max_permitted_bidi_stream_id)` on the H3 Control Stream;
     when `goaway_rtt_grace` expires on the endpoint's `Clock`-driven `Timeouts`, sends final
     `GOAWAY(first_unaccepted_bidi_stream_id)` and rejects every stream with
     `stream_id >= first_unaccepted_bidi_stream_id` (RFC 9114 section 5.2 inclusive `>=` boundary)
     via `H3_REQUEST_REJECTED` (`0x010b`, `guaranteed_unprocessed = true`).
   - **Active Streams:** When `signal_active_streams` is `true`, sets `stream.draining` via
     `DrainHandle::trigger_drain()` and emits every registered `on_drain` `FrameBox` once into the
     owning source's `ReadyQueue`, letting long-lived `ServerStream`, `ClientStream`, and `Bidi`
     handlers flush a clean end-of-stream.
3. **Phase 3 -- Bounded Drain Timer & Escalation (`drain_limit`):**
   - If `drain_limit` is `Some(d)`, arms one deadline timer for `now + d` in each active source's
     `Timeouts` (driven by the server's `Clock`).
   - If all connections and streams finish before `now + d`, the timer is canceled cleanly as the
     source completes.
   - If `d` expires (or `ServerHandle::stop_now(stopped)` was called), every remaining stream triggers
     `CancelHandle::cancel()` (`kill_switch` + `on_cancel` into `ReadyQueue`), emits
     `RST_STREAM(CANCEL)` / `quinn_proto::Connection::close(H3_NO_ERROR)` / TCP close, and cuts
     lingering sockets to `stop_linger_limit`.
4. **Phase 4 -- Zero-Pending Completion Barrier (`StopBarrier`):**
   - `StopBarrier` is a `ReadyQueue`-backed `LatticeSource` attached for the lifetime of the server.
     It emits every caller `stopped: FrameBox` waiter through its own `ReadyQueue` (`pull()` /
     `request()` via `fast_receiver()`, zero `QueueIngestSink`) **only** after every listener,
     TCP connection, and QUIC `AsyncIo` `OpId` has reaped, every server `LatticeSource` has drained
     and completed, and all server references to `H`, `AsyncIo`, and `ControlPlaneLattice` have
     dropped.

---

## 9. Hot-Path Inlining, Memory Layout, Zero-Allocation Proof, and Lock Policy

### 9.1 Cache-Line Memory Layouts and Thin Pointers

1. **8-Byte Thin Frame Pointers (`FrameBox` and `TypedFrame<HttpFrame<C>>`):**
   - As established in `euhedral-core::frames`, `FrameHead` (`FrameHeader` 32 bytes + `&'static FrameVTable` 8 bytes) occupies bytes `0..40` of the first 64-byte cache line, leaving bytes `40..64` (24 bytes) on the same cache line for the `#[repr(C)]` hot prefix of `HttpFrame<C>`:
     `HttpFrameHot` (`method: CommunicationMethod` `1` byte, `inbound_tag` `1` byte, `flags` `2`
     bytes, `consumed_bytes` `4` bytes, `stream_token: StreamToken` `8` bytes = `16` bytes) plus
     `context: C` (`8` bytes for `Arc<Service>` or thin handle), verified at compile time by
     `const { assert!(std::mem::offset_of!(HttpFrame<Arc<()>>, inbound) <= 24) }`. Thus routing,
     liveness check, vtable lookup, `CommunicationMethod` branch, `StreamToken` read, and handler
     pointer load hit **one 64-byte L1 cache line**.
   - Both `FrameBox` and `TypedFrame<HttpFrame<C>>` implement `CompactPointer`, occupying a single
     8-byte `PointerSlot` inside `PointerMpscQueue` / `ReadyQueue` / `KeySlot`.
2. **Cache-Line Padded Server and Client Counters (`ES-22`):**
   - `ServerCounters` and `ClientCounters` partition frequently incremented request/stream counters,
     connection/pool counters, protocol frame counters, and rare error/fallback counters onto
     separate `CachePadded<...>` (`#[repr(align(128))]`) lines so workers never suffer false sharing.

### 9.2 Inlining Strategy and Branch-Predictable Control Flow (`ES-14`, `ES-15`)

- **Monomorphized `#[inline]` Data Path:**
  - `HttpFrame<C>::execute`, `IoFrame::complete_io`, `Piece::slice`, `PieceChain::push`,
    `PieceChain::drain_into_vectored`, `ReadBuf::advance`, `KnownHeader::from_lowercase_bytes`,
    `H2FrameHeader::parse` (9-byte fixed load + shifts), and `VarInt::decode` carry `#[inline]`.
  - `EuhedralHttpServer<H>` and `EuhedralHttpClient<P>` / `ClientCall<R, P>` monomorphize
    `H: HttpService`, `R: ClientResponseHandler`, and `P: RetryPolicy` so steady-state frame
    execution, response piece delivery, and retry inspection avoid unnecessary `dyn` trait objects.
  - The only `dyn` boundaries remaining in the crate are: (a) `FrameBox`'s own static `FrameVTable`
    required by `ControlPlaneLattice`, and (b) cold/configuration hooks (`ServerCertVerifier`,
    `ErrorReplyFormatter` on 4xx/5xx error paths, and `DnsResolver` once per uncached hostname).
- **Out-of-Line Cold Error and Lifecycle Paths (`ES-14`, `ES-15`):**
  - Parse errors, `ErrorReplyFormatter` invocation (`catch_unwind`), `GOAWAY`/`RST_STREAM`
    generation, TLS alert handling, kTLS `KeyUpdate` graceful retirement, redirect sanitization, and
    retry timer arming are marked `#[cold] #[inline(never)]` so instruction-cache footprint on the
    `200 OK` / `DATA` hot loop stays minimal.
  - Power-of-two capacities (`FrameManager`, `BufferPool` slab chunks, `U32SlotMap` stream-ID hash
    table, HPACK/QPACK ring buffers) are derived once at construction (`ES-5`) so steady-state
    indexing uses bitmasks (`idx & mask`) with zero integer division or modulo instructions.

### 9.3 Steady-State Zero-Allocation Proof (`ES-16`)

After warm-up of a shard's bounded pools, an entire HTTP/1.1 keep-alive, HTTP/2 multiplexed, or
HTTP/3 QUIC request-response cycle allocates **zero** heap blocks:

| Steady-State Operation | How Allocation Is Eliminated |
|---|---|
| Socket `recv` / `recv_tls` / `recv_udp` completion | `AsyncIo::*_frame_with` takes a pooled `TypedFrame<IoStepFrame>` (`FrameManager`); `deliver: fn(FrameBox, RawOutcome) -> FrameBox` downcasts in place with zero `Box<dyn FnOnce>` and zero `Post::new` allocations. |
| Socket receive buffer | Carved from per-shard `BufferPool` (`BytesMut` slab blocks); filled slices freeze into `Piece`s and recycle to the pool when dropped. |
| Request/response header parsing (H1, H2 HPACK, H3 QPACK) | `KnownHeader` is a 1-byte enum; custom names and all values slice zero-copy into the receive `Piece` (or static HPACK/QPACK table `Piece::from_static`); `Vec<HeaderField>` lives inside the recycled `HttpFrame` and retains capacity across `clear()`. |
| Stream state & ID lookup (H2 / H3) | Allocated in pre-sized `Slab<H2Stream>` / `Slab<H3Stream>` (`O(1)` intrusive free list), indexed by pre-sized `U32SlotMap` (backward-shift deletion, zero alloc), and scheduled via intrusive `ListHead` / `ListLink`. |
| QUIC per-connection loss/idle timers | Multiplexed in one endpoint-local `IndexedHeap<Instant>` (`O(log N)` in-place `update`, zero heap allocations per packet) driving at most one shared `Wait::Until` park. |
| Work dispatch to lattice workers | `FrameManager::get()` recycles `TypedFrame<HttpFrame<C>>` via bounded lock-free `MpscQueue` and overwrites `*frame.header_mut()`; `kill_switch` `Arc<AtomicBool>` is reused across sequential streams whenever `load(Relaxed) == false`. |
| Response head + chunk/H2/H3 frame serialization | Encoded into reusable per-connection `head_scratch` `BytesMut`, pushed as slice `0` alongside caller `PieceChain` slices in inline `[OwnedSlice; 8]` `VectoredBuf`. |
| Outbound & credit queues from worker to shard | Caller commands use pre-allocated ring `MpscQueue::bounded(max_outbound_cmds)`; recycle credit wakeups use pooled `ControlInbox` (`MpscQueue::with_pool`) gated by per-stream `credit_queued: AtomicBool`. |

### 9.4 Lock Policy and `lock_scanner` Compliance

- **Zero hot-path locks:** Every library file in `euhedral-net/src/` and `euhedral-io/src/` is
  scanned by `euhedral-core/tests/lock_scanner.rs` and compiled against workspace `clippy.toml`
  disallowed types (`std::sync::Mutex`, `RwLock`, `Condvar`, `Barrier`, `mpsc`).
- **Cold-path synchronization (`#![forbid(unsafe_code)]`):**
  - Listener, QUIC endpoint, coordinator, stop-barrier, and per-connection TCP sources
    (`TcpConnSource<H>`, `ClientConnSource<P>`) attach via `ControlPlaneLattice::add_upstream`
    once at server/client startup or connection establishment (cold lifecycle boundary), while all
    per-request, per-stream, per-frame, and per-packet data paths take **zero** locks.
  - Live TLS certificate rotation (`ServerHandle::reload_tls`) and DNS config reload
    (`AsyncDnsResolver::reload_config`) enqueue immutable `Arc` snapshots via each source's
    non-refusable `ControlInbox` into its single-writer `SourceCell` (`ES-7`), requiring zero
    locks, zero `unsafe`, and zero `AtomicPtr` raw-pointer hazards.
  - If any cold lifecycle registry requires a `LifecycleMutex`, it is audited in
    `docs/euhedral-core/lock-free-hot-path-audit.md` with an explicit `LIFECYCLE(...)`
    reason tag, and debug builds abort immediately if ever entered inside a `HotScope`.

---

## 10. Complete Capability Coverage Matrix

| Capability Requirement | Owning Modules and Types | Verification Coverage |
|---|---|---|
| HTTP/1.1 server & client (keep-alive, `Sequencer`-ordered pipelining, `100 Continue`, HEAD, bounded `1xx` skip) | `proto::h1`, `parse`, `write`, `server::{conn, h1}`, `client::{conn, coordinator}` | Sans-IO split parser/writer unit tests + loopback H1 server/client + pipelining suite |
| HTTP/2 server & client (`h2` TLS ALPN + `h2c` prior knowledge, HPACK, `U32SlotMap` multiplexing, signed `i32` flow control, `GOAWAY`, `PING`, `RST_STREAM`) | `proto::h2::{mod, frame, hpack}`, `server::{conn, h2}`, `client::{conn, pool}` | RFC 7541 HPACK vectors, RFC 9113 framing/validation/flood/window unit tests, loopback multiplexed H2 suite |
| HTTP/3 server & client (QUIC over UDP via `quinn-proto`, RFC 9114 streams, critical-stream/GREASE/0-RTT rules, QPACK, two-phase `GOAWAY`, `Alt-Svc` hook) | `proto::h3::{mod, frame, qpack}`, `server::quic`, `client::{h3, pool}` | Sans-IO H3/QPACK unit tests, simulated UDP loss/reorder tests, loopback H3 server/client suite |
| Strict bidirectional HTTP/1.1 chunked transfer coding (bounded hex, overflow refusal, trailer policy, `allow_chunked_requests`, smuggling refusal, split reads) | `parse::ChunkedDecoder`, `Limits`, `TrailerPolicy`, `write::write_vectored_chunks` | 1-byte split equivalence tests, hex overflow/smuggling corpus, forbidden-trailer refusal tests |
| Caller-chosen server error replies (custom status/headers/content-type/pieces for 4xx/5xx across H1/H2/H3 with `catch_unwind` containment) | `error::{ErrorReplyFormatter, ErrorReplyContext, ErrorReply}` | Custom JSON/problem-details formatter tests across `400`/`408`/`411`/`413`/`414`/`421`/`431`/`500`/`505`, panicking/invalid formatter fallback test |
| Non-contiguous piece-based request & response bodies (zero flattening, `IoMemory` zero-copy bridge) | `piece::{Piece, PieceChain}`, `euhedral_io::{OwnedSlice, VectoredBuf, send_vectored_with}` | Multi-piece vectored send unit tests (`uring`, `positional`, `win::sim`) + pointer-identity zero-copy assertions |
| Graceful server stop vs active streams (two-stage `StopPolicy`, two-phase H2/H3 `GOAWAY`, `is_draining`/`on_drain`, `drain_limit` -> `kill_switch`/`on_cancel`, `StopBarrier`) | `server::{StopPolicy, HttpServerHandle, StopBarrier}`, `frame::ServerResponder` | Deterministic `StepClock` drain-before-deadline and deadline-escalation tests across H1, H2, and H3 |
| Streaming client connection pool (caller caps incl. `max_total_connections`, `CleanH1Conn` typestate, H2/H3 `IndexedHeap`, stale-socket eviction) | `client::pool::{ConnectionPool, PoolConfig, CleanH1Conn}` | Pool cap, LRU eviction, stale-EOF transparent reconnect, and H2/H3 concurrency tests |
| Client incremental body delivery, chunked & read-to-close responses | `client::{delivery, conn, h3}`, `client::ClientResponseSource`, `parse::ResponseParser` | Piece-arrival ordering gate test (asserting piece 1 arrives while server withholds piece 2), TLS `close_notify` vs premature EOF test |
| Client range requests (`206` + `Content-Range`, `200` ignored-range fallback, `416`, short/long `Content-Length`) | `message::{ByteRange, ContentRange}`, `client::range::RangeFallbackPolicy` | Valid/malformed `206` matrix, `200` `AcceptFullBody` vs `AbortOnFullBody` test, truncated/overlong body pool-eviction test |
| Client redirects with structural credential stripping across all 3 `CredentialStripRule` modes | `client::redirect::{RedirectConfig, CredentialStripRule, RedirectSanitizer}` | Same-origin, same-host port-change, cross-host, and `https`->`http` matrix + `303 HEAD` preservation + `307`/`308` body replay |
| Client refusal/retry policy hook (`429`, `503`, `401`/`403`, `425`, resets, `Retry-After`, header replacement, zero hardcoded schedules/caps) | `client::retry::{RetryPolicy, RetryContext, RetryTrigger}`, `message::RetryAfter` | Delta-seconds & HTTP-date `Retry-After` parser tests, `429`/`503`/`401` token-replacement retry test, `REFUSED_STREAM` vs committed-write test |
| Client in-flight request/stream cancel & cancellable non-blocking DNS | `client::CancelHandle`, `ClientStreamHandle`, `dns::{DnsResolver, AsyncDnsResolver}` | Instant cancel during DNS UDP wait, TCP `TC=1` fallback, connect, retry timer, and mid-stream body transfer |
| Java `Euhedral-Execution` gRPC architectural parity (`4` shapes, `LatticeSource`, `request(demand)`, `FrameManager`, `kill_switch`) | `frame::{CommunicationMethod, HttpFrame, StreamSourceHandle}`, `server`, `client` | All 4 shapes (`SingleResponse`, `ClientStream`, `ServerStream`, `Bidi`) exercised with backpressure and frame recycling assertions |
| Hardware/kernel TLS (Linux kTLS `SOL_TLS` `KtlsSock` + `TLS_GET_RECORD_TYPE` / `TLS_SET_RECORD_TYPE` + `aws-lc-rs` CPU crypto + UDP GSO/GRO + Windows fallback) | `euhedral_io::{KtlsSock, KtlsCipherInfo, recv_tls_with, send_tls_control_with, send_udp_with}`, `net::tls` | Linux kTLS `DrainingForKtls` cutover + `close_notify` + `NewSessionTicket`/`KeyUpdate`/`Alert` tests + forced `UserspaceOnly` parity on Linux & Windows |

---

## 11. Structural Safety Enforcement Table

Every safety, protocol, security, and concurrency invariant is enforced structurally in code/types:

| Invariant | Structural Enforcement Point | Failure / Refusal Behavior |
|---|---|---|
| Zero `unsafe` in `euhedral-net` | `#![forbid(unsafe_code)]` in `euhedral-net/Cargo.toml` and `src/lib.rs` (plus `OwnedSlice::from_io_memory` bridge in `euhedral-io`) | Compile failure on any `unsafe` block, fn, or trait impl in `euhedral-net`. |
| Zero locks or blocking calls on hot paths | Workspace `clippy.toml` + `euhedral-core/tests/lock_scanner.rs` + `HotScope` | CI compile/test failure on `Mutex`/`RwLock`/threads; debug abort if `LifecycleMutex` taken in `HotScope`. |
| Crate DAG acyclicity (`euhedral-net` layer 7, `euhedral-io` layer 6, `euhedral-data-structures` layer 1, `euhedral-hashing` layer 0) | `tests/layering.rs` | Test failure if any manifest introduces a same-layer or upward dependency. |
| Single-writer access & lock-free config reload (`ReloadTls`, `ReloadDns`) | `euhedral_core::generics::SourceCell<T>` + non-refusable `ControlInbox` (zero `AtomicPtr`) | Runtime CAS check panics on concurrent entry; `Arc` config swaps happen inside `SourceCell` with zero UAF risk. |
| Refused submissions never drop or mutate caller frames/options/buffers | `euhedral_io::Refused<T, B>` and `euhedral_net::Refused<T>` (including `CallOptions`) | Ownership moves into `Err(Refused { error, .. })` before any state mutation (`Uncount` guard reverts counts). |
| Shared `FrameManager` reuse never randomizes ordered streams | `FrameManager::get()` checkout without `FrameFactory::replace` + explicit `*frame.header_mut() = FrameHeader::with_kill_switch(...)` | Every checkout overwrites `id_hash`, `ordered`, `origin`, and `kill_switch`; `randomize_hash` runs only when `!ordered`. |
| First-64B cache-line placement of `HttpFrame<C>` hot prefix | `#[repr(C)] HttpFrameHot` + `#[repr(C)] HttpFrame<C>` + `const { assert!(offset_of!(...) <= 24) }` | Compile error if any field change pushes `HttpFrameHot` + thin `context` past byte 64 of the allocation. |
| Kernel async buffers stay valid, bounded (`<= MAX_IO_SLICES`, `<= MAX_PIECE`), and unaliased until CQE reaps | `OpSlab` in-place `msghdr`/`WSABUF` build + `VectoredBuf` + Windows `Buf::Vectored` in `Buf::leak()` | Over-limit slices/lengths return `Err(Refused)`; `OpSlab::drop` / `Buf::leak()` calls `mem::forget` on in-flight slots if an engine drops early. |
| `rustls` session is never lost and handshake TX/RX never race `SOL_TLS` cutover | `TlsState::DrainingForKtls -> CuttingOver` guard (`raw_cipher_buf.is_empty() && !tls.wants_write() && in_flight_tx.is_none() && in_flight_rx.is_none()`) + `attach_ktls_ulp` before `dangerous_extract_secrets(self)` | Cutover waits for in-flight I/O to reap; on `ENOENT`/`EOPNOTSUPP` in `Auto` mode, `rustls::Connection` stays intact and enters `TlsState::Userspace`. |
| Key material in `KtlsCipherInfo` never leaks via copies or logs | Private `KtlsCipherInner` fields (no `Clone`, no `#[derive(Debug)]`), manual `[REDACTED]` `Debug`, `Drop` `write_volatile` zeroization | Compile error on `.clone()` or field read outside `euhedral-io`; stack/struct key bytes scrubbed on drop. |
| `SOL_TLS` sockets never call plain `recv` and always emit/handle control records | `KtlsSock(OwnedSock)` typestate accepted by `recv_tls_*` (`TLS_GET_RECORD_TYPE`, `!MSG_CTRUNC`) and `send_tls_control_*` (`TLS_SET_RECORD_TYPE`) | Calling plain `AsyncIo::recv_with` on `KtlsSock` is a compile error; graceful close emits `close_notify`; peer `KeyUpdate` stops RX and drains TX cleanly. |
| HTTP/1.1 `Transfer-Encoding` + `Content-Length` smuggling impossibility | `parse::request_head` & `response_head` mutual-exclusion check | Immediate `ParseError::TransferEncodingWithContentLength` (`400`) + connection forced `Close` (never pooled). |
| Chunked hex integer overflow & unbounded leading-zero DoS refusal | `ChunkedDecoder` caps `digit_count <= max_chunk_hex_digits` (`<= 16`) + `checked_add` | Immediate `ParseError::BadChunkSize` (`400`) on byte `max_chunk_hex_digits + 1`, before buffering chunk data. |
| Trailer header smuggling refusal (`Host`, `Content-Length`, `Authorization`, etc.) | `ChunkedDecoder::validate_trailer_field` denylist check | Immediate `ParseError::ForbiddenTrailerHeader` (`400`) + connection close. |
| Over-limit start line, headers, or body never buffered in memory | `HeadReader` & `ChunkedDecoder` check section budget **before** copying slice | Immediate `414` / `431` / `413` refusal before allocating or copying bytes past `Limits`. |
| Caller `ErrorReplyFormatter` cannot panic a worker/shard or inject invalid framing | `catch_unwind` around `format_error` + status (`400..=599`) & H1/H2/H3 forbidden-header check | Panic, out-of-range status, or forbidden header falls back to status-only reply and increments `error_format_fallbacks`. |
| HTTP/2 `CONTINUATION` frame interleaving & header-flood refusal | `H2ConnState::ReadingContinuation { stream_id, count }` modal state | Any non-`CONTINUATION` frame, wrong `stream_id`, or `count > max_continuation_frames` sends `GOAWAY(PROTOCOL_ERROR)` and closes. |
| HTTP/2 & HTTP/3 `content-length` vs `DATA` length mismatch refusal | `StreamFraming::remaining_content_length` checked on every `DATA` and `END_STREAM` | Resets stream with `PROTOCOL_ERROR` / `H3_MESSAGE_ERROR` before emitting completion to caller. |
| HTTP/2 signed flow-control bounds, connection non-starvation, and recycle wakeup | Signed `i32` send windows + parse-time connection `WINDOW_UPDATE` & pad credit + `AtomicU32` / `ControlInbox` / `KeySlot` recycle wakeup | Overflow (`> 2^31 - 1`) emits `FLOW_CONTROL_ERROR`; paused stream never blocks sibling streams or deadlocks when `OutboundCmd` is full. |
| QUIC `ConnectionHandle` sync and HTTP/3 critical-stream integrity | `conns: Vec<Option<QuicConn>>` indexed by `ConnectionHandle.0` + `poll_endpoint_events()` pump + `H3_CLOSED_CRITICAL_STREAM` check | Closed handles reclaim in lockstep with `quinn_proto::Endpoint`; peer closing Control/QPACK uni stream closes connection with `0x0104`. |
| Truncated, overlong, or read-to-close H1 responses never corrupt pooled sockets | `ConnectionPool::release_h1(CleanH1Conn)` typestate constructed solely by `H1ActiveConn::into_clean_idle(self)` | Early EOF, unread bytes, `ReadBuf` overrun, or read-to-close consumes `H1ActiveConn` without producing `CleanH1Conn` (compile-time pool exclusion). |
| TLS read-to-close truncation detection | `ResponseParser` read-to-close over TLS requires `TlsCloseKind::CloseNotify` | Raw TCP FIN without `close_notify` fails with `NetError::TlsTruncated` unless caller opted out. |
| Redirect credential stripping across all 3 `CredentialStripRule` modes & downgrade block | `RedirectSanitizer::next_request` dispatches `AlwaysStrip`, `CrossOriginOrSchemeDowngrade`, and `SameHostPreservePortChange` | Refuses `https`->`http` when `!allow_https_to_http`; strips `Authorization`, `Cookie`, `Proxy-Authorization`, `sensitive: true`, and `extra_sensitive_headers` per rule. |
| Non-replayable streaming request body never silently retried or redirected | `CallState::body_replayable == false` for active `ClientStream` / `Bidi` | Refuses `RetryDecision::Retry` and `307`/`308` body redirects even if a caller hook asks for one. |
| DNS compression-pointer loop & UDP spoofing refusal | `dns::decode_name` enforces `12 <= ptr_offset && ptr_offset < min_visited_offset`, `jumps <= 16`, name `<= 255` B + `meta.peer == expected_server` | Forward/self/label-advance pointer cycles fail in `<= 16` strictly backward jumps with `DnsError::MalformedPacket`; spoofed peer packets are dropped. |

---

## 12. Deterministic Test and Verification Strategy (`ES-19`, `ES-23`)

No test in `euhedral-io` or `euhedral-net` may rely on `thread::sleep` or wall-clock upper bounds to
decide pass or fail (`ES-19`). Generous hang guards (`PATIENCE = 20 s`) exist solely to turn deadlocks
into named failures.

### 12.1 Sans-IO Free-Variable Invariance and Protocol Vector Suites

- **Split-Invariance Property Tests (`ES-23`):** For every valid and malformed wire transcript in
  HTTP/1.1 (including chunked bodies, chunk extensions, and trailers), HTTP/2 + HPACK, HTTP/3 +
  QPACK, and RFC 1035 DNS, feed the byte stream in: (a) one contiguous slice, (b) every 1-byte
  boundary, (c) prime-sized chunks (`7`, `31`, `127` bytes), and assert identical emitted events or
  identical error variants at the exact same byte offset.
- **Request-Smuggling & RFC Compliance Corpus:**
  - HTTP/1.1: `TE` + `CL`, identical vs conflicting dual `CL`, `allow_chunked_requests = false` ->
    `411`, `Transfer-Encoding: chunked, cow`, `Transfer-Encoding: \tchunked`, bare `\n` in headers
    and chunk sizes, `\r` inside header value, `0\r\nEvil: 1\r\n\r\n` under `Refuse`/`Ignore`/`Accept`,
    forbidden trailers (`Transfer-Encoding`, `Content-Length`, `Host`, `Authorization`, `Cookie`),
    17-digit hex chunk sizes, `u64::MAX + 1` hex chunk sizes.
  - HTTP/2: RFC 7541 Appendix C HPACK test vectors, Huffman invalid padding/EOS vectors, uppercase
    headers, pseudo-header ordering/duplication, `connection`/`te` headers, `CONTINUATION`
    interleaving, `WINDOW_UPDATE(0)` and `2^31` overflow, negative `send_window` on
    `SETTINGS_INITIAL_WINDOW_SIZE` reduction, padded `DATA` window accounting, client `PUSH_PROMISE`
    refusal, rapid-reset and `PING` flood budgets, `content-length` mismatch.
  - HTTP/3 & QPACK: RFC 9204 QPACK static/dynamic vectors, duplicate control/QPACK stream refusal,
    peer closing critical stream (`H3_CLOSED_CRITICAL_STREAM`), missing initial `SETTINGS`, GREASE
    stream/frame/setting skip, forbidden HTTP/2 setting IDs (`H3_SETTINGS_ERROR`), HTTP/2 frame type
    on H3 stream (`H3_FRAME_UNEXPECTED`), inclusive `GOAWAY(id)` (`stream_id >= id`) refusal.
  - DNS: RFC 1035 A/AAAA/CNAME vectors, self-pointer `0xC0 0x0C`, forward-label-advance cycle
    (`19 -> 14 -> label -> 19` caught by `ptr_offset < min_visited_offset`), `> 255`-octet name
    expansion refusal, spoofed `meta.peer` discard, `TC=1` TCP fallback trigger, mismatched `txid` /
    question rejection.

### 12.2 Simulated Engine (`win::sim`, Fake `uring`) and `StepClock` Suites

- **`euhedral-io` Cross-Platform Simulation:** Extend `euhedral-io/tests/unit/win/sim.rs` and Linux
  `uring` test stand-ins to deterministically script:
  - Short vectored `WSASend` / `sendmsg` completions across slice boundaries + `send_piece` clamping +
    mid-flight `cancel`.
  - UDP GSO batch submission, `UdpGsoRejected` fallback to single datagrams, and GRO coalesced
    receive splitting with 256-byte `cmsg` buffers and `MSG_CTRUNC` error injection.
  - Linux kTLS `DrainingForKtls` cutover while handshake TX and straddling RX records complete,
    ULP attach refusal (`ENOENT`) verifying lossless `rustls` fallback, `send_tls_control_frame_with`
    outbound `close_notify`, and scripted `TLS_GET_RECORD_TYPE` cmsg completions (`23` ApplicationData,
    `22` NewSessionTicket, `22` KeyUpdate graceful retirement, `21` Alert).
- **`StepClock` Timer Determinism:** Using a stepped clock under the work pool (`feature = "testing"`),
  step virtual time to prove exact behavior of:
  - Server two-phase `StopPolicy` (H2 and H3 `GOAWAY` grace -> `drain_limit` expiry -> `kill_switch` + `on_cancel`).
  - Client `RetryPolicy` `RetryAfter` delays, `delay >= remaining_deadline` immediate failure, and
    cancellation while waiting in backoff.
  - `ConnectionPool` `idle_timeout` and `max_connection_age` eviction.
  - QUIC loss-detection / PTO / idle timers via `QuicEndpointSource`'s `IndexedHeap<Instant>` driven
    by `StepClock` `Instant`s.

### 12.3 Real-Lattice Loopback Integration Suites (Linux, Android, and Windows CI)

- Run over a real 4-worker `ControlPlaneLattice`, `AsyncIo` (tested against both default `IoUring` /
  `IoRing` **and** forced `Positional` / `Iocp`), and the work pool:
  - **4-Shape Matrix x 3 Protocols (`H1`, `H2`, `H3`):** `SingleResponse`, `ClientStream`,
    `ServerStream`, and `Bidi` with explicit gate channels proving incremental piece arrival before
    stream completion, sibling-stream progress when one H2 stream is paused (`request(0)`), and
    recycle-triggered `WINDOW_UPDATE` wakeup when `OutboundCmd` is full.
  - **kTLS + Userspace Dual Run:** Every TCP TLS loopback test runs once in `TlsOffloadMode::UserspaceOnly`
    (guaranteed on all OSes and containers) and once in `TlsOffloadMode::Auto` (exercising kernel
    `SOL_TLS` + `close_notify` wherever `ktls_probe()` reports support, plus an explicit `RequireKtls`
    test gated on `ktls_probe()`).
  - **Loopback Fake DNS Server:** An in-process non-blocking UDP+TCP mock nameserver bound to
    `127.0.0.1:0` (and `[::1]:0`) scripts `A`, `AAAA`, `CNAME`, `TC=1` truncation, `NXDOMAIN`,
    spoofed peer packet injection, silent drop (for in-flight `CancelHandle::cancel()` proof), and
    TTL caching with zero external network access.

### 12.4 Zero-Allocation Proof Binary and Miri Shards

- **Dedicated Counting-Allocator Test (`euhedral-net/tests/steady_state_alloc.rs`):** Following
  `euhedral-io/tests/uring_poll_alloc.rs`, installs a process-wide `#[global_allocator] Counting`,
  warms 100 requests per protocol (`H1`, `H2`, `H3`), records `ALLOCATIONS`, runs 1,000 requests
  with non-contiguous `PieceChain` bodies, and asserts `ALLOCATIONS` delta is **0** for H1 and H2
  (and bounded/zero for H3 stream reuse with `IndexedHeap` timers).
- **Miri Shards (`scripts/ci/miri-shards.json`):** Add single-threaded (`seeds: 1`) and concurrent
  (`seeds: 8`) Miri shards covering `euhedral-data-structures::collections::u32_slot_map`,
  `euhedral-net`'s `piece`, `message`, `parse` (including chunked), `write`, `proto::h2` (framing +
  HPACK + stream slab), `proto::h3` (framing + QPACK), `dns` codec, `client::pool`,
  `client::redirect`, and `euhedral-io`'s new `OwnedSlice` / `VectoredBuf` / `IoFrame` paths.

---

## 13. Implementation Roadmap and Review Checklists

Each milestone is a right-sized, single-implementer pull request ordered strictly bottom-up by layer
so `main` stays buildable, doctest-clean, lint-clean, Miri-clean, and green on both Linux and
Windows Bazel at every commit.

**Public API & Doctest Continuity Rule:** `euhedral-net/src/lib.rs` compiles `euhedral-net/README.md`
as runnable doctests (`serve`, `Responder`, `ReplyStream`, `request`), and `euhedral-net/tests/client.rs`
depends on `serve` and `Responder`. Therefore Milestones 3 through 9b land all new modules
**additively** alongside the existing 0.1 `server.rs`/`connection.rs`/`client.rs` APIs without
breaking them; Milestone 9c atomically cuts over `lib.rs`, `README.md` doctests, and
`tests/{server,client}.rs` and deletes the legacy 0.1 modules in one self-contained PR.

### Milestone 0: External Crypto/QUIC Dependency Pin and Bazel + Windows Path Gate
- **Scope:** Add `bytes`, `rustls`, `rustls-pki-types`, `rustls-webpki`, `quinn-proto`, and
  `aws-lc-rs` to `Cargo.toml` (`euhedral-io` gets `bytes`; `euhedral-net` gets the rest), repin
  `Cargo.lock`, `cargo-bazel-lock.json`, and `MODULE.bazel.lock`, regenerate `BUILD.bazel` via
  `bazel run //:gazelle`, and expose `euhedral_net::tls::provider()`. Execute the `aws-lc-rs` vs
  `ring` gate on `bazel` (`arbiter-docker-bazel`) and `bazel-windows` (`windows_x86_64`, 260-char
  budget).
- **Depends on:** None.
- **Verification Gate:** `cargo test --workspace`, `bazel test //... --config=ci` on Linux and
  `windows_x86_64`, `tests/layering.rs`, `euhedral-core/tests/lock_scanner.rs`.

### Milestone 1a: `euhedral-data-structures` Power-of-Two Backward-Shift `U32SlotMap`
- **Scope:** Add `U32SlotMap` (`u32 -> usize` fixed power-of-two open-addressing hash map with
  bitmask indexing and tombstone-free backward-shift deletion) to
  `euhedral-data-structures::collections` alongside `Slab`, `ListHead`, and `IndexedHeap`.
  **Governance note:** Because `euhedral-data-structures` is a foundational layer-1 crate, this PR
  requires explicit user review and merge approval.
- **Depends on:** None.
- **Verification Gate:** Exhaustive insert/remove/wraparound probe-chain invariants, zero-allocation
  steady-state churn test, Miri shard (`seeds: 1`), `bazel test //... --config=ci`.

### Milestone 1b: `euhedral-io` Zero-Alloc `IoFrame`, `OwnedSlice`, Vectored Send, and `TCP_NODELAY`
- **Scope:** Implement `IoFrame<Outcome>` (`deliver: fn(FrameBox, RawOutcome) -> FrameBox`),
  `OwnedSlice` (`from_bytes` + `from_io_memory<M: IoMemory>`), `VectoredBuf` (`MAX_IO_SLICES = 64`,
  `MAX_PIECE`, `send_piece` clamping, in-place `OpSlab` `msghdr` build, Windows `Buf::Vectored` in
  `Buf::leak()`), `send_vectored_with`/`_frame_with`, `recv_frame_with`, `accept_frame_with`,
  `connect_frame_with`, and `set_tcp_nodelay` across `uring`, `positional`, `win::real`, and
  `win::sim`.
- **Depends on:** Milestone 0.
- **Verification Gate:** Unit + `win::sim` short-write/cancel/refusal/leak tests, Miri `uring::ops`,
  `win::slab`, and `OwnedSlice::from_io_memory` shards, `uring_poll_alloc` zero-allocation test,
  Windows CI (`IoRing` + `Iocp`).

### Milestone 2a: `euhedral-io` Non-Blocking UDP Sockets (`PKTINFO`/ECN and GSO/GRO Offload)
- **Scope:** Implement `udp_socket_bind`, `send_udp_with`/`_frame_with`, and
  `recv_udp_with`/`_frame_with` (with 256-byte `[u64; 32]` aligned `cmsg` buffer, `MSG_CTRUNC`
  check, Windows `WSAIoctl` loading `WSAID_WSARECVMSG`/`WSAID_WSASENDMSG`, GSO/GRO/ECN/`PKTINFO`,
  and `UdpGsoRejected` fallback) across `uring`, `positional`, `win::real`, and `win::sim`.
- **Depends on:** Milestone 1b.
- **Verification Gate:** Simulated `win::sim` UDP + GSO/GRO + `MSG_CTRUNC` tests, Linux & Windows
  loopback UDP batch tests, Miri shard.

### Milestone 2b: `euhedral-io` Linux Hardware/Kernel TLS (`SOL_TLS`) and `KtlsSock`
- **Scope:** Implement `KtlsCipherInfo` (private fields, `iv: [u8; 8]` + `salt: [u8; 4]`, redacted
  `Debug`, `Drop` zeroization), `KtlsSock` typestate, TCP loopback `ktls_probe`, `attach_ktls_ulp`,
  `configure_ktls`, `recv_tls_with`/`_frame_with` (`TLS_GET_RECORD_TYPE` + `!MSG_CTRUNC`), and
  `send_tls_control_with`/`_frame_with` (`TLS_SET_RECORD_TYPE` for `close_notify`/alerts), plus
  Windows `Unsupported` stubs and `win::sim` / `uring` mock-enter kTLS test hooks.
- **Depends on:** Milestone 1b.
- **Verification Gate:** Linux loopback kTLS tests (gated on `ktls_probe()` for live kernel `SOL_TLS`,
  plus unconditional `uring` mock-enter and `win::sim` `TLS_GET_RECORD_TYPE`/`TLS_SET_RECORD_TYPE`
  tests), compile-fail/type check proving `KtlsSock` cannot call plain `recv_with`.

### Milestone 3: `Piece`, `PieceChain`, Zero-Alloc `Headers`, and `#[repr(C)] HttpFrame<C>` Core Types
- **Scope:** Build additive modules `piece.rs` (`Piece`, `Piece::from_owned_memory`, `PieceChain`,
  `BufferPool`), upgraded message types (`KnownHeader`, `HeaderName`, `Headers`, `ByteRange`,
  `ContentRange`, `RetryAfter`), `error.rs` (`ErrorReplyFormatter` + `catch_unwind` wrapper), and
  `frame.rs` (`CommunicationMethod`, `#[repr(C)] HttpFrame<C>` with `offset_of!` assertion,
  `FrameManager::get()` header reset, `ServerResponder`, `ClientStreamHandle`, `StreamSourceHandle`).
  Keep `#![forbid(unsafe_code)]` and existing 0.1 exports/doctests intact.
- **Depends on:** Milestone 1b.
- **Verification Gate:** Unit tests for `PieceChain` vectored drain, `FrameManager::get()` ordered vs
  unordered header-reset invariance, `ContentRange` and `RetryAfter` RFC 9110 parsers, Miri shard.

### Milestone 4: Strict HTTP/1.1 Engine (Bidirectional Chunked, Smuggling Defenses, Vectored Writer)
- **Scope:** Upgrade `parse.rs`, `write.rs`, and `proto::h1` with `ChunkedDecoder` (bounded hex,
  chunk-ext budget, `TrailerPolicy`, forbidden-trailer refusal, `allow_chunked_requests`),
  `max_interim_responses`, incremental `Piece` emission, read-to-close framing, and vectored
  head/chunk encoding while keeping legacy 0.1 `server`/`client` compiling.
- **Depends on:** Milestones 1b, 3.
- **Verification Gate:** 1-byte split-invariance suite, smuggling/trailer/dual-CL refusal corpus,
  existing `tests/{server,client}.rs` + `README.md` doctests green, Miri shard.

### Milestone 5: Sans-IO TLS 1.2/1.3 Driver and Race-Free Linux kTLS Cutover (`tls.rs`)
- **Scope:** Implement `TlsServerConfig`, `TlsClientConfig` (explicit caller trust only, 0-RTT off
  by default, `max_post_handshake_tickets`, `ktls_tx_rekey_retire_records`), `TlsOffloadMode`, ALPN
  negotiation, 5-byte record-boundary handshake framing, `DrainingForKtls -> CuttingOver ->
  KernelOffload(KtlsSock)` cutover, outbound `close_notify`, `KeyUpdate` graceful drain, and
  userspace `rustls` fallback.
- **Depends on:** Milestones 0, 2b, 3.
- **Verification Gate:** Coalesced handshake+appdata + straddling-record cutover tests, `Auto` vs
  `UserspaceOnly` loopback tests, `close_notify` vs raw-FIN truncation tests.

### Milestone 6a: Sans-IO HTTP/2 Binary Frame Codec and HPACK (`proto::h2::{frame, hpack}`)
- **Scope:** Implement RFC 9113 9-byte binary frame parser/vectored encoder, client/server preface,
  `CONTINUATION` modal lock, and RFC 7541 HPACK static/dynamic/Huffman codec (never-indexed
  sensitive headers) + RFC 9113 section 8 header/pseudo-header validation.
- **Depends on:** Milestone 3.
- **Verification Gate:** RFC 7541 Appendix C HPACK vectors, Huffman padding/EOS refusal tests,
  1-byte split-invariance suite, Miri shard.

### Milestone 6b: Sans-IO HTTP/2 Stream Multiplexer, Signed Flow Control, and Credit Wakeup (`proto::h2`)
- **Scope:** Implement `Slab<H2Stream>` + `U32SlotMap` + `ListHead` fair `fair_quantum_bytes` send
  scheduler, signed `i32` send windows (`SETTINGS_INITIAL_WINDOW_SIZE` delta handling), client
  `SETTINGS_ENABLE_PUSH = 0`, decoupled connection vs stream receive windows, immediate `DATA`
  padding credit, cross-worker `AtomicU32` + `ControlInbox` recycle wakeup, flood budgets, and
  two-phase `GOAWAY`.
- **Depends on:** Milestones 1a, 3, 6a.
- **Verification Gate:** RFC 9113 compliance, negative-window, sibling-non-starvation, and
  flood-budget unit tests, 1-byte split tests, Miri shard.

### Milestone 7: Sans-IO HTTP/3 + QPACK Engine and `QuicEndpointSource` Core (`proto::h3`)
- **Scope:** Implement RFC 9114 varint/frame codec, critical unidirectional stream enforcement
  (`H3_CLOSED_CRITICAL_STREAM`), GREASE stream/frame/setting handling, `H3_SETTINGS_ERROR`, RFC 9204
  QPACK static + optional dynamic table, `quinn-proto` `ConnectionHandle.0` indexing +
  `poll_endpoint_events()` pump + `IndexedHeap<Instant>` timer multiplexing, two-phase `GOAWAY`
  (`>=`), and `Alt-Svc` parser/hook.
- **Depends on:** Milestones 0, 2a, 3, 5.
- **Verification Gate:** Sans-IO H3/QPACK unit tests, simulated packet-loss/reorder + out-of-order
  connection close `ConnectionHandle` reclamation tests with `StepClock`, Miri shard.

### Milestone 8: `EuhedralHttpServer<H>` Across HTTP/1.1, HTTP/2, and HTTP/3 + `StopPolicy`
- **Scope:** Implement `EuhedralHttpServer<H: HttpService>`, per-connection `TcpConnSource<H>`
  sources (plain + TLS/kTLS + ALPN `h2`/`http/1.1` + `h2c` + `Sequencer`-ordered H1 pipelining),
  `QuicEndpointSource<H>` (`h3`), `StopBarrier`, bounded `MpscQueue::bounded` `OutboundCmd` +
  non-refusable `ControlInbox` (`ReloadTls` + credit wakeups), all 4 `CommunicationMethod` shapes,
  `ErrorReplyFormatter` wiring, `StreamSourceHandle`, and two-stage graceful `StopPolicy`. Retain
  legacy 0.1 `server.rs`/`client.rs` untouched until Milestone 9c.
- **Depends on:** Milestones 1b, 4, 5, 6b, 7.
- **Verification Gate:** Loopback 4-shape x 3-protocol server tests, `StepClock` graceful drain and
  deadline escalation tests, custom/panicking `ErrorReplyFormatter` tests, `lock_scanner`.

### Milestone 9a: Cancellable Non-Blocking `AsyncDnsResolver` (`dns.rs`)
- **Scope:** Implement `DnsResolverConfig`, `DnsResolver` trait, RFC 1035/EDNS0 wire codec (strictly
  monotonic `ptr_offset < min_visited_offset`, `<= 16` jumps, `<= 255` octets), `AsyncDnsResolver`
  over `AsyncIo` UDP (`meta.peer` verification, IPv4/IPv6 bind match) + `TC=1` TCP fallback +
  `ControlInbox` `ReloadDns`, and instant `DnsCancelHandle`.
- **Depends on:** Milestones 1b, 2a, 3.
- **Verification Gate:** Pointer-loop/malformed corpus, loopback fake-DNS UDP/TCP/spoofed-peer/cancel
  suite, Miri codec shard.

### Milestone 9b: Client `ConnectionPool` (`CleanH1Conn`), Redirect, Retry, and Range Engines
- **Scope:** Implement `client::pool` (`PoolConfig` incl. `max_total_connections`, `CleanH1Conn`
  move-only typestate, H1 idle LIFO, H2/H3 `IndexedHeap` stream multiplexing, stale-socket eviction),
  `client::redirect` (`RedirectSanitizer` covering all 3 `CredentialStripRule` variants + `303 HEAD`),
  `client::retry` (`RetryPolicy`, `Retry-After`, header replacement, `max_retry_drain_bytes`,
  deadline guard), and range validation (`206` vs `200` `RangeFallbackPolicy`).
- **Depends on:** Milestones 4, 5, 6b, 7.
- **Verification Gate:** Deterministic unit suites for pool caps/`CleanH1Conn`, redirect credential
  stripping matrix, range/truncation matrix, and `RetryPolicy` state machine, Miri shards.

### Milestone 9c: `EuhedralHttpClient<P>` and Atomic 0.1 API / Doctest Cutover
- **Scope:** Implement `EuhedralHttpClient<P>` (`unary`, `client_stream`, `server_stream`,
  `bidi_stream`, `ClientResponseHandler`, `ClientStreamHandle` with `cancel_handle()`), wire
  end-to-end H1/H2/H3 client-to-server integration suites, **remove legacy 0.1 `server.rs`,
  `connection.rs`, and `client.rs`, and atomically update `euhedral-net/src/lib.rs`,
  `euhedral-net/README.md` runnable doctests, and `euhedral-net/tests/{server,client}.rs` in the
  same PR**.
- **Depends on:** Milestones 8, 9a, 9b.
- **Verification Gate:** Full loopback 4-shape x 3-protocol client+server suite, `cargo test --doc -p
  euhedral-net`, `bazel test //... --config=ci` on Linux and `windows_x86_64`, `lock_scanner`.

### Milestone 10: Steady-State Zero-Allocation Gate, Miri Shards, and Glossary Sync
- **Scope:** Add `euhedral-net/tests/steady_state_alloc.rs` (`#[global_allocator] Counting`),
  confirm all `euhedral-data-structures`, `euhedral-io`, and `euhedral-net` Miri shards in
  `scripts/ci/miri-shards.json`, and update root `README.md`, `GLOSSARY.md`, `euhedral-io/README.md`,
  `euhedral-io/GLOSSARY.md`, and `euhedral-net/GLOSSARY.md`.
- **Depends on:** Milestone 9c.
- **Verification Gate:** Full CI parity (`cargo fmt --check`, `cargo clippy --workspace --all-targets
  -- -D warnings`, `cargo clippy --workspace --lib -- -D warnings`, `cargo test --workspace`, Miri
  build + shards, `bazel run //:gazelle -- -mode=diff`, `bazel test //... --config=ci` on Linux and
  `windows_x86_64`).

### Per-Milestone Review Checklist (`euhedral-style`)

Every PR implementing a milestone above must pass these explicit checks before merge:

- [ ] **`ES-1` / `ES-2`:** Layer boundaries respected; `layering.rs` passes; `euhedral-net` retains
      `#![forbid(unsafe_code)]`; every `unsafe` block in `euhedral-io` states its `// SAFETY:` proof.
- [ ] **`ES-4` / `SE-1`:** Demand (`request(n)`), synchronous `pull`, outbound sending, graceful
      `complete`, and `cancel` are separate operations; zero boolean-flag multiplexing.
- [ ] **`ES-5` / `ES-11` (No policy):** Every limit, window, budget, cap, and timeout is
      configurable on `*Config`, validated at entry naming the rejected value, with zero hardcoded
      retry schedules or implicit TLS trust roots.
- [ ] **`ES-6` / `ES-8` (Refusal & lifecycle):** Start/drain/close transitions are idempotent;
      every refusing call returns caller frames, continuations, options, and buffers untouched in
      `Refused`.
- [ ] **`ES-14` / `ES-15` / `ES-16` (Hot path):** Fast path first with `#[inline]`, error/control
      branches `#[cold] #[inline(never)]`, power-of-two masks at construction, zero steady-state
      allocations.
- [ ] **`ES-18` (Clean docs/comments):** Plain 7-bit ASCII only, American English, contract-focused
      comments, zero history/issue references, zero consumer names, zero unverified speed claims.
- [ ] **`ES-19` / `ES-23` (Deterministic tests):** Split-invariance proved, zero `sleep`-based
      synchronization, `win::sim` and `StepClock` used for I/O and timer edges, Miri and Bazel
      `BUILD.bazel` / `cargo-bazel-lock.json` up to date.
