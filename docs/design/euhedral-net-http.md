# Unified HTTP/1.1, HTTP/2, and HTTP/3 Architecture for `euhedral-net` (Design)

Date: 2026-12-01. Status: approved architectural direction, ready for staged implementation.
Target crates: `euhedral-io` (layer 3) and `euhedral-net` (layer 4).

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
6. **Zero-lock `#[inline]` lattice integration:** Parameterize `EuhedralHttpServer<H: HttpService>`
   and client response handlers over concrete traits so `TypedFrame<HttpFrame<...>>::execute`
   monomorphizes and inlines without extra `dyn` vtables. Persistent connection and QUIC-endpoint
   `LatticeSource`s emit recycled `HttpFrame`s from per-source `FrameManager`s within banked
   `request(demand)` without calling `ControlPlaneLattice::add_upstream` (`LifecycleMutex`) per
   request, while also providing explicit `LatticeSource` stream handles for callers wiring a
   stream into a custom downstream `LatticeReceiver` subgraph.
7. **Two-stage configurable graceful server stop:** `StopPolicy` stops intake, emits HTTP/2
   two-phase `GOAWAY` / HTTP/3 `GOAWAY` / HTTP/1.1 `Connection: close`, signals `is_draining` and
   `on_drain` to active streams, and arms a caller-configured `drain_limit` on `Completions`,
   escalating on timeout (or `stop_now`) to `kill_switch`, `on_cancel`, `RST_STREAM`,
   `STOP_SENDING`, and socket close.
8. **Pluggable, cancellable non-blocking DNS:** Provide a `DnsResolver` trait backed by a
   first-party sans-IO RFC 1035 / RFC 6891 EDNS0 UDP+TCP resolver over `AsyncIo` and `Completions`,
   giving instant `OpId` + `TimerHandle` cancellation with zero helper threads and zero external
   DNS crates.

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

`euhedral-gpu/tests/layering.rs` enforces a strict DAG across all workspace manifests (`theirs < own`):

```text
Layer 6: euhedral-benchmarks
Layer 5: euhedral-gpu
Layer 4: euhedral-net          euhedral-memory
            |    |    \
Layer 3: euhedral-io   euhedral-graph
            |            /
Layer 2: euhedral-core
            |
Layer 1: euhedral-hardware-utils
            |
Layer 0: euhedral-data-structures   euhedral-hashing
```

Key consequences enforced by `layering.rs`:

- `euhedral-net` (layer 4) depends on `euhedral-data-structures` (0), `euhedral-hashing` (0),
  `euhedral-hardware-utils` (1, dev-dependency and optional placement helpers), `euhedral-core` (2),
  `euhedral-graph` (3, `Completions` and `Sequencer`), and `euhedral-io` (3, `AsyncIo` and
  `IoMemory`).
- `euhedral-net` **cannot** depend on `euhedral-memory` (also layer 4). Instead, `euhedral-net`
  uses `euhedral-data-structures`'s lock-free queues (`MpscQueue`, `MpmcQueue`, `SpscQueue`),
  single-owner collections (`Slab`, `IndexedHeap`, `ListHead`, `ListLink`, `IndexPool`), its own
  bounded `BufferPool` of `Bytes` slabs, and `euhedral-io::IoMemory` so higher-layer callers that
  do hold `euhedral-memory` arenas can wrap regions in `Piece::from_owned_memory(...)` without a
  reverse crate dependency.
- `euhedral-io` (layer 3) gains zero upward dependencies; its new socket, UDP, vectored, and kTLS
  operations depend only on its existing `libc`, `io-uring`, and `windows-sys` platform crates.

### 2.2 External Dependency Audit and Selection

RustEE's current `Cargo.lock` contains only 25 third-party packages (`libc`, `io-uring`,
`windows-sys`, `log`, `ash`, `libloading`, and `loom`'s test-only graph). Every new dependency for
`euhedral-net` must be strictly sans-IO, runtime-free, compatible with `x86_64-unknown-linux-gnu`,
`aarch64-unknown-linux-gnu`, and `x86_64-pc-windows-msvc`, and buildable by `rules_rust` 0.75.0
`crate_universe`.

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
  - As documented in `docs/design/bazel.md`, `bazel-windows` links doc tests from runfiles paths up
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

## 3. `euhedral-io` Layer-3 Extensions

All operating-system socket calls, `msghdr`/`iovec`/`cmsghdr` pointers, `WSABUF` arrays, `SOL_TLS`
kernel structures, and overlapped handle states live inside `euhedral-io` (`src/lib.rs`,
`src/uring.rs`, `src/positional.rs`, `src/win/mod.rs`, `src/win/real.rs`, `src/win/sim.rs`). Every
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
      deliver: fn(&mut FrameBox, RawOutcome),
      recover: fn(FrameBox) -> Box<dyn Any + Send>, // cold refusal path only
  }
  ```
- `TypedFrame<F>` (where `F: IoFrame<Outcome>`) converts to `FrameBox` in O(1) (8-byte pointer move,
  zero allocation). On completion, `conclude` calls the monomorphized static function pointer
  `deliver(&mut frame, outcome)` (which downcasts mutably in O(1) via `TypeId` check and invokes
  `F::complete_io`) and offers `frame` straight into `Front::ready`.
- On submission refusal (`Err(Refused { error, then, buf })`), `FrameBox::downcast::<F>()` recovers
  the exact `TypedFrame<F>` in O(1) without heap allocation and hands both `then: TypedFrame<F>` and
  `buf` back to the caller untouched (`ES-8`).
- Every new and existing hot socket operation on `AsyncIo` provides a `*_frame` counterpart
  (`recv_frame_with`, `send_vectored_frame_with`, `recv_tls_frame_with`, `recv_udp_frame_with`,
  `send_udp_frame_with`, `connect_frame_with`, `accept_frame_with`).

### 3.2 Vectored Non-Contiguous Socket Send (`send_vectored_with`)

To transmit HTTP/1.1 headers + chunk framing + body pieces or HTTP/2 frame headers + payload pieces
in one kernel submission without copying into a contiguous `Vec<u8>`:

```rust
/// Maximum non-contiguous slices in one inline vectored submission without heap spilling.
pub const INLINE_IO_SLICES: usize = 8;

/// An owned byte slice participating in a vectored socket send.
///
/// Safety invariant enforced by `euhedral-io`: the backing storage (`Bytes`, `Vec<u8>`, or static
/// slice) cannot relocate or drop its byte buffer when `OwnedSlice` moves into the engine's
/// `OpSlab`, satisfying the `IoMemory` stability rule across kernel async lifetimes.
pub struct OwnedSlice(Bytes);

/// Non-contiguous buffer list owned by the kernel from submission until `IoDoneVectored`.
pub struct VectoredBuf {
    slices: [MaybeUninit<OwnedSlice>; INLINE_IO_SLICES], // encapsulated behind safe API in euhedral-io
    overflow: Vec<OwnedSlice>,                           // empty whenever slice count <= 8
    count: usize,
    total_bytes: usize,
}

pub struct IoDoneVectored {
    pub buf: VectoredBuf,
    pub result: io::Result<usize>,
}
```

Sharing `bytes` (`1.x`, zero transitive dependencies, pure Rust, no `build.rs`) at layer 3
(`euhedral-io`) and layer 4 (`euhedral-net`) lets `OwnedSlice` wrap `Bytes` directly with zero
trait-object erasure and adds zero extra packages to `Cargo.lock` because `quinn-proto` already
depends on `bytes` `1.x`.

Engine behavior across platforms:

- **Validation & Refusal:** `total_bytes == 0` or `total_bytes > MAX_PIECE * INLINE_IO_SLICES` or
  any slice with `start + len > capacity` is refused at entry before touching the engine, returning
  `Err(Refused { error, then, buf })` with all slices intact.
- **Linux `uring`:** Stores `[libc::iovec; INLINE_IO_SLICES]` (or heap `Box<[libc::iovec]>` when
  `count > 8`) and `libc::msghdr` directly inside the `OpSlab` slot (`State::Idle` before `Release`
  to `State::Issuing`), then submits `opcode::SendMsg::new(Fd(sock), msghdr_ptr).flags(MSG_NOSIGNAL)`.
  If the kernel sends `k < total_bytes` (short send), `reap` advances the `(slice_idx, byte_offset)`
  cursor under `State::Busy` and resubmits the remaining `iovec` suffix via `OpCell::begin_resubmit`
  until all `total_bytes` move, an error occurs, `LimitPassed` fires, or `Cancelled` is observed.
- **Linux `positional`:** Registers `EPOLLOUT` on the engine's `epoll` instance and calls
  `libc::sendmsg(fd, &hdr, MSG_NOSIGNAL | MSG_DONTWAIT)`, advancing the `(slice_idx, byte_offset)`
  cursor across short writes up to `send_piece` per attempt.
- **Windows `win` (`RealSys` and `SimSys`):** Builds `[WSABUF; INLINE_IO_SLICES]` inside the
  operation's pinned slot alongside its `Overlapped` and calls `WSASend(sock, wsabufs_ptr, count, ...)`
  on the completion port, resubmitting on partial completion if needed. `SimSys` validates buffer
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
  - Submits `IORING_OP_RECVMSG` / `recvmsg` / `WSARecvMsg` (falling back to `WSARecvFrom` when
    `PKTINFO`/`ECN`/`URO` are disabled) with a 128-byte `sockaddr_storage` and 96-byte aligned
    `cmsg` control buffer inside the `OpSlab` / `Overlapped` slot, parsing peer address, local IP,
    ECN bits, and `UDP_GRO` stride on completion. Supports `OpOptions { limit }` and `cancel(OpId)`.

### 3.4 Linux Hardware/Kernel TLS (`SOL_TLS`) and Control-Record `recvmsg`

Linux `SOL_TLS` attaches an inline TLS Upper Layer Protocol (`TCP_ULP = "tls"`) to a connected TCP
socket. When the egress/ingress NIC advertises `NETIF_F_HW_TLS_TX` or `NETIF_F_HW_TLS_RX`, the
Linux kernel programs the NIC's hardware crypto engine directly; otherwise the kernel encrypts and
decrypts records in kernel space using CPU AES-NI/VAES instructions during the socket copy.

`euhedral-io` exposes safe, platform-portable kTLS primitives:

```rust
#[derive(Clone, Debug)] // custom Debug redacts key and iv bytes as "[REDACTED]"
pub enum KtlsCipherInfo {
    Tls12Aes128Gcm { key: [u8; 16], salt: [u8; 4], iv: [u8; 8], seq: u64 },
    Tls12Aes256Gcm { key: [u8; 32], salt: [u8; 4], iv: [u8; 8], seq: u64 },
    Tls12ChaCha20Poly1305 { key: [u8; 32], salt: [u8; 0], iv: [u8; 12], seq: u64 },
    Tls13Aes128Gcm { key: [u8; 16], salt: [u8; 4], iv: [u8; 12], seq: u64 },
    Tls13Aes256Gcm { key: [u8; 32], salt: [u8; 4], iv: [u8; 12], seq: u64 },
    Tls13ChaCha20Poly1305 { key: [u8; 32], salt: [u8; 0], iv: [u8; 12], seq: u64 },
}

impl Drop for KtlsCipherInfo {
    fn drop(&mut self) { /* zeroizes key, salt, iv, seq via write_volatile + compiler_fence */ }
}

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

Four structural rules govern `euhedral-io`'s kTLS implementation:

1. **Startup kernel capability probe (`AsyncIo::ktls_probe(&self) -> KtlsProbe`):** At `AsyncIo`
   open on Linux/Android, probes a connected loopback/unix-or-tcp test socket (or caches once via
   atomic bitmask) to record whether `tls` ULP (`CONFIG_TLS`) and TLS 1.2/1.3 ciphers are active in
   the running kernel. On Windows, returns `KtlsProbe::Unsupported` with zero syscalls.
2. **Two-step ULP attach before `rustls` secret consumption (`AsyncIo::attach_ktls_ulp(sock)` then
   `AsyncIo::configure_ktls(sock, tx, rx)`):**
   - `rustls::Connection::dangerous_extract_secrets(self)` **consumes** the `rustls` connection by
     value. Calling `dangerous_extract_secrets` before verifying the socket accepts `TCP_ULP = "tls"`
     would destroy the session if `setsockopt(SOL_TCP, TCP_ULP, "tls")` failed (`ENOENT`, container
     policy, or non-TCP wrapper).
   - Therefore `AsyncIo::attach_ktls_ulp(sock)` runs **first** while `rustls::Connection` is still
     intact. Only after `attach_ktls_ulp` succeeds and the negotiated cipher matches `KtlsProbe`
     does `euhedral-net` extract secrets and call `AsyncIo::configure_ktls(sock, &tx, &rx)`. Stack
     copies of `tls12_crypto_info_*` structs in `configure_ktls` are scrubbed with `write_volatile`
     before `configure_ktls` returns.
3. **Control-record demuxing via `recv_tls_with` / `recv_tls_frame_with`:**
   - On a `TLS_RX` socket, reading a non-`ApplicationData` TLS 1.3 post-handshake record
     (`NewSessionTicket`, `KeyUpdate`, `Alert`) with plain `recv()` fails with `EIO`.
   - `recv_tls_with` always submits `IORING_OP_RECVMSG` (or `recvmsg` on `positional`) with a
     32-byte aligned `cmsg` buffer inside the `OpSlab` slot, parses `SOL_TLS` / `TLS_GET_RECORD_TYPE`
     from the returned `cmsghdr`, and delivers `(bytes_read, TlsRecordType)` in `TlsRecvDone` (with
     `Ok((0, TlsRecordType::APPLICATION_DATA))` on clean TCP EOF).
4. **Vectored TX directly into kTLS:** Once `TLS_TX` is installed, `send_vectored_with` works
   unchanged on `sock`: the kernel frames and encrypts the scatter-gather `iovec` slices into TLS
   records (or offloads them to the NIC) with zero userspace ciphertext buffer.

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
| `EuhedralGrpcServer` (`processSingle` via `SingleUseSource.wrap`, `processStream` via `addUpstream`) | `EuhedralHttpServer<H: HttpService>` + persistent `ConnSource<H>` / `QuicEndpointSource<H>` | Avoids calling `ControlPlaneLattice::add_upstream` (`LifecycleMutex`) per request: each persistent connection/endpoint `LatticeSource` emits recycled `HttpFrame<H>`s directly within banked `demand`. Optional `StreamSourceHandle` exposes a dedicated `LatticeSource` per stream when wiring into custom subgraphs. |
| `EuhedralGrpcServerHandler` (`LatticeSource`, `FrameManager`, `MpmcQueue` `responseQueue`, `onReady`, `pending`, `killSwitch`) | `ConnState` / `StreamSlot` inside `SourceCell` + `FrameManager` + `MpscQueue<OutboundCmd>` | Drains outbound responses/pieces in bounded batches on socket send readiness (`drain(..., batch_limit)`), tracks per-stream demand credit, and flips `Arc<AtomicBool>` `kill_switch` on peer cancel/reset/close. |
| `EuhedralGrpcClient` + `EuhedralGrpcClientHandler` + `ServerHandle` (`send`, `cancel`, `onError`) | `EuhedralHttpClient` + `PoolShardSource` + `ClientStreamHandle` (`send_pieces`, `send_trailers`, `complete`, `cancel`, `error`) | Adds caller-configured keep-alive/H2/H3 connection pooling, non-blocking DNS, redirects, range parsing, and caller-supplied `RetryPolicy` while keeping identical 4-shape `ClientStreamHandle` ergonomics. |

### 4.2 Module Layout of `euhedral-net`

```text
euhedral-net/src/
  lib.rs              // Public exports, `#![forbid(unsafe_code)]`, README doctest harness
  piece.rs            // `Piece`, `PieceChain`, `BufferPool` (lock-free recycled slab of `Bytes`)
  message.rs          // `Version`, `Method`, `HeaderName`, `KnownHeader`, `Headers`, `RequestHead`,
                      // `ResponseHead`, `RangeSpec`, `ContentRange`, `RetryAfter`, `Authority`
  frame.rs            // `CommunicationMethod`, `InboundEvent`, `HttpFrame<C>`, `ServerResponder`,
                      // `ServerStreamSender`, `ClientResponder`, `StreamSourceHandle`
  error.rs            // `ParseError`, `WriteError`, `ProtocolError`, `NetError`, `CallStage`,
                      // `ErrorReplyContext`, `ErrorReply`, `ErrorReplyFormatter`
  parse.rs            // Pure sans-IO HTTP/1.1 incremental `RequestParser`, `ResponseParser`,
                      // strict chunked decoder, trailer policy, smuggling defenses
  write.rs            // Pure sans-IO HTTP/1.1 head, chunked, and vectored piece encoder
  proto/
    mod.rs            // Unified `CodecEvent` and per-protocol stream multiplexer traits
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
  dns.rs              // `DnsResolver` trait, RFC 1035/EDNS0 wire codec, `AsyncDnsResolver`
  server/
    mod.rs            // `EuhedralHttpServer<H>`, `ServerConfig`, `StopPolicy`, `ServerHandle`, `Counters`
    listener.rs       // TCP listener `LatticeSource` and connection registry
    conn.rs           // TCP (plain/TLS/kTLS, ALPN h1/h2) `ConnSource<H>` `LatticeSource`
    quic.rs           // UDP QUIC/HTTP/3 `QuicEndpointSource<H>` `LatticeSource`
  client/
    mod.rs            // `EuhedralHttpClient`, `ClientConfig`, `CallOptions`, `ClientStreamHandle`
    pool.rs           // Caller-sized H1/H2/H3 connection pool (`Slab`, `ListHead`, `IndexedHeap`)
    call.rs           // Per-request state machine: DNS -> pool/connect -> redirect -> retry -> stream
    redirect.rs       // `RedirectConfig`, `CredentialStripRule`, `RedirectSanitizer`
    retry.rs          // `RetryPolicy`, `RetryContext`, `RetryTrigger`, `RetryDecision`
```

### 4.3 Non-Contiguous Pieces (`Piece`, `PieceChain`) and Zero-Allocation Message Heads

To eliminate contiguous body flattening and per-header `String` allocations on hot paths:

```rust
/// An immutable, O(1)-clonable byte slice backed by `bytes::Bytes` (pooled slab slice, static
/// slice, or caller-provided buffer). Never copies payload bytes on clone or sub-slice.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Piece(Bytes);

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
- **`BufferPool`:** Each `ConnSource` / `QuicEndpointSource` / `PoolShard` holds a bounded
  free-list pool of fixed-size slab blocks (`BytesMut` blocks carved into `Bytes` slices and
  reclaimed when refcount returns to 1). Steady-state receives read into a pooled block, freeze the
  filled prefix as a `Piece`, and retain the remaining tail capacity for the next read.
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
  - `Headers` stores `Vec<HeaderField>` inside the pooled `HttpFrame<C>`. On frame recycle
    (`FrameFactory::replace`), `headers.clear()` drops `Piece` refcounts while keeping the `Vec`
    allocation warm for the next request or response.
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

`HttpFrame<C>` layout inside `TypedFrame<HttpFrame<C>>`:

```rust
pub struct HttpFrame<C> {
    method: CommunicationMethod,
    stream_token: StreamToken,       // 8 bytes: packed (conn_slot_or_id, stream_gen_id)
    inbound: ServerInbound,          // reused in place; `Headers` Vec capacity retained
    responder: ServerResponder,      // lock-free producer handle + stream token + flags
    recycler: Recycler<Self>,        // returns `TypedFrame<Self>` to `FrameManager`
    context: C,                      // `H` (e.g., `Arc<Service>` or Copy handle), monomorphized
}
```

Execution and finalizer contract (mirroring `GrpcFrame.java`):

- **`Frame::execute(&mut self, header: &mut FrameHeader) -> Result<(), FrameError>` (`#[inline]`):**
  Calls `self.context.execute_frame(header, self.method, &mut self.inbound, &mut self.responder)`.
  Because `C` is a concrete generic parameter on `HttpFrame<C>`, LLVM inlines the caller's handler
  body directly inside `execute_erased::<HttpFrame<C>>` -- only `FrameBox`'s single vtable call
  exists on the worker hot loop.
- **Auto-completion by `CommunicationMethod`:** Calling `responder.respond(head, pieces)` on a
  `SingleResponse` or `ClientStream` frame automatically marks the response stream complete (just as
  `GrpcFrame.respond` calls `complete()` for `SINGLE_RESPONSE` and `CLIENT_STREAM`). Calling
  `responder.open_stream(head)` on `ServerStream` or `Bidi` returns a `ServerStreamSender` whose
  `send_pieces(pieces)`, `send_trailers(trailers)`, `complete()`, and `reset(code)` push lock-free
  commands to the connection's outbound queue.
- **`Frame::do_finally` and `Frame::do_finally_with_error`:**
  - `do_finally` clears transient `PieceChain` handles, preserves `Headers` capacity, and returns
    `frame` via `Recycler::recycle_owned`. If a terminal `SingleResponse`/`ClientStream` frame
    finished without sending a response (and was not canceled), `responder` automatically queues a
    caller-formatted `500` error reply.
  - `do_finally_with_error(frame, error)` (invoked when `execute` returns `FrameError::Failed` or
    panics under `AbstractExecutor::run`) delegates to `responder.fail_from_frame(&error)` -- which
    emits a caller-formatted `500` reply if response headers were not sent yet, or
    `RST_STREAM(INTERNAL_ERROR)` / `H3_INTERNAL_ERROR` / chunked stream cut if response headers
    were already sent -- and then recycles the frame.

### 4.5 `EuhedralHttpServer<H: HttpService>` and Zero-Lock `LatticeSource` Dispatch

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

How `EuhedralHttpServer<H>` avoids hot-path locks while honoring lattice backpressure:

1. **Startup / Cold Path (`ES-2`, `ES-5`):** `EuhedralHttpServer::serve(...)` validates
   `ServerConfig`, binds the TCP listener (for HTTP/1.1 + HTTP/2) and/or UDP socket(s) (for HTTP/3),
   and attaches the listener source and QUIC endpoint source(s) to `ControlPlaneLattice` via
   `add_upstream`.
2. **Connection Sources (`ConnSource<H>`):** Accepted TCP connections attach to the lattice once on
   accept (cold connection-setup path, amortized across thousands of keep-alive requests or
   multiplexed H2 streams) or optionally bind into a fixed pool of `N` pre-attached shard
   `ConnGroupSource<H>`s (`ServerConfig::connection_shards: Option<NonZeroUsize>`) when serving
   ultra-high-rate short-lived connections so **even `accept` takes zero `LifecycleMutex` locks**.
   Default `connection_shards` is `Some(worker_count)` -- pre-attaching one `ConnGroupSource<H>` per
   lattice worker shard at startup so **zero `add_upstream` calls ever occur after `serve()` starts**.
3. **Inside each Shard / Endpoint `LatticeSource` (`SourceCell`):**
   - Owns plain state: `Slab<Connection>`, `FrameManager<FrameInit, HttpFrame<H>>`, `BufferPool`,
     `MpscQueue<OutboundCmd>` consumer, and a `ready_frames` queue.
   - `LatticeSource::request(demand)` banks `demand` (`AtomicU64`), hands out up to `demand`
     ready `TypedFrame<HttpFrame<H>>`s directly via `DownstreamSlot::push`, and pushes its single
     reusable `KeySlot` pump frame when socket completions or outbound commands are queued.
   - When a worker's frame calls `responder.respond(...)` or `stream_sender.send_pieces(...)`, it
     offers an `OutboundCmd` to the owning shard's bounded/pooled `MpscQueue` (returning
     `Err(Refused)` on backpressure cap rather than growing without bound) and wakes the shard's
     `KeySlot` if idle. The shard's key frame drains up to `outbound_drain_batch` (default 32,
     matching `EuhedralGrpcServerHandler.onReady`) commands per connection and issues one coalesced
     `AsyncIo::send_vectored_frame_with`.
4. **Optional Per-Stream `LatticeSource` (`StreamSourceHandle`):** When `HttpService::classify`
   returns `RouteDecision::AttachSubgraph(method, receiver_builder)` for a `ClientStream` or `Bidi`
   endpoint, `euhedral-net` constructs a lightweight `StreamSourceHandle` implementing
   `LatticeSource` directly (mirroring `EuhedralGrpcServerHandler` 1:1) and passes it to
   `receiver_builder`, translating `StreamSourceHandle::request(demand)` directly into that single
   stream's H2 `WINDOW_UPDATE` / H3 stream credit / H1 `recv` gate.

### 4.6 `EuhedralHttpClient` and `ClientStreamHandle`

`EuhedralHttpClient` mirrors `EuhedralGrpcClient` (`unaryRequest`, `clientStream`, `serverStream`,
`bidirectionalStream`, `ServerHandle`) with full HTTP/1.1, HTTP/2, and HTTP/3 semantics:

```rust
impl EuhedralHttpClient {
    /// Unary request -> single response (or incremental response pieces if caller chooses).
    pub fn unary<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, R)>>;

    /// Streaming request body -> single response.
    pub fn client_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, R)>>;

    /// Single request -> streaming response pieces delivered under lattice demand.
    pub fn server_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        body: PieceChain,
        options: CallOptions,
        handler: R,
    ) -> Result<CancelHandle, Refused<(RequestHead, PieceChain, R)>>;

    /// Full-duplex streaming request pieces <-> streaming response pieces.
    pub fn bidi_stream<R: ClientResponseHandler>(
        &self,
        request: RequestHead,
        options: CallOptions,
        handler: R,
    ) -> Result<ClientStreamHandle, Refused<(RequestHead, R)>>;
}
```

`ClientStreamHandle` (the RustEE counterpart to `EuhedralGrpcClient.ServerHandle`):

- `send_pieces(&self, pieces: PieceChain) -> Result<(), Refused<PieceChain>>`: non-blocking enqueue
  to the stream's outbound queue; returns `Err(Refused { error, buf: pieces })` untouched if the
  stream was closed, canceled, or its caller-configured `max_pending_send_bytes` cap is full.
- `send_trailers(&self, trailers: Headers) -> Result<(), Refused<Headers>>`: sends trailing headers
  and marks the request stream half-closed (`END_STREAM` / final `0\r\n` chunk + trailers).
- `complete(self)`: half-closes the request stream cleanly (`0\r\n\r\n` on H1 chunked, empty `DATA`
  with `END_STREAM` on H2, `finish()` on H3 `SendStream`).
- `cancel(&self)`: sets the call's shared `kill_switch`, cancels any in-flight DNS `OpId`, connect
  `OpId`, or retry `TimerHandle`, or sends `RST_STREAM(CANCEL)` / `STOP_SENDING`+`RESET_STREAM` (or
  closes an H1 socket mid-transfer).
- `error(self, cause: StreamClientError)`: aborts the stream with an explicit error code (`RST_STREAM`
  / `RESET_STREAM`) and notifies local frames if not yet completed.
- **Demand-driven response consumption:** The caller can either supply a concrete
  `ClientResponseHandler` (receiving pooled `HttpFrame`s for `ResponseHead`, each `ResponsePieces`
  batch as it arrives -- **never** waiting for the whole response body -- and `ResponseEnd`) OR call
  `server_stream_source(...)` / `bidi_stream_source(...)` to get `(ClientStreamHandle,
  Arc<ClientResponseSource>)` where `ClientResponseSource` implements `LatticeSource` directly.

### 4.7 Demand-Driven Backpressure (`SE-1`) Across Protocols

`LatticeSource::request(demand)` controls upstream network flow across all three HTTP versions:

1. **Shard / Stream Credit Accounting:** Every active receiving stream maintains `frame_credit` (how
   many `HttpFrame`s downstream has demanded) and `byte_window` (configured `stream_recv_window_bytes`).
2. **HTTP/1.1:** Each connection reads at most `read_chunk` bytes per `recv_frame_with`. When the
   active stream's `frame_credit == 0` or unconsumed queued bytes reach `stream_recv_window_bytes`,
   `ConnState` withholds issuing the next `recv_frame_with`, letting TCP's kernel receive window
   apply natural TCP zero-window backpressure to the peer. Replenishing `demand` immediately re-arms
   `recv_frame_with`.
3. **HTTP/2:** Connection-level flow control (`SETTINGS_INITIAL_WINDOW_SIZE` + connection
   `WINDOW_UPDATE`) and per-stream `WINDOW_UPDATE` are decoupled. A peer can send at most the
   stream's advertised window. Bytes are **not** credited back via stream `WINDOW_UPDATE` when socket
   bytes merely parse off the wire; instead, when a pooled `HttpFrame` finishes `execute` and
   recycles (or as downstream `request(demand)` advances), its consumed payload byte count is added
   to `stream.pending_window_replenish`, emitting a `WINDOW_UPDATE` once replenishment crosses the
   configured `window_update_threshold` (default `initial_window / 2`).
4. **HTTP/3 (QUIC):** `quinn-proto` only sends `MAX_STREAM_DATA` to the peer as bytes are read out
   of `conn.recv_stream(id).read(...)`. `QuicEndpointSource` reads chunks from `quinn-proto`'s
   `RecvStream` **only** while the stream has positive `frame_credit` and buffer space, directly
   coupling lattice worker consumption to QUIC `MAX_STREAM_DATA` and `MAX_DATA` frames on the wire.

### 4.8 Shared Kill Switch (`Arc<AtomicBool>`) and Drain Notification

Every request/stream allocates or reuses (when the previous switch stayed `false`) an
`Arc<AtomicBool>` `kill_switch` installed on every `HttpFrame` of that stream via
`FrameHeader::with_kill_switch(stream_id_hash, Some(kill_switch.clone()))`:

- **Triggers that set `kill_switch.store(true, Ordering::Release)`:**
  - Peer TCP RST / premature EOF before request/response framing ends.
  - Peer HTTP/2 `RST_STREAM` or connection `GOAWAY` with error / stream ID above `last_stream_id`.
  - Peer HTTP/3 `RESET_STREAM`, `STOP_SENDING`, or connection close.
  - Client `CancelHandle::cancel()` / `ClientStreamHandle::cancel()`.
  - Server graceful stop `drain_limit` expiration or `ServerHandle::stop_now`.
- **Automatic lattice effect:** RustEE's `AbstractExecutor::run` checks `frame.is_alive()` before
  `execute`: any queued `HttpFrame` of a killed stream skips `execute` and goes straight to
  `do_finally` -> `recycle`. Long-running handlers inspect `header.is_alive()` or register a
  one-shot wakeup frame via `responder.on_cancel(frame)`.
- **Separate `draining` signal (`is_draining` / `on_drain`):** Graceful server stop does **not**
  falsely claim the peer canceled; it sets a distinct `draining: Arc<AtomicBool>` flag and offers
  any registered `on_drain(frame)` so streaming handlers can emit final summary chunks/trailers and
  call `complete()` cleanly before `drain_limit` expires.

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
    Auto,
    /// Require bidirectional Linux kTLS on every TCP TLS connection; close/fail the handshake with
    /// `NetError::KtlsUnavailable` if the kernel or negotiated cipher cannot enable kTLS.
    RequireKtls,
    /// Always run TLS record encryption/decryption in userspace via `rustls`.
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
  identity, SNI enablement, `session_resumption_capacity`, `handshake_limit: Option<Duration>`, and
  `offload: TlsOffloadMode` (default `TlsOffloadMode::Auto`).
- **`TlsServerConfig`:** Takes caller certificate chain(s) + private key (or SNI `ResolvesServerCert`
  callback; atomic `ArcSwap`-style snapshot swap supported on cold reload via `ES-7`), optional
  client-cert mTLS verifier (`WebPkiClientVerifier`), `alpn_protocols` (default `[Http2, Http11]` on
  TCP, `[Http3]` on QUIC), `session_ticket_keys` / stateful cache cap, `handshake_limit`, and
  `offload: TlsOffloadMode`.
- Both configs automatically set `rustls_config.enable_secret_extraction = (offload != TlsOffloadMode::UserspaceOnly)` at construction (`ES-5`).

### 5.2 Lossless TCP TLS Handshake and Linux kTLS (`SOL_TLS`) Cutover

Every TCP TLS connection starts in `TlsState::Handshaking(rustls::Connection)` inside `ConnState`:

1. **Sans-IO Handshake:** Socket bytes read via `AsyncIo::recv_frame_with` feed
   `tls.read_tls(&mut cursor)` followed by `tls.process_new_packets()?`; outbound handshake flights
   drain via `tls.write_tls(&mut buf)` into `AsyncIo::send_vectored_frame_with`, bounded by
   `handshake_limit`.
2. **ALPN Protocol Selection:** As soon as `!tls.is_handshaking()`, `tls.alpn_protocol()` selects
   `ConnProtocol::Http2` (`b"h2"`) or `ConnProtocol::Http11` (`b"http/1.1"` or `None` when HTTP/1.1
   is permitted). Any other ALPN token fails the connection immediately.
3. **Five-Step Lossless kTLS Cutover Invariant:**
   When `offload != TlsOffloadMode::UserspaceOnly` and `!tls.wants_write()` (the final handshake
   flight has already been queued into the socket send buffer):
   - **Step A (Cipher & Kernel Check):** Check `io.ktls_probe()` against `tls.negotiated_cipher_suite()`
     (`TLS13_AES_128_GCM_SHA256`, `TLS13_AES_256_GCM_SHA384`, `TLS13_CHACHA20_POLY1305_SHA256`, or
     TLS 1.2 ECDHE equivalents). If unsupported, stay in `TlsState::Userspace(tls)` (or fail if
     `RequireKtls`).
   - **Step B (Record-Aligned Handshake Framing & Coalesced Data Drain):** While in
     `TlsState::Handshaking`, `ConnState` frames incoming ciphertext at 5-byte TLS record headers
     (`content_type: u8, legacy_version: u16, length: u16`) and feeds `tls.read_tls(...)` one
     complete TLS record at a time until `!tls.is_handshaking()`. If the peer coalesced encrypted
     application records immediately behind its `Finished` flight in the same TCP `recv` buffer
     (for example, a client's `PRI * HTTP/2.0` preface or `GET /`), kernel `TLS_RX` cannot re-read
     bytes already dequeued from the socket into `ConnState::raw_cipher_buf`. Therefore `ConnState`
     feeds each complete buffered TLS record in `raw_cipher_buf` through `tls.read_tls` +
     `tls.process_new_packets()` and drains `tls.reader()` into HTTP `ReadBuf` until
     `raw_cipher_buf` reaches a clean empty record boundary (if a partial TLS record straddles the
     end of `raw_cipher_buf`, `TLS_TX` installs immediately and `TLS_RX` installs as soon as the
     remaining bytes of that single straddling record arrive and decrypt in userspace).
   - **Step C (Verify Clean Deframer Boundary):** Assert `raw_cipher_buf.is_empty()` and
     `tls.reader()` holds zero unread bytes, guaranteeing `rx_seq` from `rustls` matches the exact
     next TLS record waiting in the kernel socket receive queue.
   - **Step D (Attach ULP Before Consuming `rustls`):** Call `io.attach_ktls_ulp(sock)`. If the
     kernel refuses (`ENOENT` / `EPERM`), `rustls::Connection` has **not** been consumed yet, so
     `TlsOffloadMode::Auto` transitions losslessly to `TlsState::Userspace(tls)`.
   - **Step E (Extract Secrets & Install `SOL_TLS`):** Call `tls.dangerous_extract_secrets()`, build
     `tx_info` and `rx_info`, call `io.configure_ktls(sock, Some(&tx_info), Some(&rx_info))`
     (`KtlsCipherInfo::drop` zeroizes stack secrets), and transition to `TlsState::KernelOffload`.

### 5.3 Post-Handshake TLS 1.3 Control Records on `TLS_RX`

In `TlsState::KernelOffload`, all reads use `AsyncIo::recv_tls_frame_with`, which returns
`(bytes_read, TlsRecordType)`:

- **`TlsRecordType::APPLICATION_DATA` (`23`):** Plaintext bytes are already decrypted in place in
  `IoBuf` by NIC hardware or kernel `SOL_TLS`; pass straight to the HTTP/1.1 or HTTP/2 parser.
- **`TlsRecordType::ALERT` (`21`):** Parse the 2-byte `[level, description]` plaintext alert:
  - `[1, 0]` (`warning` / `close_notify`): treat as clean cryptographic EOF (prevents truncation
    attacks on HTTP/1.0/1.1 read-to-close responses).
  - Any other alert: abort connection with `NetError::TlsAlert(description)` and evict from pool.
- **`TlsRecordType::HANDSHAKE` (`22`):** Inspect TLS 1.3 handshake message type byte:
  - `NewSessionTicket` (`4`): bounded by `max_post_handshake_tickets` (default 8; excess -> close to
    prevent ticket flood DoS); ignored if resumption is disabled or passed to session store.
  - `KeyUpdate` (`24`): on Linux 5.19+ where kernel `SOL_TLS` supports RX/TX rekeying via HKDF-Expand-Label
    (`traffic_secret_N+1`), derive the next traffic secret using `tls::provider()`'s HKDF, call
    `io.rekey_ktls(...)`, and if `update_requested == 1`, send outbound `KeyUpdate(0)` and rekey TX
    after flushing; on older kernels where `rekey_ktls` returns `EOPNOTSUPP`, initiate a clean H2
    `GOAWAY(NO_ERROR)` / H1 `Connection: close` so in-flight work finishes or retries cleanly.
- **Unexpected record types:** Immediately close connection with `ProtocolError::UnexpectedTlsRecord`.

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
- Conflicting or non-digit `Content-Length` values fail with `ParseError::ConflictingContentLength`
  or `BadContentLength` (`400`).
- **Any** co-occurrence of `Transfer-Encoding` and `Content-Length` in one request or response fails
  immediately with `ParseError::TransferEncodingWithContentLength` (`400`), closing the connection.
- On HTTP/1.0, any `Transfer-Encoding` header fails with `ParseError::BadTransferEncoding` (`400`).
- On HTTP/1.1, `Transfer-Encoding` whose final non-empty coding is not `chunked` (or that repeats
  `chunked` twice, e.g., `chunked, chunked`, or contains an unknown transfer coding before `chunked`
  since compression transfer codings are not negotiated) fails with `ParseError::BadTransferEncoding`
  (`400` on requests; `NetError::Malformed` on client responses).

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

#### 6.1.4 Caller-Chosen Server Error Replies (`ErrorReplyFormatter`)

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
  1. `status` outside `400..=599` or invalid/reserved header bytes (`Content-Length`,
     `Transfer-Encoding`, `Connection`, CR/LF) falls back cleanly to a minimal status-only reply of
     `ctx.status` and increments `Counters::error_format_fallbacks` (never panics or emits corrupt
     wire bytes).
  2. If `ctx.request_head` had `Method::Head` or `status_has_no_body(status)`, `write_response_head`
     records `Content-Length: <body.len_bytes()>` and omits the body bytes automatically.
  3. On HTTP/1.1 framing errors (`Parse`, `ReadTimeout`), the server always forces
     `Connection: close` and transitions to bounded `linger`, regardless of what `request_head` asked.
  4. The exact same `ErrorReplyFormatter` formats server-generated 4xx/5xx replies on **HTTP/2** and
     **HTTP/3** (`HEADERS` + `DATA` with `END_STREAM`), giving uniform error bodies across all three
     HTTP versions.

### 6.2 HTTP/2 Engine (`proto::h2`, RFC 9113 + RFC 7541 HPACK)

#### 6.2.1 Binary Framing and Connection Preface

- Server requires exact 24-byte `PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n` client preface followed
  immediately by a `SETTINGS` frame (`stream_id == 0`, no `ACK`); any mismatch sends `GOAWAY(PROTOCOL_ERROR)` and closes. Supports both TLS ALPN `h2` and cleartext `h2c` prior-knowledge when enabled in `ServerConfig` / `ClientConfig`.
- 9-byte frame header parser enforces `length <= local_max_frame_size` (`16,384..=16,777,215`,
  RFC 9113 section 4.2 -> `FRAME_SIZE_ERROR`), stream-ID parity (client odd, server even; server
  refuses `PUSH_PROMISE` from client with `PROTOCOL_ERROR`), and stream state transitions (`Idle`,
  `Open`, `HalfClosedLocal`, `HalfClosedRemote`, `Closed`).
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

#### 6.2.3 RFC 9113 Header Validation, Multiplexing, and Flood Defenses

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
- **Zero-Allocation Stream Multiplexing (`Slab<H2Stream>` + `ListHead`):**
  - Active streams live in `Slab<H2Stream>` capped by `max_concurrent_streams`, with a companion
    compact open-addressing `stream_id -> slab_key` index map pre-sized to `2 * max_concurrent_streams`.
  - Streams with outbound `HEADERS`/`DATA`/trailers queued and positive send window sit in an
    intrusive `ListHead` round-robin ring (`ListLink` inside `H2Stream`). Each write pass pops the
    front stream, frames up to `min(peer_max_frame_size, conn_send_window, stream_send_window,
    fair_quantum_bytes)` into `VectoredBuf`, and re-appends the stream to the tail if more bytes
    remain -- guaranteeing fair bandwidth sharing with **zero allocations**.
- **Caller-Configured Control-Frame Flood Budgets (`H2FloodConfig`):**
  - Rapid-reset (`HEADERS` immediately followed by `RST_STREAM`), `PING` flood, `SETTINGS` flood,
    empty `DATA` frame flood, and `PRIORITY` flood are tracked via sliding-credit counters configured
    in `H2Config` (refusing abusive peers with `GOAWAY(ENHANCE_YOUR_CALM)` and closing the socket).

### 6.3 HTTP/3 + QUIC Engine (`proto::h3`, RFC 9114 + RFC 9204 QPACK + `quinn-proto`)

#### 6.3.1 `QuicEndpointSource` Sans-IO Event Loop

`QuicEndpointSource` is a `LatticeSource` wrapping `quinn_proto::Endpoint` and `Slab<QuicConn>`:

1. **UDP Ingress (`recv_udp_frame_with`):** Splits GRO-coalesced datagram trains by `gro_stride` and
   feeds each datagram with `(Instant, peer, local_ip, ecn, BytesMut)` to `endpoint.handle(...)`.
   - `DatagramEvent::ConnectionEvent(handle, event)` routes straight to `Slab<QuicConn>[handle]`.
   - `DatagramEvent::NewConnection(incoming)` checks `max_connections` and `StopPolicy`: accepts into
     `Slab<QuicConn>` when open, refuses (`endpoint.refuse(incoming)`) or issues stateless retry when
     configured via `QuicServerConfig::retry_token_policy`.
2. **Connection Poll Loop:** For each touched `QuicConn`:
   - Drains `conn.poll_transmit(now, max_gso_datagrams, &mut tx_buf)` into `AsyncIo::send_udp_frame_with`
     with `UdpSendMeta { peer, local_ip, ecn, gso_stride }`.
   - Polls `conn.poll()` for `Event::HandshakeDataReady`, `Event::Connected`,
     `Event::Stream(StreamEvent::Opened | Readable | Writable | Finished | Stopped)`, and
     `Event::ConnectionLost`.
   - Updates the connection's single `TimerHandle` in `Completions` (`conn.poll_timeout()`) in O(1),
     canceling stale deadlines via `TimerHandle::cancel()`.

#### 6.3.2 HTTP/3 Stream Framing and QPACK (`proto::h3::frame`, `proto::h3::qpack`)

- **Unidirectional Streams:** On connection start, opens local HTTP/3 Control Stream (`0x00`,
  sending `SETTINGS` as its first frame) and QPACK Encoder (`0x02`) / Decoder (`0x03`) streams.
  Tracks peer unidirectional stream types: a second Control, Encoder, or Decoder stream from the
  peer immediately closes the connection with `H3_STREAM_CREATION_ERROR` (`0x0103`), and missing
  `SETTINGS` as the first control-stream frame fails with `H3_MISSING_SETTINGS` (`0x010a`).
- **Bidirectional Request Streams:** Reads RFC 9000 varint `(frame_type, frame_len)` headers:
  - `HEADERS` (`0x01`) -> QPACK decode -> strict RFC 9114 section 4.3 validation (same lowercase,
    pseudo-header, connection-header prohibitions, and `content-length` match as HTTP/2).
  - `DATA` (`0x00`) -> zero-copy `Piece` slices read directly from `quinn-proto` `Chunks` (`read(true)`) within stream demand credit.
  - HTTP/2 reserved frame types (`0x02`, `0x06`, `0x08`, `0x09`) or `DATA` before `HEADERS` or after
    trailers fail immediately with `H3_FRAME_UNEXPECTED` (`0x0105`).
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
    /// Maximum concurrent streams per active HTTP/2 connection (clamped to peer SETTINGS).
    pub max_h2_streams_per_conn: u32,
    /// Maximum concurrent streams per active HTTP/3 connection (clamped to QUIC peer stream credits).
    pub max_h3_streams_per_conn: u32,
    /// Idle eviction timeout armed on `Completions`. `None` keeps idle sockets until peer closes or LRU evicts.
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
2. **Multiplexed vs Exclusive Checkout:**
   - **HTTP/2 & HTTP/3:** Active connections stay in the origin's `IndexedHeap` ordered by active
     stream count. A new call acquires a stream slot in O(log K) on the least-loaded healthy
     connection with `active_streams < min(config_cap, peer_max_streams)`.
   - **HTTP/1.1:** Exclusive lease (`1` in-flight request at a time -- client never pipelines unsafe
     requests). Returned to the origin's `ListHead` idle LIFO list (warmest socket reused first,
     coldest evicted at tail) **only** if: (a) request body finished cleanly, (b) response framing
     reached exact completion (`Content-Length` bytes == 0 remaining or `0\r\n\r\n` chunk end), (c)
     `response.keep_alive()` is true, and (d) zero unexpected trailing bytes arrived in `ReadBuf`.
     Any violation marks the connection `tainted` and closes the socket immediately.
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
  set (`false` by default, preventing TLS truncation attacks). Read-to-close sockets are never
  returned to the pool.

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
     `NetError::TruncatedBody { expected, received }` and drops the socket (never pooled).
   - **Long body (extra bytes in `ReadBuf` after `remaining == 0` on a non-pipelined client socket):**
     Immediately taints and closes the socket after delivering the exact `expected` bytes (or fails
     with `NetError::FramingOverrun` if `strict_framing_overrun` is enabled), structurally
     preventing trailing garbage bytes from being parsed as the status line of the next pooled call.

### 7.4 Redirects and Cross-Origin Credential Stripping (`RedirectConfig`)

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CredentialStripRule {
    /// Strip credentials whenever `(scheme, host_ascii_lowercase, effective_port)` differs OR on any
    /// `https` -> `http` scheme downgrade (default).
    CrossOriginOrSchemeDowngrade,
    /// Strip credentials on every redirect, even same-origin.
    AlwaysStrip,
    /// Strip credentials on `https` -> `http` downgrade and cross-registrable-host redirects, keeping
    /// same-host port changes only when explicitly opted in.
    SameHostPreservePortChange,
}

pub struct RedirectConfig {
    /// Maximum redirect hops (`0` disables automatic redirect following and delivers 3xx as-is).
    pub max_redirects: usize,
    pub allow_https_to_http: bool, // default `false`: refuses TLS-to-cleartext downgrade redirects!
    pub credential_rule: CredentialStripRule,
    /// Additional caller header names stripped alongside `Authorization`, `Cookie`, and `Proxy-Authorization`.
    pub extra_sensitive_headers: Vec<HeaderName>,
}
```

Redirect rules:

- Only `301`, `302`, `303`, `307`, and `308` with a valid `Location` URI (resolved against the
  current request URI per RFC 3986 section 5.2) are eligible when `max_redirects > 0`.
- `303 See Other` (and `301`/`302` when original method was `POST`) rewrites method to `Method::Get`,
  drops the request body, and strips `Content-Length`, `Content-Type`, `Content-Encoding`,
  `Content-Language`, `Content-Location`, `Transfer-Encoding`, and `Digest`.
- `307` and `308` preserve method and body: for `SingleResponse` / `ServerStream`, the retained
  `PieceChain` replays in O(1) (`Clone` of `Piece`s, zero byte copy); for `ClientStream` / `Bidi`
  where chunks already streamed out without a replay buffer, redirect following stops and returns
  `Err(NetError::RedirectRequiresReplay { status, location })` (or delivers the `307`/`308` head if
  configured).
- **Structural Credential Sanitizer (`RedirectSanitizer::next_request`):** Private constructor of
  redirected `RequestHead`s. When `prev_origin != next_origin` or `prev.scheme == Https &&
  next.scheme == Http`, it unconditionally removes `Authorization`, `Cookie`, `Proxy-Authorization`,
  every `HeaderField` marked `sensitive: true`, and `extra_sensitive_headers`, and rewrites `Host` /
  `:authority` to `next_origin`.

### 7.5 Caller-Supplied Refusal and Retry Policy Hook (`RetryPolicy`)

RustEE implements **zero** built-in retry schedules, status lists, or retry counts. Instead,
`EuhedralHttpClient` parses wire signals (including RFC 9110 `Retry-After`) and hands complete
factual context to the caller's `RetryPolicy`:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetryAfter {
    /// `Retry-After: 120` (delta-seconds).
    Delay(Duration),
    /// `Retry-After: Wed, 21 Oct 2026 07:28:00 GMT` (IMF-fixdate parsed to Unix epoch seconds).
    HttpDate { unix_seconds: u64 },
}

pub enum RetryTrigger<'a> {
    /// Server answered with an HTTP status (e.g., 429, 503, 401, 403, 408, 421, 502, 504).
    Response {
        status: u16,
        retry_after: Option<RetryAfter>,
        headers: &'a Headers,
    },
    /// Transport / protocol failure before a final response head was accepted.
    Transport {
        stage: CallStage,
        /// `true` when guaranteed unprocessed by peer: DNS/connect failure, or HTTP/2 `REFUSED_STREAM`
        /// / HTTP/3 `H3_REQUEST_REJECTED` / `GOAWAY` with `stream_id > last_peer_stream_id`.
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
    /// Drain/discard the refused attempt, wait `delay` on `Completions::at` (`Duration::ZERO`
    /// retries immediately as a frame), optionally update headers (for example, refreshing an
    /// expired `401`/`403` `Authorization` token), and dispatch the next attempt.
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
- **Structural Guard Against Non-Replayable Retries:** Even if a buggy caller `RetryPolicy` returns
  `RetryDecision::Retry` when `ctx.body_replayable == false` (an active `ClientStream`/`Bidi` that
  already consumed unbuffered chunks), the call state machine structurally refuses the retry and
  delivers `NetError::RetryNotReplayable`.
- **Zero-Wait Backoff Timer:** A non-zero `delay` registers a continuation frame with
  `Completions::at(now + delay, retry_frame)` and stores its `TimerHandle` in the call's cancel
  slot. Calling `CancelHandle::cancel()` while a retry backoff waits cancels the `TimerHandle`
  immediately and finishes the call as `NetError::Canceled`.

### 7.6 Cancellable Non-Blocking DNS Resolver (`dns::*`)

`std::net::ToSocketAddrs` and `libc::getaddrinfo` block OS threads and cannot be canceled in flight.
`euhedral-net::dns` provides a lattice-native, non-blocking, immediately cancellable resolver:

```rust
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

Built-in `AsyncDnsResolver` architecture:

1. **Fast Paths (Zero Syscalls):**
   - IPv4 (`127.0.0.1`) and bracketed/plain IPv6 (`[::1]`) literals parse synchronously in O(1) with
     zero network traffic.
   - Static hosts table (`/etc/hosts` on Unix, `%SystemRoot%\System32\drivers\etc\hosts` on Windows,
     or caller-supplied map) is parsed once at construction (and atomically swappable via
     `Arc<DnsConfigSnapshot>`, `ES-7`) and checked in O(1).
   - Optional caller-sized `DnsCache` (`cache_capacity == 0` disables caching; positive capacity
     stores bounded entries clamped to `[min_ttl, max_ttl]` configured by the caller).
2. **RFC 1035 + RFC 6891 EDNS0 Sans-IO Codec (`#![forbid(unsafe_code)]`):**
   - Encodes `A` (`1`) and `AAAA` (`28`) queries with randomized 16-bit `txid` and EDNS0 `OPT`
     record advertising 1232-byte UDP payload size (avoiding IP fragmentation).
   - Strict response parser verifies `QR == 1`, `txid == expected_txid`, `QDCOUNT == 1` with exact
     case-insensitive question name/type/class match, and decodes `A`, `AAAA`, and `CNAME` (`5`)
     records up to `max_cname_hops` (default 8).
   - **Compression-pointer loop refusal:** Label decompression requires every `0xC0` pointer offset
     to point strictly **backward** (`offset < current_cursor_offset`) and caps total pointer jumps
     per name to `16` -- structurally making infinite compression loops impossible (`DnsError::MalformedPacket`).
3. **UDP + TCP Fallback & Instant Cancellation:**
   - Binds a fresh ephemeral non-blocking UDP socket per query via `AsyncIo::udp_socket_bind`
     (giving OS source-port randomization alongside the 16-bit `txid`) and issues
     `send_udp_frame_with` + `recv_udp_frame_with` bounded by caller `query_timeout`.
   - If the response sets `TC == 1` (truncated), seamlessly opens a TCP connection via
     `AsyncIo::connect_frame_with` to the nameserver, writes the 2-byte big-endian length prefix +
     query, and reads the full response.
   - Query retry across multiple configured nameservers or timeouts delegates to caller
     `DnsResolverConfig { servers, query_timeout, max_attempts_per_server, family_preference }`.
   - **Cancellation:** `DnsCancelHandle::cancel()` sets `cancel`, calls `io.cancel(active_op_id)` on
     every active `A`/`AAAA` UDP or TCP operation, and cancels any pending `TimerHandle`, closing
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
    /// Grace interval between HTTP/2 initial `GOAWAY(MAX_STREAM_ID)` and final
    /// `GOAWAY(last_peer_stream_id)` so client requests already in flight on the wire are not raced.
    pub h2_goaway_rtt_grace: Duration,
    /// Socket close-linger cap while stopping (bounds half-close read discard on HTTP/1.1).
    pub stop_linger_limit: Duration,
    /// Whether `stop` immediately sets `draining` and fires `on_drain` on active streams.
    pub signal_active_streams: bool,
}
```

Deterministic four-phase shutdown cascade (`ES-6`, idempotent):

1. **Phase 1 -- Stop Intake:**
   - Listener cancels its in-flight `accept_with` (`OpId`) and closes the listening TCP socket once
     that `OpId` reaps; QUIC endpoint stops accepting new `Incoming` handshakes (`endpoint.refuse`).
   - Idle HTTP/1.1 connections (and connections still awaiting headers or `100 Continue` bodies)
     close immediately.
2. **Phase 2 -- Protocol Drain Announcement & Stream Drain Signal:**
   - **HTTP/1.1:** Active requests/streams mark their pending/ongoing response `Connection: close`.
   - **HTTP/2:** Sends `GOAWAY(last_stream_id = 0x7fff_ffff, NO_ERROR)` + `PING`; when the `PING`
     `ACK` arrives or `h2_goaway_rtt_grace` expires on `Completions`, sends final
     `GOAWAY(last_accepted_stream_id, NO_ERROR)` and refuses any higher stream ID with
     `RST_STREAM(REFUSED_STREAM)` (which sets `guaranteed_unprocessed = true` on compliant clients).
   - **HTTP/3:** Sends `GOAWAY(first_unaccepted_bidi_stream_id)` on the H3 Control Stream and
     rejects higher stream IDs with `H3_REQUEST_REJECTED` (`0x010b`).
   - **Active Streams:** When `signal_active_streams` is `true`, sets `stream.draining.store(true,
     Ordering::Release)` and offers every registered `on_drain` `FrameBox` once, letting long-lived
     `ServerStream`, `ClientStream`, and `Bidi` handlers flush a clean end-of-stream.
3. **Phase 3 -- Bounded Drain Timer & Escalation (`drain_limit`):**
   - If `drain_limit` is `Some(d)`, arms one `TimerHandle` on `Completions::at(now + d, escalate)`.
   - If all connections and streams finish before `now + d`, `TimerHandle::cancel()` disarms the
     timer immediately.
   - If `d` expires (or `ServerHandle::stop_now(stopped)` was called), every remaining stream flips
     `kill_switch.store(true, Ordering::Release)`, offers `on_cancel`, emits `RST_STREAM(CANCEL)` /
     `quinn_proto::Connection::close(H3_NO_ERROR)` / TCP close, and cuts lingering sockets to
     `stop_linger_limit`.
4. **Phase 4 -- Zero-Pending Completion Barrier:**
   - Exactly as `euhedral-net` guarantees today, `stopped: FrameBox` is offered to the caller's sink
     **only** after: every listener/UDP/TCP `AsyncIo` `OpId` has reaped (`AsyncIo::pending` holds
     zero operations of this server), every connection/endpoint `LatticeSource` has called
     `complete()`, every `ServerResponder` / `ServerStreamSender` has settled, and all references to
     `H`, `AsyncIo`, `Completions`, and `ControlPlaneLattice` have been dropped.

---

## 9. Hot-Path Inlining, Memory Layout, Zero-Allocation Proof, and Lock Policy

### 9.1 Cache-Line Memory Layouts and Thin Pointers

1. **8-Byte Thin Frame Pointers (`FrameBox` and `TypedFrame<HttpFrame<C>>`):**
   - As established in `euhedral-core::frames`, `FrameHead` (`FrameHeader` 32 bytes + `&'static FrameVTable` 8 bytes) occupies bytes `0..40` of the first 64-byte cache line, leaving bytes `40..64` (24 bytes) on the same cache line for the hottest fields of `HttpFrame<C>`:
     `method: CommunicationMethod` (`1` byte), `inbound_tag` (`1` byte), `flags` (`2` bytes),
     `stream_token: StreamToken` (`8` bytes), and the thin pointer / `Arc` handle of `C` (`8` bytes).
     Thus routing, liveness check, vtable lookup, `CommunicationMethod` branch, `StreamToken` read,
     and handler pointer load hit **one 64-byte L1 cache line**.
   - Both `FrameBox` and `TypedFrame<HttpFrame<C>>` implement `CompactPointer`, occupying a single
     8-byte `PointerSlot` inside `PointerMpscQueue` / `PointerMpmcQueue` / `KeySlot`.
2. **Cache-Line Padded Server and Client Counters (`ES-22`):**
   - `ServerCounters` and `ClientCounters` partition frequently incremented request/stream counters,
     connection/pool counters, protocol frame counters, and rare error/fallback counters onto
     separate `CachePadded<...>` (`#[repr(align(128))]`) lines so workers never suffer false sharing.

### 9.2 Inlining Strategy and Branch-Predictable Control Flow (`ES-14`, `ES-15`)

- **Monomorphized `#[inline]` Data Path:**
  - `HttpFrame<C>::execute`, `IoFrame::complete_io`, `Piece::slice`, `PieceChain::push`,
    `PieceChain::drain_into_vectored`, `ReadBuf::advance`, `KnownHeader::from_lowercase_bytes`,
    `H2FrameHeader::parse` (9-byte fixed load + shifts), and `VarInt::decode` carry `#[inline]`.
  - `EuhedralHttpServer<H>` and `ClientCall<R, P>` monomorphize `H: HttpService`,
    `R: ClientResponseHandler`, and `P: RetryPolicy` so steady-state frame execution, response piece
    delivery, and retry inspection avoid unnecessary `dyn` trait objects.
  - The only `dyn` boundaries remaining in the crate are: (a) `FrameBox`'s own static `FrameVTable`
    required by `ControlPlaneLattice`, and (b) cold/configuration hooks (`ServerCertVerifier`,
    `ErrorReplyFormatter` on 4xx/5xx error paths, and `DnsResolver` once per uncached hostname).
- **Out-of-Line Cold Error and Lifecycle Paths (`ES-14`, `ES-15`):**
  - Parse errors, `ErrorReplyFormatter` invocation, `GOAWAY`/`RST_STREAM` generation, TLS alert
    handling, kTLS `KeyUpdate` rekeying, redirect sanitization, and retry timer arming are marked
    `#[cold] #[inline(never)]` so instruction-cache footprint on the 200 OK / `DATA` hot loop stays
    minimal.
  - Power-of-two capacities (`FrameManager`, `BufferPool` slab chunks, `stream_id` hash table,
    HPACK/QPACK ring buffers) are derived once at construction (`ES-5`) so steady-state indexing
    uses bitmasks (`idx & mask`) with zero integer division or modulo instructions.

### 9.3 Steady-State Zero-Allocation Proof (`ES-16`)

After warm-up of a shard's bounded pools, an entire HTTP/1.1 keep-alive, HTTP/2 multiplexed, or
HTTP/3 QUIC request-response cycle allocates **zero** heap blocks:

| Steady-State Operation | How Allocation Is Eliminated |
|---|---|
| Socket `recv` / `recv_tls` / `recv_udp` completion | `AsyncIo::*_frame_with` takes a pooled `TypedFrame<IoStepFrame>` (`FrameManager`); zero `Box<dyn FnOnce>` and zero `Post::new` allocations. |
| Socket receive buffer | Carved from per-shard `BufferPool` (`BytesMut` slab blocks); filled slices freeze into `Piece`s and recycle to the pool when dropped. |
| Request/response header parsing (H1, H2 HPACK, H3 QPACK) | `KnownHeader` is a 1-byte enum; custom names and all values slice zero-copy into the receive `Piece` (or static HPACK/QPACK table `Piece::from_static`); `Vec<HeaderField>` lives inside the recycled `HttpFrame` and retains capacity across `clear()`. |
| Stream state creation (H2 / H3) | Allocated in pre-sized `Slab<H2Stream>` / `Slab<H3Stream>` (`O(1)` intrusive free list) and scheduled via intrusive `ListHead` / `ListLink`. |
| Work dispatch to lattice workers | `FrameManager<FrameInit, HttpFrame<C>>` recycles `TypedFrame<HttpFrame<C>>` via bounded lock-free `MpscQueue`; `kill_switch` `Arc<AtomicBool>` is reused across sequential streams whenever `load(Relaxed) == false`. |
| Response head + chunk/H2/H3 frame serialization | Encoded into reusable per-connection `head_scratch` `BytesMut`, pushed as slice `0` alongside caller `PieceChain` slices in inline `[OwnedSlice; 8]` `VectoredBuf`. |
| Outbound queue from worker to connection shard | Bounded `MpscQueue<OutboundCmd>` with pre-allocated chunk pool (`MpscQueue::with_pool`). |

### 9.4 Lock Policy and `lock_scanner` Compliance

- **Zero hot-path locks:** Every library file in `euhedral-net/src/` and `euhedral-io/src/` is
  scanned by `euhedral-core/tests/lock_scanner.rs` and compiled against workspace `clippy.toml`
  disallowed types (`std::sync::Mutex`, `RwLock`, `Condvar`, `Barrier`, `mpsc`).
- **Cold-path synchronization:**
  - Server listener attachment and initial shard startup use `ControlPlaneLattice::add_upstream`
    once during `EuhedralHttpServer::serve` (cold startup). With default pre-attached
    `ConnGroupSource<H>` shards, even TCP `accept` takes **zero** locks.
  - Live TLS certificate rotation and DNS `/etc/resolv.conf` reload publish immutable `Arc`
    snapshots atomically (`AtomicPtr` / release-acquire swap, `ES-7`), needing zero locks at read or
    write time.
  - If any cold lifecycle registry requires a `LifecycleMutex`, it is audited in
    `docs/superpowers/specs/2026-10-28-lock-free-hot-path-audit.md` with an explicit `LIFECYCLE(...)`
    reason tag, and debug builds abort immediately if ever entered inside a `HotScope`.

---

## 10. Complete Capability Coverage Matrix

| Capability Requirement | Owning Modules and Types | Verification Coverage |
|---|---|---|
| HTTP/1.1 server & client (keep-alive, pipelining, `100 Continue`, HEAD, `1xx` skip) | `proto::h1`, `parse`, `write`, `server::conn`, `client::call` | Sans-IO split parser/writer unit tests + loopback H1 server/client suite |
| HTTP/2 server & client (`h2` TLS ALPN + `h2c` prior knowledge, HPACK, multiplexing, flow control, `GOAWAY`, `PING`, `RST_STREAM`) | `proto::h2::{mod, frame, hpack}`, `server::conn`, `client::pool` | RFC 7541 HPACK vectors, RFC 9113 framing/validation/flood unit tests, loopback multiplexed H2 suite |
| HTTP/3 server & client (QUIC over UDP via `quinn-proto`, RFC 9114 streams, QPACK, `GOAWAY`, `Alt-Svc` hook) | `proto::h3::{mod, frame, qpack}`, `server::quic`, `client::pool` | Sans-IO H3/QPACK unit tests, simulated UDP loss/reorder tests, loopback H3 server/client suite |
| Strict bidirectional HTTP/1.1 chunked transfer coding (bounded hex, overflow refusal, trailer policy, smuggling refusal, split reads) | `parse::ChunkedDecoder`, `Limits`, `TrailerPolicy`, `write::write_vectored_chunks` | 1-byte split equivalence tests, hex overflow/smuggling corpus, forbidden-trailer refusal tests |
| Caller-chosen server error replies (custom status/headers/content-type/pieces for 4xx/5xx across H1/H2/H3) | `error::{ErrorReplyFormatter, ErrorReplyContext, ErrorReply}` | Custom JSON/problem-details formatter tests across `400`/`408`/`411`/`413`/`414`/`421`/`431`/`500`/`505`, invalid-formatter fallback test |
| Non-contiguous piece-based request & response bodies (zero flattening) | `piece::{Piece, PieceChain}`, `euhedral_io::{VectoredBuf, send_vectored_with}` | Multi-piece vectored send unit tests (`uring`, `positional`, `win::sim`) + pointer-identity zero-copy assertions |
| Graceful server stop vs active streams (two-stage `StopPolicy`, `GOAWAY`, `is_draining`/`on_drain`, `drain_limit` -> `kill_switch`/`on_cancel`) | `server::{StopPolicy, ServerHandle}`, `frame::ServerResponder` | Deterministic `StepClock` drain-before-deadline and deadline-escalation tests across H1, H2, and H3 |
| Streaming client connection pool (caller caps, H1 keep-alive, H2/H3 stream multiplexing, stale-socket eviction) | `client::pool::{ConnectionPool, PoolConfig}` | Pool cap, LRU eviction, stale-EOF transparent reconnect, and H2/H3 concurrency tests |
| Client incremental body delivery, chunked & read-to-close responses | `client::call`, `frame::ClientResponseSource`, `parse::ResponseParser` | Piece-arrival ordering gate test (asserting piece 1 arrives while server withholds piece 2), TLS `close_notify` vs premature EOF test |
| Client range requests (`206` + `Content-Range`, `200` ignored-range fallback, `416`, short/long `Content-Length`) | `message::{ByteRange, ContentRange}`, `client::call::RangeFallbackPolicy` | Valid/malformed `206` matrix, `200` `AcceptFullBody` vs `AbortOnFullBody` test, truncated/overlong body pool-eviction test |
| Client redirects with cross-origin & scheme-downgrade credential stripping | `client::redirect::{RedirectConfig, CredentialStripRule, RedirectSanitizer}` | Same-origin vs cross-host/port/scheme matrix proving `Authorization`/`Cookie`/sensitive header removal and `307`/`308` body replay |
| Client refusal/retry policy hook (`429`, `503`, `401`/`403`, resets, `Retry-After`, zero hardcoded schedules/caps) | `client::retry::{RetryPolicy, RetryContext, RetryTrigger}`, `message::RetryAfter` | Delta-seconds & HTTP-date `Retry-After` parser tests, `429`/`503`/`401` token-refresh retry test, `REFUSED_STREAM` vs committed-write test |
| Client in-flight request/stream cancel & cancellable non-blocking DNS | `client::CancelHandle`, `ClientStreamHandle`, `dns::{DnsResolver, AsyncDnsResolver}` | Instant cancel during DNS UDP wait, TCP `TC=1` fallback, connect, retry timer, and mid-stream body transfer |
| Java `Euhedral-Execution` gRPC architectural parity (`4` shapes, `LatticeSource`, `request(demand)`, `FrameManager`, `kill_switch`) | `frame::{CommunicationMethod, HttpFrame, StreamSourceHandle}`, `server`, `client` | All 4 shapes (`SingleResponse`, `ClientStream`, `ServerStream`, `Bidi`) exercised with backpressure and frame recycling assertions |
| Hardware/kernel TLS (Linux kTLS `SOL_TLS` + `IORING_OP_RECVMSG` cmsg + `aws-lc-rs` CPU crypto + UDP GSO/GRO + Windows fallback) | `euhedral_io::{KtlsCipherInfo, recv_tls_with, send_udp_with}`, `net::tls` | Linux kTLS cutover + coalesced early-data + TLS 1.3 `NewSessionTicket`/`Alert` tests + forced `UserspaceOnly` parity on Linux & Windows |

---

## 11. Structural Safety Enforcement Table

Every safety, protocol, security, and concurrency invariant is enforced structurally in code/types:

| Invariant | Structural Enforcement Point | Failure / Refusal Behavior |
|---|---|---|
| Zero `unsafe` in `euhedral-net` | `#![forbid(unsafe_code)]` in `euhedral-net/Cargo.toml` and `src/lib.rs` | Compile failure on any `unsafe` block, fn, or trait impl in `euhedral-net`. |
| Zero locks or blocking calls on hot paths | Workspace `clippy.toml` + `euhedral-core/tests/lock_scanner.rs` + `HotScope` | CI compile/test failure on `Mutex`/`RwLock`/threads; debug abort if `LifecycleMutex` taken in `HotScope`. |
| Crate DAG acyclicity (`euhedral-net` layer 4, `euhedral-io` layer 3) | `euhedral-gpu/tests/layering.rs` | Test failure if any manifest introduces a same-layer or upward dependency. |
| Single-writer access to connection, codec, and pool-shard state | `euhedral_core::generics::SourceCell<T>` | Runtime CAS check in every build; panics on nested or concurrent entry (`try_enter` returns `None`). |
| Refused submissions never drop or mutate caller frames/buffers | `euhedral_io::Refused<T, B>` and `euhedral_net::Refused<T>` | Ownership moves into `Err(Refused { error, .. })` before any state mutation (`Uncount` guard reverts counts). |
| Kernel async buffers stay valid and unaliased until CQE reaps | `OpSlab` (`State::Issuing`/`InFlight`/`Busy`) + `VectoredBuf` owning `Bytes`/`Vec` | Buffers live inside `OpCell` until CQE completes; `OpSlab::drop` calls `mem::forget` on in-flight slots if ring drops early. |
| `rustls` session is never lost if kernel refuses `SOL_TLS` | `AsyncIo::attach_ktls_ulp` runs **before** `Connection::dangerous_extract_secrets(self)` | On `ENOENT`/`EOPNOTSUPP` in `Auto` mode, `rustls::Connection` remains intact and transitions to `TlsState::Userspace`. |
| Coalesced TLS 1.3 post-handshake bytes never desync kTLS `rx_seq` | 5-byte TLS record boundary framing during handshake-to-kTLS cutover in `tls.rs` | Buffered complete records decrypt in userspace advancing `rx_seq`; `TLS_RX` installs strictly on a record boundary. |
| Key material in `KtlsCipherInfo` never lingers in freed memory or logs | Custom `Debug` (`[REDACTED]`) + `Drop` using `write_volatile` zeroization | Secret bytes cannot print via `{:?}` and are scrubbed before stack/heap release. |
| TLS 1.3 post-handshake control records on `TLS_RX` never cause unhandled `EIO` | `AsyncIo::recv_tls_frame_with` always uses `recvmsg` + `TLS_GET_RECORD_TYPE` cmsg | `TlsRecordType` explicitly routes `ApplicationData`, `Alert`, and `Handshake` (`NewSessionTicket`/`KeyUpdate`). |
| HTTP/1.1 `Transfer-Encoding` + `Content-Length` smuggling impossibility | `parse::request_head` & `response_head` mutual-exclusion check | Immediate `ParseError::TransferEncodingWithContentLength` (`400`) + connection forced `Close` (never pooled). |
| Chunked hex integer overflow & unbounded leading-zero DoS refusal | `ChunkedDecoder` caps `digit_count <= max_chunk_hex_digits` (<= 16) + `checked_add` | Immediate `ParseError::BadChunkSize` (`400`) on byte `max_chunk_hex_digits + 1`, before buffering chunk data. |
| Trailer header smuggling refusal (`Host`, `Content-Length`, `Authorization`, etc.) | `ChunkedDecoder::validate_trailer_field` denylist check | Immediate `ParseError::ForbiddenTrailerHeader` (`400`) + connection close. |
| Over-limit start line, headers, or body never buffered in memory | `HeadReader` & `ChunkedDecoder` check section budget **before** copying slice | Immediate `414` / `431` / `413` refusal before allocating or copying bytes past `Limits`. |
| Caller `ErrorReplyFormatter` cannot emit invalid HTTP framing or CRLF injection | `write::check_response` validation on `ErrorReply` + automatic fallback | Invalid status or header falls back to status-only reply and increments `error_format_fallbacks`. |
| HTTP/2 `CONTINUATION` frame interleaving & header-flood refusal | `H2ConnState::ReadingContinuation { stream_id, count }` modal state | Any non-`CONTINUATION` frame, wrong `stream_id`, or `count > max_continuation_frames` sends `GOAWAY(PROTOCOL_ERROR)` and closes. |
| HTTP/2 & HTTP/3 `content-length` vs `DATA` length mismatch refusal | `StreamFraming::remaining_content_length` checked on every `DATA` and `END_STREAM` | Resets stream with `PROTOCOL_ERROR` / `H3_MESSAGE_ERROR` before emitting completion to caller. |
| HTTP/2 flow-control window overflow (`> 2^31 - 1`) refusal | `FlowWindow::try_add` checked signed 31-bit arithmetic | Emits connection or stream `FLOW_CONTROL_ERROR` per RFC 9113 section 6.9.1. |
| Inbound streams cannot outrun lattice worker consumption | `WINDOW_UPDATE` / `quinn-proto` `RecvStream::read` gated on `frame_credit` & recycle | Peer send window stalls naturally until lattice workers consume and recycle `HttpFrame`s (`SE-1`). |
| Truncated or overlong `Content-Length` responses never corrupt pooled sockets | `ConnState::tainted` flag set on early EOF or extra bytes in `ReadBuf` | Socket closes on call end; `ConnectionPool::release` refuses any `ConnState` with `tainted == true`. |
| TLS read-to-close truncation detection | `ResponseParser` read-to-close over TLS requires `TlsCloseKind::CloseNotify` | Raw TCP FIN without `close_notify` fails with `NetError::TlsTruncated` unless caller opted out. |
| Cross-origin & `https`->`http` redirect credential leakage impossibility | `RedirectSanitizer::next_request` (sole constructor of redirected `RequestHead`) | Strips `Authorization`, `Cookie`, `Proxy-Authorization`, and `sensitive: true` fields whenever origin differs or scheme downgrades. |
| Non-replayable streaming request body never silently retried or redirected | `CallState::body_replayable == false` for active `ClientStream` / `Bidi` | Refuses `RetryDecision::Retry` and `307`/`308` body redirects even if a caller hook asks for one. |
| DNS compression-pointer infinite loop & cache-poisoning refusal | `dns::decode_name` enforces `ptr_offset < cursor` and `jumps <= 16` + TXID/question match | Malformed or forward/self-referencing DNS pointers fail in `<= 16` steps with `DnsError::MalformedPacket`. |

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
  - HTTP/1.1: `TE` + `CL`, dual `CL`, `Transfer-Encoding: chunked, cow`, `Transfer-Encoding: \tchunked`,
    bare `\n` in headers and chunk sizes, `\r` inside header value, `0\r\nEvil: 1\r\n\r\n` under
    `Refuse`/`Ignore`/`Accept`, forbidden trailers (`Transfer-Encoding`, `Content-Length`, `Host`,
    `Authorization`, `Cookie`), 17-digit hex chunk sizes, `u64::MAX + 1` hex chunk sizes.
  - HTTP/2: RFC 7541 Appendix C HPACK test vectors, Huffman invalid padding/EOS vectors, uppercase
    headers, pseudo-header ordering/duplication, `connection`/`te` headers, `CONTINUATION`
    interleaving, `WINDOW_UPDATE(0)` and `2^31` overflow, rapid-reset and `PING` flood budgets,
    `content-length` mismatch.
  - HTTP/3 & QPACK: RFC 9204 QPACK static/dynamic vectors, duplicate control/QPACK stream refusal,
    missing initial `SETTINGS`, HTTP/2 frame type on H3 stream (`H3_FRAME_UNEXPECTED`).
  - DNS: RFC 1035 A/AAAA/CNAME vectors, self-pointer `0xC0 0x0C` and mutually recursive pointer
    loops, `TC=1` TCP fallback trigger, mismatched `txid` / question rejection.

### 12.2 Simulated Engine (`win::sim`, Fake `uring`) and `StepClock` Suites

- **`euhedral-io` Cross-Platform Simulation:** Extend `euhedral-io/src/win/sim.rs` and Linux
  `uring` test stand-ins to deterministically script:
  - Short vectored `WSASend` / `sendmsg` completions across slice boundaries + mid-flight `cancel`.
  - UDP GSO batch submission, `UdpGsoRejected` fallback to single datagrams, and GRO coalesced
    receive splitting.
  - Linux kTLS ULP attach refusal (`ENOENT`) verifying lossless `rustls` fallback, and scripted
    `TLS_GET_RECORD_TYPE` cmsg completions (`23` ApplicationData, `22` NewSessionTicket, `21` Alert).
- **`StepClock` Timer Determinism:** Using `Completions::with_step_clock` (`feature = "testing"`),
  step virtual time to prove exact behavior of:
  - Server two-phase `StopPolicy` (`GOAWAY` grace -> `drain_limit` expiry -> `kill_switch` + `on_cancel`).
  - Client `RetryPolicy` `RetryAfter` delays and cancellation while waiting in backoff.
  - `ConnectionPool` `idle_timeout` and `max_connection_age` eviction.
  - QUIC loss-detection / PTO / idle timers via `quinn-proto` driven by `StepClock` `Instant`s.

### 12.3 Real-Lattice Loopback Integration Suites (Linux, Android, and Windows CI)

- Run over a real 4-worker `ControlPlaneLattice`, `AsyncIo` (tested against both default `IoUring` /
  `IoRing` **and** forced `Positional` / `Iocp`), and `Completions`:
  - **4-Shape Matrix x 3 Protocols (`H1`, `H2`, `H3`):** `SingleResponse`, `ClientStream`,
    `ServerStream`, and `Bidi` with explicit gate channels proving incremental piece arrival before
    stream completion and demand stall when `request(0)` is held.
  - **kTLS + Userspace Dual Run:** Every TCP TLS loopback test runs once in `TlsOffloadMode::UserspaceOnly`
    (guaranteed on all OSes and containers) and once in `TlsOffloadMode::Auto` (exercising kernel
    `SOL_TLS` wherever `ktls_probe()` reports support, plus an explicit `RequireKtls` test gated on
    `ktls_probe()`).
  - **Loopback Fake DNS Server:** An in-process non-blocking UDP+TCP mock nameserver bound to
    `127.0.0.1:0` scripts `A`, `AAAA`, `CNAME`, `TC=1` truncation, `NXDOMAIN`, silent drop (for
    in-flight `CancelHandle::cancel()` proof), and TTL caching with zero external network access.

### 12.4 Zero-Allocation Proof Binary and Miri Shards

- **Dedicated Counting-Allocator Test (`euhedral-net/tests/steady_state_alloc.rs`):** Following
  `euhedral-io/tests/uring_poll_alloc.rs`, installs a process-wide `#[global_allocator] Counting`,
  warms 100 requests per protocol (`H1`, `H2`, `H3`), records `ALLOCATIONS`, runs 1,000 requests
  with non-contiguous `PieceChain` bodies, and asserts `ALLOCATIONS` delta is **0** for H1 and H2
  (and bounded/zero for H3 stream reuse).
- **Miri Shards (`scripts/ci/miri-shards.json`):** Add single-threaded (`seeds: 1`) and concurrent
  (`seeds: 8`) Miri shards covering `euhedral-net`'s `piece`, `message`, `parse` (including chunked),
  `write`, `proto::h2` (framing + HPACK + stream slab), `proto::h3` (framing + QPACK), `dns` codec,
  `client::pool`, `client::redirect`, and `euhedral-io`'s new `VectoredBuf` / `IoFrame` paths.

---

## 13. Implementation Roadmap and Review Checklists

Each milestone is a self-contained pull request ordered strictly bottom-up by layer so `main` stays
buildable, lint-clean, Miri-clean, and green on both Linux and Windows Bazel at every step.

### Milestone 0: External Crypto/QUIC Dependency Pin and Bazel + Windows Path Gate
- **Scope:** Add `bytes`, `rustls`, `rustls-pki-types`, `rustls-webpki`, `quinn-proto`, and
  `aws-lc-rs` to `Cargo.toml` (`euhedral-io` gets `bytes`; `euhedral-net` gets the rest), repin
  `Cargo.lock`, `cargo-bazel-lock.json`, and `MODULE.bazel.lock`, regenerate `BUILD.bazel` via
  `bazel run //:gazelle`, and expose `euhedral_net::tls::provider()`. Execute the `aws-lc-rs` vs
  `ring` gate on `bazel` (`arbiter-docker-bazel`) and `bazel-windows` (`windows_x86_64`, 260-char
  budget).
- **Depends on:** None.
- **Verification Gate:** `cargo test --workspace`, `bazel test //... --config=ci` on Linux and
  `windows_x86_64`, `euhedral-gpu/tests/layering.rs`, `euhedral-core/tests/lock_scanner.rs`.

### Milestone 1: `euhedral-io` Zero-Alloc `IoFrame`, Vectored Send, and `TCP_NODELAY`
- **Scope:** Implement `IoFrame<Outcome>`, `OwnedSlice`, `VectoredBuf`, `send_vectored_with` /
  `send_vectored_frame_with`, `recv_frame_with`, `accept_frame_with`, `connect_frame_with`, and
  `set_tcp_nodelay` across `uring`, `positional`, `win::real`, and `win::sim`.
- **Depends on:** Milestone 0.
- **Verification Gate:** Unit + `win::sim` short-write/cancel/refusal tests, Miri `uring::ops` and
  `win::slab` shards, `uring_poll_alloc` zero-allocation test, Windows CI (`IoRing` + `Iocp`).

### Milestone 2: `euhedral-io` UDP Sockets (GSO/GRO/ECN/`PKTINFO`) and Linux kTLS Primitives
- **Scope:** Implement `udp_socket_bind`, `send_udp_with`/`_frame_with`, `recv_udp_with`/`_frame_with`
  (with GSO/GRO/ECN/`PKTINFO` and `UdpGsoRejected` fallback), `ktls_probe`, `attach_ktls_ulp`,
  `configure_ktls` (with `Drop` zeroization), and `recv_tls_with`/`_frame_with` (`TLS_GET_RECORD_TYPE`).
- **Depends on:** Milestone 1.
- **Verification Gate:** Simulated `win::sim` UDP + GSO/GRO tests, Linux loopback UDP batch + kTLS
  socketpair tests (skipping only live `SOL_TLS` cipher install when `ktls_probe() == Unsupported`
  while always running `win::sim` and `uring` mock-enter kTLS state tests).

### Milestone 3: `Piece`, `PieceChain`, Zero-Alloc `Headers`, and `HttpFrame<C>` Core Types
- **Scope:** Build `piece.rs` (`Piece`, `PieceChain`, `BufferPool`), upgraded `message.rs`
  (`KnownHeader`, `HeaderName`, `Headers`, `RequestHead`, `ResponseHead`, `ByteRange`,
  `ContentRange`, `RetryAfter`), `error.rs` (`ErrorReplyFormatter`), and `frame.rs`
  (`CommunicationMethod`, `HttpFrame<C>`, `ServerResponder`, `ClientStreamHandle`,
  `StreamSourceHandle`). Keep `#![forbid(unsafe_code)]`.
- **Depends on:** Milestone 1.
- **Verification Gate:** Unit tests for `PieceChain` cursor/vectored drain, `Headers` zero-alloc
  reuse on `FrameManager` recycle, `ContentRange` and `RetryAfter` RFC 9110 parsers, Miri shard.

### Milestone 4: Strict HTTP/1.1 Engine (Bidirectional Chunked, Smuggling Defenses, Vectored Writer)
- **Scope:** Upgrade `parse.rs`, `write.rs`, and `proto::h1` with `ChunkedDecoder` (bounded hex,
  chunk-ext budget, `TrailerPolicy`, forbidden-trailer refusal), incremental `Piece` emission,
  read-to-close framing, and vectored head/chunk encoding.
- **Depends on:** Milestones 1, 3.
- **Verification Gate:** 1-byte split-invariance suite, smuggling/trailer refusal corpus, Miri shard.

### Milestone 5: Sans-IO TLS 1.2/1.3 Driver and Lossless Linux kTLS Cutover (`tls.rs`)
- **Scope:** Implement `TlsServerConfig`, `TlsClientConfig` (explicit caller trust only),
  `TlsOffloadMode`, ALPN negotiation, 5-byte record-boundary handshake framing, lossless cutover to
  Linux `SOL_TLS` (`TLS_TX` + `TLS_RX`), TLS 1.3 `NewSessionTicket`/`KeyUpdate`/`Alert` handling,
  and userspace `rustls` fallback.
- **Depends on:** Milestones 0, 2, 3.
- **Verification Gate:** Coalesced handshake+appdata cutover unit tests, `Auto` vs `UserspaceOnly`
  loopback tests, truncation (`close_notify` vs raw FIN) tests.

### Milestone 6: Sans-IO HTTP/2 + HPACK Engine (`proto::h2`)
- **Scope:** Implement RFC 9113 binary frame codec, RFC 7541 HPACK static/dynamic/Huffman codec
  (never-indexed sensitive headers), `Slab<H2Stream>` + `ListHead` fair send scheduler, dual-level
  flow control coupled to stream demand credit, `CONTINUATION` modal lock, control-frame flood
  budgets, and two-phase `GOAWAY`.
- **Depends on:** Milestones 3, 4.
- **Verification Gate:** RFC 7541 HPACK vectors, RFC 9113 compliance & flood unit tests, 1-byte
  split tests, Miri shard.

### Milestone 7: Sans-IO HTTP/3 + QPACK Engine over `quinn-proto` (`proto::h3`)
- **Scope:** Implement RFC 9114 varint/frame codec, unidirectional control/QPACK stream validation,
  RFC 9204 QPACK static + optional dynamic table, `quinn-proto` stream/datagram/timer bridge, and
  `Alt-Svc` parser/hook.
- **Depends on:** Milestones 0, 2, 3, 5.
- **Verification Gate:** Sans-IO H3/QPACK unit tests, simulated packet-loss/reorder QUIC stream
  tests with `StepClock`, Miri shard for H3/QPACK codecs.

### Milestone 8: `EuhedralHttpServer<H>` Across HTTP/1.1, HTTP/2, and HTTP/3 + `StopPolicy`
- **Scope:** Implement `EuhedralHttpServer<H: HttpService>`, pre-attached `ConnGroupSource<H>` TCP
  shards (plain + TLS/kTLS + ALPN `h2`/`http/1.1` + `h2c`), `QuicEndpointSource<H>` (`h3`), all 4
  `CommunicationMethod` shapes, `ErrorReplyFormatter` wiring, `StreamSourceHandle`, and two-stage
  graceful `StopPolicy` (`GOAWAY`, `is_draining`/`on_drain`, `drain_limit` -> `kill_switch`). Remove
  legacy 0.1 `server.rs`/`connection.rs`.
- **Depends on:** Milestones 4, 5, 6, 7.
- **Verification Gate:** Loopback 4-shape x 3-protocol server tests, `StepClock` graceful drain and
  timeout escalation tests, custom `ErrorReplyFormatter` tests, `lock_scanner`.

### Milestone 9: Cancellable `AsyncDnsResolver`, `ConnectionPool`, and `EuhedralHttpClient`
- **Scope:** Implement `dns.rs` (RFC 1035/EDNS0 codec + UDP/TCP `AsyncIo` resolver + instant
  `DnsCancelHandle`), `client::pool` (`PoolConfig`, H1 idle LIFO, H2/H3 `IndexedHeap` stream
  multiplexing, tainted-socket eviction), `client::redirect` (`RedirectSanitizer`), `client::retry`
  (`RetryPolicy` + `Retry-After`), range validation (`206` vs `200` `RangeFallbackPolicy`), and
  `EuhedralHttpClient` (`unary`, `client_stream`, `server_stream`, `bidi_stream`,
  `ClientStreamHandle`). Remove legacy 0.1 `client.rs`.
- **Depends on:** Milestones 4, 5, 6, 7, 8.
- **Verification Gate:** Loopback H1/H2/H3 streaming client suite, fake-DNS UDP/TCP/cancel suite,
  redirect credential-stripping matrix, range/truncation matrix, caller `RetryPolicy` suite, Miri
  shards.

### Milestone 10: Steady-State Zero-Allocation Gate, Documentation, and Glossary Sync
- **Scope:** Add `euhedral-net/tests/steady_state_alloc.rs` (`#[global_allocator] Counting`),
  register all new `euhedral-io` and `euhedral-net` Miri shards in `scripts/ci/miri-shards.json`,
  and update root `README.md`, `GLOSSARY.md`, `euhedral-io/README.md`, `euhedral-io/GLOSSARY.md`,
  `euhedral-net/README.md` (with runnable doctests), and `euhedral-net/GLOSSARY.md`.
- **Depends on:** Milestones 8, 9.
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
      every refusing call returns caller frames, continuations, and buffers untouched in `Refused`.
- [ ] **`ES-14` / `ES-15` / `ES-16` (Hot path):** Fast path first with `#[inline]`, error/control
      branches `#[cold] #[inline(never)]`, power-of-two masks at construction, zero steady-state
      allocations.
- [ ] **`ES-18` (Clean docs/comments):** Plain 7-bit ASCII only, American English, contract-focused
      comments, zero history/issue references, zero consumer names, zero unverified speed claims.
- [ ] **`ES-19` / `ES-23` (Deterministic tests):** Split-invariance proved, zero `sleep`-based
      synchronization, `win::sim` and `StepClock` used for I/O and timer edges, Miri and Bazel
      `BUILD.bazel` / `cargo-bazel-lock.json` up to date.
