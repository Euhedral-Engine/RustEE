# Kernel, Transport, and Crypto Offloads

Pushing framing, encryption, segmentation, and completion delivery into kernel rings or NIC hardware frees lattice CPU cycles for application frames -- provided container policies, socket options, and connection lifetimes match the offload's setup cost.

## Verifying and Tuning the `AsyncIo` Engine

Always inspect `io.backend()` ([`IoBackend`](../../euhedral-io/src/lib.rs)) at process startup and expose it in telemetry:

| Platform & Engine | Selection / Fallback Condition | Performance Profile & Deployment Check |
|---|---|---|
| `IoBackend::IoUring` (Linux/Android) | Default when `io_uring_setup` and `io_uring_enter` succeed. | One independent ring per submitting worker thread (zero submission lock contention); completion queues reaped in userspace without syscalls. Kernels `< 5.12` charge rings against `RLIMIT_MEMLOCK` (`ENOMEM` fails `open`); kernels `>= 6.9` enable native `IORING_OP_FTRUNCATE`. |
| `IoBackend::Positional` (Linux/Android) | Automatic fallback on `EPERM`, `EACCES`, or `ENOSYS` (Docker/Podman/Kubernetes `RuntimeDefault` seccomp, gVisor, `kernel.io_uring_disabled`), or forced via `AsyncIoOptions::positional_io: true`. | Uses non-blocking `epoll_wait(..., 0)` (`O(ready)` socket scan) plus synchronous `pread`/`pwrite` inside `AsyncIo::reap`. Functional fallback, **not** high-throughput storage I/O -- grant `io_uring` syscalls in production container profiles. |
| `IoBackend::IoRing` (Windows 11 22H2+) | Default when a genuine kernel `IoRing` (not user-mode emulated) is present (`windows_ioring: true`). | Per-submitting-thread kernel `IoRing` for file reads/writes paired with zero-timeout IOCP for sockets and OS thread pool for metadata/path ops. |
| `IoBackend::Iocp` (Windows) | Windows `< 11 22H2` or `AsyncIoOptions::windows_ioring: false`. | Routes all overlapped file and socket operations through the shared zero-timeout completion port. |

## Linux Kernel TLS (`SOL_TLS`) and Hardware Crypto

[`TlsServerOptions::offload`](../../euhedral-net/src/tls.rs) and [`TlsClientOptions::offload`](../../euhedral-net/src/tls.rs) configure [`TlsOffloadMode`](../../euhedral-net/src/tls.rs):

| Mode | Behavior | When to Choose |
|---|---|---|
| `TlsOffloadMode::Auto` (default) | Probes kernel cipher support once at startup (`AsyncIo::ktls_probe` in [`ktls.rs`](../../euhedral-io/src/ktls.rs)). After each `rustls` handshake (`AES-128-GCM`, `AES-256-GCM`, or `ChaCha20-Poly1305` over TLS 1.2 or 1.3), attaches `TCP_ULP = "tls"` and installs `TLS_TX` + `TLS_RX` (`KtlsSock`), falling back seamlessly to userspace `rustls` if unsupported. | General production Linux servers and pooled clients. Automatically engages NIC inline hardware TLS (`NETIF_F_HW_TLS_TX` / `NETIF_F_HW_TLS_RX`) when present, or kernel AES-NI/VAES encryption during socket copy, eliminating userspace ciphertext buffers on `send_vectored_frame_with`. |
| `TlsOffloadMode::RequireKtls` | Fails connections when `SOL_TLS` cannot be installed for the negotiated cipher or socket. | Dedicated hardware-offload deployments that treat userspace TLS fallback as a misconfiguration. |
| `TlsOffloadMode::UserspaceOnly` | Keeps all record framing and `aws-lc-rs` SIMD crypto (`AES-NI`, `VAES` + `VPCLMULQDQ`, `SHA-NI`, `ARMv8 Crypto`) in userspace. | Ultra-short-lived single-request connections where saving `setsockopt(TCP_ULP)` + two `setsockopt(SOL_TLS)` syscalls per handshake outweighs steady-state record copy savings, peers that send mid-stream TLS 1.3 `KeyUpdate` records, or Windows hosts. |

- **Rekey and AEAD nonce limits under `SOL_TLS`:** Linux `SOL_TLS` cannot rekey an installed cipher in place:
  - **Proactive TX retirement (`ktls_tx_rekey_retire_records`):** Both `TlsServerOptions` and `TlsClientOptions` default to `DEFAULT_KTLS_TX_REKEY_RETIRE_RECORDS` (`2^23`, max `MAX_KTLS_TX_REKEY_RETIRE_RECORDS = 2^24 - 1`), proactively draining and retiring offloaded HTTP/1.1 and HTTP/2 connections well below RFC 8446's `2^24.5` AES-GCM confidentiality limit.
  - **Peer TLS 1.3 `KeyUpdate` (`KtlsRecordAction::RetireOnKeyUpdate`):** When a peer transmits a post-handshake `KeyUpdate`, server connections stop kTLS RX reads, drain active responses, send `close_notify`, and close, while active client calls on that socket abort with `TlsError::InvalidState` (idle pooled H1 sockets retire cleanly). Use `TlsOffloadMode::UserspaceOnly` if peers send mid-stream `KeyUpdate`s.

## UDP Offloads for QUIC / HTTP/3 (`GSO`, `GRO`, `ECN`, `PKTINFO`)

High-throughput QUIC in [`euhedral-net/src/server/quic/mod.rs`](../../euhedral-net/src/server/quic/mod.rs) and `EuhedralHttpClient` relies on [`UdpSocketOptions`](../../euhedral-io/src/udp.rs) configured at `AsyncIo::udp_socket_bind`:

- **Generic Segmentation Offload (`gso_stride` / `UDP_SEGMENT` / Windows `USO`):** Batches up to `UdpCapabilities::max_gso_segments` coalesced QUIC datagrams into a single `sendmsg` / `WSASendMsg` kernel transition. If a virtual NIC or route change mid-process rejects GSO (`EIO`/`EINVAL` -> [`UdpGsoRejected`](../../euhedral-io/src/udp.rs)), the QUIC driver latches GSO off for that socket and retransmits single datagrams without dropping connections.
- **Generic Receive Offload (`enable_gro: true` / `UDP_GRO` / Windows `URO`):** Coalesces bursts of inbound UDP packets from one peer into a single receive buffer annotated with `UdpRecvMeta::gro_stride`, slashing per-packet CQE and `HttpFrame` overhead.
- **`enable_ecn: true` and `enable_pktinfo: true`:** Preserves Explicit Congestion Notification markings (`Ect0`, `Ect1`, `Ce`) for `quinn-proto` congestion controllers and pins source/destination IP addresses (`IP_PKTINFO` / `IPV6_RECVPKTINFO`) on multi-homed or wildcard-bound UDP sockets.
- **`dont_fragment: true` and socket buffer sizing (`recv_buf_bytes`, `send_buf_bytes`):** Enables QUIC path MTU discovery (`IP_PMTUDISC_DO`) and sizes kernel UDP socket buffers (`SO_RCVBUF` / `SO_SNDBUF`) to absorb high-BDP bursts without kernel ring drops.

## Eliminating TCP Nagle + Delayed-ACK Stalls

Both [`HttpServerConfig::tcp_nodelay`](../../euhedral-net/src/server/config.rs) and [`ClientConfig::tcp_nodelay`](../../euhedral-net/src/client/mod.rs) default to `true` (calling [`AsyncIo::set_tcp_nodelay`](../../euhedral-io/src/lib.rs)). Leave `tcp_nodelay: true` whenever streaming chunked HTTP/1.1 pieces, small unary responses, or multiplexed HTTP/2 frames; disabling it introduces 40 ms to 200 ms tail-latency spikes when sub-MSS trailing chunks interact with peer TCP delayed ACKs, while `PieceChain` + `VectoredBuf` already coalesce headers and body slices before hitting the socket.
