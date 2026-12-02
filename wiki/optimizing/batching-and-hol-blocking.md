# Batching vs. Tail Latency and Head-of-Line Blocking

Large batches amortize atomic queue claims, cache-line transitions, and kernel round trips, but holding a partition, worker, or completion chain across slow operations stalls everything queued behind it.

## Worker Cache Modes: Greedy vs. Poll

[`FragmentConfig::with_max_batch_size`](../../euhedral-core/src/config/fragment_config.rs) governs both maximum batch growth and how workers hold cache partitions:

| Mode | Configuration | Partition Locking & Stealing Behavior | Target Workload |
|---|---|---|---|
| **Greedy mode** | `max_batch_size > 2` (default `4096`) | [`ControlPlaneCache::greedy`](../../euhedral-core/src/control_plane/cache.rs) holds a partition claim across the entire drained batch without touching producer pointers. If one frame blocks or runs for milliseconds, every frame behind it in that partition waits and stealers skip the held partition. | Sub-microsecond to tens-of-microseconds non-blocking compute, graph, and sans-IO protocol frames. |
| **Poll mode** | `max_batch_size <= POLL_MODE_MAX_BATCH` (`2`) | `ControlPlaneCache::poll` acquires a partition only long enough to pop a single frame, then releases it before running `execute`. Idle workers immediately steal unordered frames queued behind a slow frame. | Long-running CPU passes, synchronous FFI calls, `DeferredCalls` driver drains, or positional fallback I/O. |

### Adaptive Batch Sizing and Ring Walks

- **Direct (`250 us`) vs. Staged (`8 ms`) work targets:** Each worker's decision tree ([`decision_tree.rs`](../../euhedral-core/src/control_plane/decision_tree.rs); internal worker loop mechanics in [`../internals/crates/euhedral-core/control-plane-and-workers.md`](../internals/crates/euhedral-core/control-plane-and-workers.md)) samples frame `execute` durations (32-sample windows, adopting drops immediately and increases after two consecutive windows) and sizes power-of-two batches within `[2, batch_cap]` to hit `250 us` on the Direct path or `8 ms` on the Staged path. As [`ResourceMonitor`](../../euhedral-hardware-utils/src/monitor/mod.rs) CPU pressure rises toward `1.0`, `batch_cap` scales linearly down toward `2` and `ControlPlaneCache::cap_factor` drops rapidly toward `0.15` to shed queuing latency.
- **Greedy walk persistence (`CacheConfig::with_ring_walk_reset_threshold`):** Defaults to `4` ([`cache_config.rs`](../../euhedral-core/src/config/cache_config.rs)). During a greedy sweep across partitions, collecting at least `ring_walk_reset_threshold` frames triggers another walk up to the batch limit. Lower values (`1..=2`) keep workers draining trickle arrivals in cache longer; higher values exit greedy sweeps sooner to check upstream handles or steal.
- **Keep heavy work out of `request` and `pull`:** Workers time only `Frame::execute`. Performing syscalls, O(N) scans, or `memcpy` inside `LatticeSource::{request, pull}` hides execution cost from the decision tree, distorting batch sizes and starving sibling sources. Wrap recurring source polls in [`KeySlot`](../../euhedral-core/src/generics/key_slot.rs) frames (`Completions::reap`, `AsyncIo::reap`, `Mover::pump`).

## Storage and Socket Piece Sizing (`AsyncIoOptions`)

[`AsyncIoOptions`](../../euhedral-io/src/lib.rs) splits reads, writes, and sends into sequential pieces (`1..=MAX_PIECE`, default `DEFAULT_PIECE = 256 KiB`), with per-read overrides via `ReadOptions::with_piece(bytes)` on `read_with` / `read_into_with`:

| Operation & Engine | Worker Cost per Piece | Recommended `piece` Setting |
|---|---|---|
| **Buffered file read or TCP/kTLS `send*`** (`io_uring` & Windows) | Kernel copies page-cache or socket-send bytes **synchronously on the submitting worker** during submit. | Keep small (`64 KiB` to `256 KiB`) so no single submit stalls a worker thread across megabytes of `memcpy`. |
| **Direct I/O (`O_DIRECT`) file read/write** (`io_uring` & Windows `IoRing`) | Zero host copy; DMA runs asynchronously on NVMe hardware, and each piece incurs an SQE/CQE round trip. | Set large (up to `MAX_PIECE`, aligned to device logical block size such as `4096`) to saturate NVMe queue depth in one submission. |
| **Windows NTFS file-extending writes** (`write_piece`) | Extending a file's valid data length on NTFS runs synchronously in the kernel. | Keep `write_piece` moderate (`256 KiB` default) to bound per-piece worker hold time (`io_uring` ignores `write_piece` below `MAX_PIECE`). |
| **Linux positional fallback** (`Positional`) | Every `pread`/`pwrite` runs synchronously inside `AsyncIo::reap`. One reap executes up to `attempts_per_poll` (`64`) attempts total and at most `pieces_per_turn` (`4`) consecutive pieces per operation when multiple operations are ready. | Worst-case worker hold per reap is `attempts_per_poll * piece` (up to `16 MiB` of I/O at defaults). Shrink `read_piece`/`write_piece` or `attempts_per_poll` if positional fallback shares workers with latency-sensitive frames. |

## Eliminating Protocol and Completion Head-of-Line Blocking

1. **`Completions` chain HOL:** Ordered frames sharing a `routing_hash` registered on [`Completions`](../../euhedral-graph/src/completions.rs) form an in-order chain where `reap` polls **only** the chain head. Never assign the same ordered `id_hash` to independent concurrent operations (such as fan-out RPCs or unrelated lane markers) -- either give each independent operation its own `id_hash` or call `header.randomize_hash(seed)` so completions emit out of order as soon as ready (re-ordering afterward via [`Sequencer`](../../euhedral-graph/src/sequencer.rs) if needed).
2. **HTTP/2 stream write fairness and windows ([`proto/h2/mod.rs`](../../euhedral-net/src/proto/h2/mod.rs)):** Tune `H2Config::fair_quantum_bytes` so a single bulk download stream yields the connection's intrusive `ListHead` write scheduler after each byte quantum, letting concurrent small RPC streams interleave frames without HOL starvation. Size connection vs. per-stream initial receive windows independently (`DEFAULT_INITIAL_WINDOW_SIZE = 65,535`, up to `2^31 - 1`) to match BDP while bounding per-stream memory via `StreamCredit`.
3. **HTTP/3 QPACK zero-HOL static mode ([`proto/h3/qpack.rs`](../../euhedral-net/src/proto/h3/qpack.rs)):** `QpackConfig` defaults to `max_table_capacity = 0` (99-entry static table + Huffman encoding), which eliminates cross-stream QUIC head-of-line blocking on lost QPACK encoder-stream packets. Enable a non-zero dynamic table capacity only when large repetitive custom headers outweigh packet-loss HOL coupling.
4. **Shard outbound drain batching and pool load balancing:** [`HttpServerConfig::outbound_drain_batch`](../../euhedral-net/src/server/mod.rs) and [`ClientConfig::outbound_drain_batch`](../../euhedral-net/src/client/mod.rs) (both default `32`, queue cap `1024`) bound how many outbound commands one active stream drains before yielding to sibling connections on the shard. On the client, [`ConnectionPool`](../../euhedral-net/src/client/pool.rs) tracks active stream counts in an `IndexedHeap`, routing new HTTP/2 and HTTP/3 requests to the least-loaded connection in `O(log K)`.
