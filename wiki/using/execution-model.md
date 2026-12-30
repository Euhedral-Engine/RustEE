# Execution Model, Invariants, and Hashing

RustEE enforces strict ownership and scheduling invariants across every crate so application code can process frames, streams, and device queues without locks or thread coordination.

## Runtime Guarantees vs. Caller Responsibilities

Do not re-implement what the runtime does for every frame or source visit:

| Runtime Guarantee | Consequence for Application Code |
|---|---|
| Skips dead frames (`FrameHeader::is_alive()` is false) and runs only `do_finally` on them. | Omit kill-switch checks at entry to `execute`. Poll `header.is_alive()` only inside long loops that want an early exit. |
| Catches a panic in `execute` and runs `do_finally_with_error(FrameError::Failed(...))`. | Never wrap `execute` in `catch_unwind`. |
| Runs ordered frames that share a `routing_hash` one at a time, in offer order. | Omit per-key mutexes and sequence numbers when only ordered frames of one hash touch that key's state. |
| Runs one worker per effective CPU, and moves unordered frames between idle cores. | Never spawn worker pools, pin threads or add sleep loops inside frames. |
| Enters each `LatticeSource`'s `request` and `pull` one thread at a time. | Keep source-private state in a [`SourceCell`](../../euhedral-core/src/generics/source_cell.rs) with no locks or atomics. |
| Follows CPU mask and topology changes through [`ResourceMonitor`](../../euhedral-hardware-utils/src/monitor/mod.rs). | Never poll `/proc` or resize worker pools. |
| Completes timers, device work and file and socket I/O on the workers. | Never spawn timer or I/O completion threads. |
| Returns pooled frames to their [`FrameManager`](../../euhedral-core/src/impls/frame_manager.rs) in the default finalizers. | Omit custom free-lists; use `FrameFactory`. |

### Finalizer Panics

When an executor calls `do_finally` or `do_finally_with_error`, it catches and logs an unwinding panic
from the hook in both single-frame and batch execution. The hook consumes the frame and is called
once. A panic skips the rest of that hook, including any pending credit return, accounting or
recycling. If a finalizer calls code that can panic, catch that unwind before performing the
remaining cleanup.

The worker continues and the next frame with the same ordered routing hash can run. The panic
alone does not prevent lattice close. Application cleanup skipped by the panic can still leave
application-owned work outstanding. A direct call to a finalizer, such as by the owner of a refused
frame, has no executor unwind boundary. A panic that reaches the worker loop stops that worker.
These catches apply to unwinding panics, including a second unwind while the executor drops a
custom panic payload. A process abort is fatal.

### What the Caller Must Still Uphold

1. **Synchronize state shared across frames.** State shared by unordered frames, different routing hashes or outside threads needs atomics or queues.
2. **Handle refusals.** When an offer or submission returns `Err(frame)` or `Err(Refused { error, then, buf })`, nothing was queued or started. You own the returned value again.
3. **Drain before closing a lattice.** Complete all sources, then close with [`ControlPlaneLattice::close_gracefully(bound)`](../../euhedral-core/src/control_plane/lattice.rs), which waits up to `bound` for the lattice to drain. Frames still buffered at `close` or `clear` are dropped without a finalizer.
4. **Release guards promptly.** Drop a [`QuantumRef`](../../euhedral-graph/src/stage_graph.rs) once no downstream quantum needs it. A leaked reference blocks retirement.
5. **Keep finalizers short and non-blocking.** `do_finally` and `do_finally_with_error` run on the worker that ran `execute`, or on the thread that canceled or refused the frame. Never drop a GPU `Stream` submitter inside a frame or finalizer.
6. **Keep locks off the hot path.** Take no blocking lock in `Frame::execute`, finalizers or `LatticeSource::{request, pull}`. See [`../internals/concurrency/lock-policy-and-hot-scope.md`](../internals/concurrency/lock-policy-and-hot-scope.md).

## Core Invariants

1. **One owner per frame.** Whoever holds a `FrameBox` owns the frame. Frame fields need no synchronization.
2. **One thread in a source.** At most one thread at a time is inside a `LatticeSource`'s `pull` or `request`. Lifecycle calls (`complete`, `clear`, cancellation) may come from any thread and take effect on the next entry.
3. **`request` carries the work.** A source must push all ready work through `request`; `pull` is an optional fast path.
4. **Per-hash order.** Ordered frames (`header.is_ordered()`) that share a routing hash execute one at a time, in offer order, and are never stolen.
5. **Routing policy is binding.** `RoutingPolicy` (`Anywhere`, `SocketLocal`, `CacheLocal`) and the ordered flag hold for routing, direct pulls and stealing.
6. **No locks on the hot path.** Per-frame, per-request and per-offer paths never block or take a lock.
7. **No background completion threads.** `AsyncIo`, `Moves` and `DeferredCalls` run on the workers. Calls that block the caller are limited to setup and teardown: GPU module loading and GPU stream and graph drop. Windows path operations run on the OS thread pool.
8. **Exactly-once finalization.** Every frame handed to an executor or refused by a lattice hop gets `do_finally` or `do_finally_with_error` once. Two exceptions: frames dropped by `ControlPlaneLattice::clear` or close, and GPU buffers deliberately leaked so the device never touches freed memory.

## Deterministic Routing Keys (`euhedral-hashing`)

Routing keys come from [`euhedral-hashing::hasher_api`](../../euhedral-hashing/src/hasher_api.rs). Hashes depend only on the input bytes and seed, on every architecture.

| Function | Behavior & Contract |
|---|---|
| `hash_bytes(data)` / `hash_bytes_with_seed(data, seed)` | 64-bit XXH64 over raw bytes. Default seed is `BASE_SEED` (`0x9e37_79b9_7f4a_7c15`); passing seed `0` produces standard XXH64. |
| `hash_str(s)` / `hash_str_with_seed(s, seed)` | Hashes UTF-16LE code units of `s` (matching Java `String` hashing). |
| `hash_f64s(vals)` / `hash_f64s_with_seed(vals, seed)` | Hashes raw little-endian IEEE-754 bits of `&[f64]`. |
| `hash_bytes_pair(a, b)` / `hash_str_pair(a, b)` | Order-sensitive composite key hashing: hashes `b` seeded with the hash of `a` (`hash_str_with_seed(b, hash_str(a))`). |
| `combine(h1, h2)` | Order-sensitive 64-bit hash combiner (`combine(1, 2) != combine(2, 1)`). |
| `mix(h)` / `mix_with_zero_check(h)` | Standalone 64-bit XXH64 avalanche step. `mix_with_zero_check` substitutes `BASE_SEED` whenever the output would be `0` (so a randomized routing hash never equals `id_hash`). |
| `mix32(h)` / `mix32_with_zero_check(h)` | `const fn` bijective 32-bit XXH32 avalanche mixer (`mix32(0) == 0`). `mix32_with_zero_check` maps `0` to `BASE_SEED32` (`0x9E37_79B9`). |
