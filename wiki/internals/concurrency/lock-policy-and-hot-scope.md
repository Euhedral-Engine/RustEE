# Lock Policy & HotScope

Every synchronization site in library code falls into one of two categories:

- **Hot (including periodic ticks):** Code reachable per frame, per `pull`, per `request`, per `offer`, per I/O or device completion, or on the periodic utilization/topology control loop (`ResourceMonitor` evaluation, `LatestValueDispatcher`, `TopologyMapper::update`, `ControlPlaneLattice::update`, `ControlPlaneShard::update`). Hot paths take **no locks**, wait on no peer thread, spawn no threads, and do not park.
- **Lifecycle:** Cold transitions -- startup, shutdown/close/drop, `ControlPlaneLattice::clear`, source/receiver attach and detach, topology rebalance, `Lake` busy-period attach/idle-detach, and build-time GPU module compilation. Lifecycle paths may lock state using [`LifecycleMutex`](../../../euhedral-data-structures/src/sync/lifecycle.rs) or [`LifecycleRwLock`](../../../euhedral-data-structures/src/sync/lifecycle.rs).

## What Counts as Forbidden vs. Permitted on Hot Paths

| Mechanism | Permitted on Hot Path? | Rationale |
|---|---|---|
| `std::sync::{Mutex, RwLock, Condvar, Barrier, mpsc::*}` | **No** | Disallowed across all library sources by [`clippy.toml`](../../../clippy.toml). |
| `parking_lot::*`, `spin::*`, `lock_api::*` | **No** | Preemptively disallowed in [`clippy.toml`](../../../clippy.toml) (`allow-invalid = true`). |
| `LifecycleMutex` / `LifecycleRwLock` | **No** (Cold only) | Aborts the process in debug builds if acquired while `HotScope::active()` is true. |
| CAS retry loops (e.g., atomics, planner budgets, `RESIZING` in `queues/core.rs`) | **Yes** | Lock-free progress or bounded chunk-link handoff inside the concurrent queue. |
| Try-claims (`ClaimCell::try_claim`, `SourceCell::try_enter`, `ChunkPool`, `try_lock_consumers`) | **Yes** | Single `compare_exchange` that returns `None` immediately on contention instead of waiting. |
| Seqlock reader retry (`FlowStats` in [`metrics/flow.rs`](../../../euhedral-core/src/metrics/flow.rs)) | **Yes** | Writer never waits; reader retries only when racing an active cycle-end stat publication. |
| Initialized `OnceLock::get` / `LazyLock` | **Yes** (if init is cold) | Initialization must occur at startup/attach/engine-open; steady-state `get()` is a single `Acquire` load. |
| Non-blocking kernel polls (`io_uring_enter` w/o wait, `epoll_wait(..., 0)`, `GetQueuedCompletionStatusEx(..., 0)`) | **Yes** | Zero-timeout syscalls never block on peer threads or I/O readiness. |
| Worker idle parks (`fragment.rs`) & `LatticeHotReceiver` backoff | **Tagged `JAVA-BACKOFF`** | Only when a worker found zero work (`IdlePolicy`) or inside upstream's explicit `SpinWait` receiver contract. |

## `LifecycleMutex`, `LifecycleRwLock`, and `HotScope`

[`euhedral-data-structures/src/sync/lifecycle.rs`](../../../euhedral-data-structures/src/sync/lifecycle.rs) is the sole library file permitted to wrap `std::sync::Mutex` and `std::sync::RwLock`:

- **Poison recovery:** Both `LifecycleMutex` and `LifecycleRwLock` unwrap `PoisonError::into_inner` on `lock`, `try_lock`, `read`, `write`, `get_mut`, and `into_inner` so a panicking frame or task never cascades poison panics into teardown or rebalance paths.
- **Per-thread hot-scope depth (`HotScope`):**
  - `HotScope::enter() -> HotGuard` increments a thread-local `DEPTH: Cell<u32>` in `cfg(debug_assertions)` builds (and is a zero-cost no-op in release builds). Workers enter a `HotScope` around cycle execution, offers, and polls.
  - `HotScope::leave() -> ColdGuard` saves and zeroes `DEPTH` for the guard's lifetime, suspending hot scopes when a hot thread legitimately crosses into a cold lifecycle transition -- for example, `Lake::offer` triggering first-unit `attach()`, `Views::free` retiring a cell, or the last reader dropping a retired `RoutingState` generation.
- **Immediate abort on violation (not `panic!`):** If `LifecycleMutex::{lock, try_lock}` or `LifecycleRwLock::{read, write}` is called while `HotScope::active()` is `true` in a debug build, `HotScope::report_default` writes `"lifecycle lock taken inside a hot scope, at <file:line:col> (thread ...)"` directly to `stderr` (bypassing test stdout/stderr capture) and calls `std::process::abort()`. Using `abort()` prevents `AbstractExecutor::run`'s `catch_unwind` from swallowing the violation as an ordinary frame failure.
- **Testing violations intentionally:** Debug tests can install a process-wide callback via `HotScope::install_violation_hook(fn(&'static Location<'static>)) -> ViolationHookGuard`. Hooks must filter for their own expected `file!()` and forward any unexpected location to `HotScope::report_default(at)` so real bugs on background threads still abort.

## Compile-Time and Scanner Enforcement

Two layers enforce the lock policy mechanically:

1. **`clippy.toml`:** Root [`clippy.toml`](../../../clippy.toml) (mirrored in crate-specific `clippy.toml` files in `euhedral-graph`, `euhedral-io`, and `euhedral-gpu`, which add `std::fs::*`, `std::net::*`, and `std::thread::spawn` bans) flags `clippy::disallowed_types` and `clippy::disallowed_methods` across `--all-targets -D warnings`.
2. **[`euhedral-core/tests/lock_scanner.rs`](../../../euhedral-core/tests/lock_scanner.rs):** Scans `<member>/src/**/*.rs` for every workspace member in `Cargo.toml` (stripping `#[cfg(test)]` inline modules and skipping `tests.rs` / `testing.rs` files while preserving exact line numbers) and enforces four rules:
   - **Every `#[allow(clippy::disallowed_types)]` or `#[allow(clippy::disallowed_methods)]` must carry a validated `reason = "..."`:**
     - `reason = "LIFECYCLE(<id>)..."` where `<id>` is an existing row `| <id> |` in [`docs/superpowers/specs/2026-10-28-lock-free-hot-path-audit.md`](../../../docs/superpowers/specs/2026-10-28-lock-free-hot-path-audit.md), OR
     - `reason = "JAVA-BACKOFF..."` on `clippy::disallowed_methods` **only** (never valid for `disallowed_types`).
     - Test-only `#![cfg_attr(test, allow(...))]` attributes and file-level `#![allow(...)]` on the two `EXEMPT_FILES` (`euhedral-data-structures/src/sync/lifecycle.rs` and `euhedral-gpu/src/fake/mod.rs`) are the only exemptions.
   - **No `lock!(...)` macro invocations** anywhere in library code (which would hide lock operations from Clippy).
   - **No `type` aliases naming `Mutex`, `RwLock`, `Condvar`, `Barrier`, `Sender`, `SyncSender`, or `Receiver`** (because Clippy checks the alias definition once rather than every use site).
   - **Total lock-freedom on `StageGraph`:** [`euhedral-graph/src/stage_graph.rs`](../../../euhedral-graph/src/stage_graph.rs) and [`euhedral-graph/src/take_all.rs`](../../../euhedral-graph/src/take_all.rs) (`LOCK_FREE_FILES`) may not contain the identifier `lock` or any lock type name anywhere in non-comment tokens -- not even `LifecycleMutex`.
