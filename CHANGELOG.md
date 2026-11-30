# Changelog

Changes to the lattice's execution model, newest first. Each entry says what changed, why, how to use it, its exact
semantics and the tests that pin it.

## Workspace lock scanner refactor and current-state lock policy docs (`euhedral-core` tests, Bazel, CI, docs) (2026-11-30)

**What.** Renamed `euhedral-core/tests/hot_fix_ratchet.rs` to `euhedral-core/tests/lock_scanner.rs`, removed the obsolete `HOT-FIX` tag counting and per-file `lock!` row table machinery, updated `[package.metadata.bazel.test.lock_scanner]` in `euhedral-core/Cargo.toml` and regenerated `euhedral-core/BUILD.bazel`, updated the twin CI workflows (`.gitea/workflows/ci.yml`, `.github/workflows/ci.yml`) and CI script tests (`scripts/ci/test_workflow_twins.py`, `scripts/ci/test_affected.py`), updated `clippy.toml` comments, `GLOSSARY.md`, `euhedral-data-structures/GLOSSARY.md`, and `docs/design/bazel.md` to describe the current lock-free policy, and replaced two non-ASCII arrows in `euhedral-hardware-utils/README.md` with ASCII (`->`, `<->`).

**Why.** The workspace hot path takes no locks, so the transitional `HOT-FIX(<id>)` tag counter and per-file `lock!` row-table machinery were dead code and the surrounding docs and CI step names still described an active migration. Simplifying the integration test into a workspace lock scanner and aligning comments, docs, Bazel metadata, and CI removes the stale abstractions without changing any library source or behavior.

**How to use.** Run `cargo test -p euhedral-core --test lock_scanner` (or `bazel test //euhedral-core:lock_scanner_test`) to verify every workspace library source against the lock policy. No library APIs or runtime behavior changed.

**Semantics.**
- `lock_scanner` scans every workspace member's library sources (`<member>/src/**/*.rs`, excluding test-only modules) and verifies that:
  - every `#[allow(clippy::disallowed_types)]` or `#[allow(clippy::disallowed_methods)]` begins its reason with `LIFECYCLE(<id>)` (matching a finding row in the audit) or, for methods only, `JAVA-BACKOFF`, or is a test-only `cfg_attr`, or is a file-level allow on `EXEMPT_FILES`; any other tag (including `HOT-FIX(...)`) is rejected;
  - no library source calls the `lock!` macro;
  - no library type alias names a disallowed lock, wait, or channel type;
  - `LOCK_FREE_FILES` (`euhedral-graph/src/stage_graph.rs`, `euhedral-graph/src/take_all.rs`) name no lock types or `lock` identifier.

**Tests.**
- `euhedral-core` (`tests/lock_scanner.rs`): `every_member_with_a_src_directory_is_scanned_in_the_real_manifest`, `a_member_under_tools_is_walked`, `the_member_parser_reads_every_spelling_it_accepts_and_refuses_the_rest`, `no_library_source_calls_the_lock_macro`, `lock_sites_are_found_however_they_are_spelled`, `the_stage_graph_path_names_no_lock`, `code_words_skip_comments`, `every_disallowed_allow_is_explained_and_no_alias_hides_a_lock`, `the_scan_finds_what_it_looks_for` (verifying `HOT-FIX(C4)` is rejected), `library_code_after_an_inline_test_module_is_still_scanned`, and `the_audit_names_findings_by_row`.
- `scripts/ci`: `test_workflow_twins.py` (`test_the_lock_scanner_runs_when_any_crate_changes`) and `test_affected.py`.

## Lock-free control-plane ticks and task pool (`euhedral-core`, CI) (2026-11-30)

**What.** Removed the last five hot-path locks in `euhedral-core` (`C16`, `C17`, `C18`, `C19`, `C20`) across `TaskPool`, `ControlPlaneLattice`, and `ControlPlaneShard`, added an internal single-slot latest-wins hand-off mailbox (`euhedral-core/src/internal/mailbox.rs`), locked `euhedral-core/tests/hot_fix_ratchet.rs` at zero `HOT-FIX` tags and zero `lock!` sites across all library sources (`there_are_no_hot_fix_tags` and `there_are_no_lock_macro_sites`), added a zero-allocation tick integration test (`euhedral-core/tests/shard_tick_alloc.rs`), and wired `internal::mailbox::tests::` into `scripts/ci/miri-shards.json`.

**Why.** `TaskPool` previously queued jobs through an `mpsc::channel` guarded by two `Mutex`es; `ControlPlaneLattice::update` acquired a close `RwLock`, a serialization `Mutex`, and a `State` `Mutex` on every utilization tick; and `ControlPlaneShard::update` locked its `State` `Mutex` and allocated a fresh `Vec` of clone `Arc`s on every socket tick. Replacing each with lock-free queues, claims, atomics, a single-slot cold-to-hot clone hand-off mailbox, and cold `LifecycleMutex`es removes all locks and per-tick clone-list allocations from `euhedral-core`'s control-plane ticks without introducing shared-state pull primitives.

**How to use.** No public API changes. `ControlPlaneLattice`, `ControlPlaneShard`, and `TaskPool` preserve their existing lifecycle, shutdown, reset, rebalance, and refusal semantics.

**Semantics.**
- `Mailbox<T>` (`euhedral-core/src/internal/mailbox.rs`) transfers sole ownership of one boxed value per slot: `replace` / `replace_seq_cst` swap in a new box and drop any superseded one, `take` avoids an atomic read-modify-write when empty and unboxes the value on hand-off, and `Drop` frees any undrained value.
- `TaskPool` queues tasks in an unbounded chunk-pooled `MpscQueue<Task>` whose single consumer lives inside a `ClaimCell<Consumer<Task, Single>>` paired with a `needs_poll: AtomicBool` Dekker flag, tracks `CLOSED_BIT | active_submits` in one `AtomicU64`, and tracks per-worker `OnceLock<Thread>` handles and `parked: AtomicBool` flags in a fixed `Box<[WorkerSlot]>`. `execute` refuses once `CLOSED_BIT` is set by returning `Err(Box::new(task))` untouched, sets `needs_poll` with `SeqCst` after `offer`, decrements `active_submits`, and wakes one parked worker (or all workers when the last in-flight submit finishes after `shutdown`). Workers clear `needs_poll` before polling under the consumer claim, re-set `needs_poll` and chain-wake a peer when more work remains or arrived during the poll, signal `needs_poll` and re-check `try_claim()` before parking on consumer contention, and exit only once `closed && active_submits == 0 && jobs.is_empty()` under the consumer claim.
- `ControlPlaneLattice` guards in-flight updates and shard update tasks with `UpdateGate` (`AtomicU64` packing `CLOSED | RESETTING | in_flight` plus cold `LifecycleMutex<Vec<Thread>>` waiters; the hot path touches no lock and leaves `HotScope` only on the one-shot wake when the last in-flight update exits during `close` or `clear`), serializes updates through `ClaimCell<UpdateState>` (returning immediately without blocking or queuing if another update is already in flight), mirrors `primed`, `rebalancing`, and `version` in atomics, keeps `handles` and `active` in `LifecycleMutex<LifecycleState>` while updating `UpdateState::active` directly from `handle_system_topology_change`, and caches the last `EffectiveSystemTopology` so unchanged steady-state ticks skip `effective_topology()`.
- `ControlPlaneShard` keeps cold lifecycle state in `LifecycleMutex<State>`, exposes atomic `started`, `primed`, `rebalancing`, `version`, `cores_to_drain`, and `active_core_count`, and drives steady-state `update` ticks from `tick_view: ClaimCell<Box<[(usize, ObjectClone)]>>` fed by the cold-to-hot `pending_clones` mailbox with zero lifecycle locks and zero heap allocations (returning immediately without blocking or queuing if another steady-state tick already holds `tick_view`). Cold restarts inside `update_clone` leave `HotScope`, and `stop` claims `tick_view` inside `self.state.lock()` to clear `tick_view` and `pending_clones` (dropping the previous clone slice after releasing the lock) while relying on the `SeqCst` Dekker re-check on `pending_clones` when an in-flight tick holds the claim.

**Tests.**
- `euhedral-core` (`internal::mailbox::tests::*`, added to Miri): `empty_mailbox_takes_none_and_reports_empty`, `replace_and_take_transfer_ownership_and_drop_superseded_values_once`, `drop_frees_an_undrained_value_exactly_once`, `concurrent_writers_and_single_consumer_drop_every_value_exactly_once`.
- `euhedral-core` (`internal::task_pool::tests::*`): `jobs_from_4_submitters_each_run_once`, `idle_pool_wakes_and_runs_new_job`, `shutdown_runs_queued_jobs_and_refuses_later_submissions`, `concurrent_submissions_racing_shutdown_either_run_once_or_are_returned`, `contended_consumer_claim_never_strands_submitted_tasks`.
- `euhedral-core` (`control_plane::lattice::tests::*`): `ticks_take_no_lifecycle_lock_inside_a_hot_scope`, `contended_lattice_update_returns_without_blocking`, `concurrent_updates_and_close_drain_cleanly_without_deadlock`, `concurrent_updates_and_clear_wait_for_in_flight_update_and_resume`.
- `euhedral-core` (`control_plane::shard::tests::*` and `tests/shard_tick_alloc.rs`): `shard_ticks_take_no_lifecycle_lock_inside_a_hot_scope`, `shard_ticks_take_no_lock_and_allocate_nothing`, `drop_frees_undrained_pending_clones_without_leaking`, `contended_update_returns_without_blocking`, `close_while_tick_holds_claim_drops_cached_clones_on_release`, `stop_clears_tick_view_and_pending_clones_and_restart_delivers_ticks`.
- `euhedral-core` (`tests/hot_fix_ratchet.rs`): locked at zero (`there_are_no_hot_fix_tags`, `there_are_no_lock_macro_sites`; `HOT_FIX_TAGS` and `LOCK_MACRO_SITES` removed).

## Lock-free tick path in `ResourceMonitor` and `TopologyMapper` (`euhedral-hardware-utils`, CI) (2026-11-30)

**What.** Removed the remaining six hot-path locks in `euhedral-hardware-utils`:
- `ResourceMonitor` lifecycle (`euhedral-hardware-utils/src/monitor/mod.rs`): gave `MonitorState` explicit `#[repr(u8)]` discriminants (`0..=5`) and replaced `Mutex<Lifecycle>` and `Condvar` with a packed `AtomicU64` (state, `coalesced_read`, `reset_counters`, `poller_alive`, and in-flight evaluation count), a `OnceLock<Thread>` poller handle woken with `unpark`, `park`/`park_timeout` on the poller thread, and a cold `LifecycleMutex<Vec<Thread>>` waiter list touched only during shutdown.
- `ResourceMonitor` evaluation and latest utilization (`euhedral-hardware-utils/src/monitor/mod.rs`): replaced `Mutex<Evaluation>` with `ClaimCell<Evaluation>` (coalescing contending evaluations without waiting, with an unwind-safe `EvaluationGuard` and consuming `reset_counters` only after winning the claim) and replaced `Mutex<Option<Arc<HardwareUtilization>>>` with a single-slot `AtomicPtr<Arc<HardwareUtilization>>` mailbox drained into a cold `LifecycleMutex<Option<Arc<HardwareUtilization>>>` cache by `utilization()`, with `Drop` cleanup on `Shared`.
- `system_snapshot` (`euhedral-hardware-utils/src/monitor/mod.rs`): replaced the process-wide `OnceLock<Option<Mutex<Box<dyn SystemSnapshotProvider>>>>` with a lazily initialized thread-local provider (`RefCell` with fallback during thread-local teardown).
- `TopologyMapper` (`euhedral-hardware-utils/src/topology/mapper.rs`): replaced `Mutex<Vec<u64>>` and `RwLock<Arc<EffectiveSystemTopology>>` with a monotonic sequence counter, an `AtomicPtr<PendingUpdate>` slot updated via exclusive-ownership `swap` so the greatest sequence wins without dereferencing shared raw pointers, a `ClaimCell<DrainState>` single-owner drain loop holding the authoritative `current` snapshot privately and releasing with `release_seq_cst`, a single-slot `AtomicPtr<Arc<EffectiveSystemTopology>>` publication mailbox drained into a cold `LifecycleMutex<Arc<EffectiveSystemTopology>>` cache by `effective_topology()`, a wait-free `global_version: AtomicU64` read directly by `global_version()`, and `Drop` cleanup for both `pending` and `latest_pending`.
- Removed `H1`, `H2`, `H3`, `H4`, `H6`, and `H7` from `euhedral-core/tests/hot_fix_ratchet.rs` and added the `hardware-utils: topology mapper and monitor mailbox` shard to `scripts/ci/miri-shards.json`.

**Why.** Periodic monitoring ticks, legacy `system_snapshot` calls, and effective-topology updates previously acquired standard `Mutex`/`RwLock`/`Condvar` primitives on the tick path. Moving the tick path onto packed atomics, `ClaimCell`, thread-local legacy snapshot state, and single-slot atomic pointer mailboxes keeps every tick and `TopologyMapper::global_version()` read lock-free while keeping snapshot cloning on cold `LifecycleMutex` paths without adding shared-state pull primitives.

**How to use.** No public API changes. `ResourceMonitor` ticks, `system_snapshot`, `TopologyMapper::update`, `TopologyMapper::update_from`, and `TopologyMapper::global_version` take no locks and are safe inside a `HotScope`. `ResourceMonitor::utilization` and `TopologyMapper::{effective_topology, effective_cpus, effective_socket_topology}` are cold reads that drain the latest snapshot under a `LifecycleMutex`.

**Semantics.**
- `ResourceMonitor` packs `MonitorState` (`0..=5`), `coalesced_read`, `reset_counters`, `poller_alive`, and the in-flight evaluation count into one `AtomicU64`. `begin_close` atomically moves any non-closing state to `Closed` when no evaluation is in flight or to `Closing` otherwise; `end_evaluation` atomically moves `Closing` to `Closed` when the last evaluation finishes and wakes cold shutdown waiters after leaving any active `HotScope`.
- `start()` from `Stopped` transitions to `Running` lock-free and unparks the poller; cold first-time startup from `New` serializes thread spawning under `poller: LifecycleMutex<Option<JoinHandle<()>>>`.
- Contending on-demand evaluations in `utilization()` coalesce when `evaluation.try_claim()` returns `None` and return the last published value without blocking. `reset_counters` is cleared only after a tick wins the evaluation claim.
- In both `ResourceMonitor` and `TopologyMapper`, only the `ClaimCell` holder swaps boxes into `latest_pending` (`AcqRel`) and only the cold `LifecycleMutex` holder swaps `null` out (`AcqRel`), so cached snapshots advance monotonically with zero ABA, zero aliasing, and zero leaks (including on `Drop`).
- `TopologyMapper::apply` swaps the new snapshot into `latest_pending` (`AcqRel`) before advancing `global_version` via `fetch_max(new_version, Release)`, and `TopologyMapper::effective_topology` advances `global_version` via `fetch_max(published.global_version, Release)` under `published` whenever it drains a snapshot from `latest_pending`, so `global_version()` (`Acquire`) and `effective_topology()` are mutually monotonic in both directions.

**Tests.**
- `euhedral-hardware-utils` (`monitor::tests`): `monitor_state_discriminants_round_trip`, `stop_and_start_while_polling_never_lose_a_transition`, `close_racing_an_in_flight_evaluation_waits_until_evaluation_finishes`, `an_on_demand_read_during_a_tick_returns_the_last_value_without_waiting`, `utilization_mailbox_publishes_replaces_and_drains_without_leaking`, `utilization_reads_during_ticks_see_a_whole_value`, `ticks_take_no_lock_inside_a_hot_scope`, `evaluation_during_tls_teardown_does_not_leak_count_or_wedge_close`, `resource_monitor_is_send_and_sync`.
- `euhedral-hardware-utils` (`topology::mapper::tests`): `updates_from_4_threads_publish_the_greatest_sequence_last`, `stale_sequence_arriving_after_newer_publication_is_ignored`, `global_version_is_consistent_with_effective_topology_under_concurrent_updates`, `effective_topology_advances_global_version_when_draining_latest_pending`, `drop_frees_undrained_pending_and_latest_pending_without_leaking`, `update_and_global_version_take_no_lock_inside_a_hot_scope`, `mapper_is_send_and_sync`.
- `euhedral-core` (`hot_fix_ratchet`): all checks pass with `H1`, `H2`, `H3`, `H4`, `H6`, and `H7` removed.
- `scripts/ci/miri-shards.json`: added `hardware-utils: topology mapper and monitor mailbox` (`seeds: 4`).

## Lock-free io_uring hot path and non-quadratic backlog (`euhedral-io`, `euhedral-core` ratchet, CI) (2026-11-30)

**What.** Removed all remaining hot-path mutexes and the `lock!` macro from the Linux/Android `io_uring` engine (`euhedral-io/src/uring.rs`, `euhedral-io/src/lib.rs`), replaced its `VecDeque` backlog with an indexed FIFO/min-heap backlog (`euhedral-io/src/uring/backlog.rs`), introduced a lock-free chunked generation-tagged operation slab (`euhedral-io/src/uring/ops.rs`), updated `euhedral-core/tests/hot_fix_ratchet.rs` (removing `I3`, `I4`, `I5`, `I6`, `S6a` and emptying `LOCK_MACRO_SITES`), added a Miri shard for `uring::ops::tests::` in `scripts/ci/miri-shards.json`, and updated affected rustdoc and `euhedral-io/README.md`.

**Why.** The `io_uring` engine previously guarded its ring list (`Uring::rings`), submission side (`Ring::sq`), completion hand-off (`Ring::cq`), and active operation table (`Ring::ops`) with `Mutex`es, cloned `Vec<Arc<Ring>>` on every poll, and performed linear scans over `Queue::backlog` when canceling waiting operations or expiring passed time limits. Replacing each structure with the workspace's lock-free primitives and indexed collections removes all hot-path locking and polling allocations while eliminating quadratic backlog work.

**How to use.** No public API changes. `AsyncIo` preserves its non-refusing submission, cancellation, time-limit, short-piece resubmission, and error contracts identically.

**Semantics.**
- `Uring::rings` is a fixed `Box<[OnceLock<Arc<Ring>>]>` table paired with an `AtomicUsize` count. `Uring::ring` builds the kernel `IoUring` before reserving a slot with `try_update`, so a failed setup never consumes or strands a slot and `ring_count` never overshoots `MAX_RINGS`; `Uring::poll` walks `0..ring_count.min(MAX_RINGS)` skipping unset slots with zero allocations.
- `Ring::sq` is a `ClaimCell<Queue>` drained through `Ring::incoming` (`MpscQueue`) using a Dekker-paired `Ring::needs_flush` (`AtomicBool`). Producers set `needs_flush` via `swap(true, SeqCst)` only after `incoming.offer` returns (and `Uring::poll` signals `request_flush` after freeing `in_kernel` slots); the `sq` claimant clears `needs_flush` via `swap(false, SeqCst)` before `drain_incoming()`, releases `sq` via `ClaimGuard::release_seq_cst()`, and loops only if `needs_flush.load(SeqCst)` is `true`, so a producer paused between reserving and publishing a queue slot never causes spinning.
- `Ring::cq` is a `SourceCell<Consumer<Ended, Single>>` enforcing single-poller access to unsubmitted endings and `completion_shared`.
- `Ring::ops` is a lock-free chunked `OpSlab<Op>` whose 64-bit state word packs `State` (`Idle = 0`, `Issuing = 1`, `InFlight = 2`, `Busy = 3`), a one-shot `CANCELLED` bit, a 29-bit `piece` counter, and a 32-bit `generation`. Submission and short-piece resubmission prepare each item before entering `Issuing` and finish via `finish_issue(generation, piece)`, handing deferred cancels directly behind the piece; `take_busy` accepts `Issuing | InFlight` so completions that race ahead of `finish_issue` never appear stray, while stale `finish_issue` calls ignore mismatched pieces. Dropping `OpSlab` leaks active operation payloads while freeing idle chunk shells.
- `Backlog` stores waiting operations in a `Slab` linked in FIFO order via `ListHead`/`ListLink`, indexes waiting slots directly for `O(1)` unsubmitted cancellation (verifying full `user_data` generation), and tracks deadlines in an `IndexedHeap<u64>` (`O(1)` peek, `O(K log B)` expiry).

**Tests.**
- `euhedral-io` (`tests/uring_poll_alloc.rs`): `polling_multiple_rings_allocates_nothing` proves 0 heap allocations across 1,000 polls over 4 rings while keeping all 4 submitting threads alive until after reaping (fails on the prior mutex-cloned ring list with 1,000 allocations).
- `euhedral-io` (`uring::ops::tests::*`, added to Miri): `word_state_discriminants_and_fields_round_trip`, `chunk_geometry_covers_slots_contiguously`, `alloc_reuse_bumps_generation_and_stale_tokens_are_ignored`, `cancel_during_issuing_defers_and_stale_finish_issue_does_not_clobber_next_piece`, `cancel_during_busy_prevents_resubmit`, `full_slab_returns_none_until_a_slot_is_completed`, and `concurrent_submit_reap_resubmit_and_cancel_linearizes_every_op`.
- `euhedral-io` (`uring::backlog::tests::*`): `cancel_in_backlog_removes_target_and_preserves_fifo_order`, `stale_cancel_does_not_cancel_newer_generation_in_same_slot`, and `large_backlog_cancel_and_limit_expiry_remove_exact_entries_without_scanning`.
- `euhedral-io` (`uring::tests::*`): `ring_table_never_overshoots_max_rings_and_skips_uninitialized_slots`, `large_backlog_cancels_and_limit_expiries_complete_once_each`, `concurrent_multi_thread_submit_cancel_short_piece_and_limits_race_reap`, `flush_waiting_exits_without_spinning_when_incoming_has_unpublished_slot`, `flush_waiting_handoff_drains_item_offered_while_sq_is_claimed`, and `request_flush_after_freeing_in_kernel_hands_off_backlog_to_sq_holder`.
- `euhedral-core` (`tests/hot_fix_ratchet.rs`): all 15 ratchet tests pass with `I3`, `I4`, `I5`, `I6`, `S6a` removed and `LOCK_MACRO_SITES` empty.

## Amortized `O(1)` connection read cursor, allocation-free HTTP writer, logarithmic Windows slab lookup, and positional collection reuse (`euhedral-net`, `euhedral-io`) (2026-11-30)

**What.**
- Replaced per-message `Vec::drain(..used)` in `euhedral-net/src/connection.rs` (`Conn::parse_loop`) with an encapsulated `ReadBuf` holding a forward `head` cursor alongside the backing `Vec<u8>`.
- Eliminated the three per-message `format!` heap allocations in `euhedral-net/src/write.rs` (`push_headers`, `push_status_line`, and `write_request`) using a stack base-10 ASCII helper (`push_decimal`) and direct slice writes into `out`.
- Replaced the linear chunk scan in `euhedral-io/src/win/slab.rs` (`Slab::slot_at`) with a lock-free, address-sorted immutable snapshot chain (`IndexNode`) binary-searched in `O(log chunks)` time without dereferencing the query address.
- Consolidated `euhedral-io/src/positional.rs`'s private `MinHeap`, `Link`, `ListHead`, and slab free-list storage onto `euhedral_data_structures::collections::{IndexedHeap, ListHead, ListLink, Slab}`, removing `deadline_pos`/`backoff_pos` tracking fields from `Op`.

**Why.** Draining the prefix of a connection's receive buffer after every parsed head or request shifted the remaining pipelined bytes on every step (`O(B^2)` total moves for many pipelined messages). Formatting status lines, request lines, and `Content-Length` headers via `format!` allocated temporary `String`s on every written HTTP message. Looking up Windows `OVERLAPPED` record addresses in `Slab::slot_at` scanned every installed chunk linearly (`O(chunks)` per completion packet). Finally, `positional.rs` maintained private duplicates of collections already provided by `euhedral-data-structures`.

**How to use.** No public API changes. Existing `euhedral-net` server/writer and `euhedral-io` APIs behave identically on the wire and across platforms.

**Semantics.**
- `ReadBuf::advance(used)` advances `head` in `O(1)`, clears the backing buffer without shifting when `head == bytes.len()`, and compacts with `copy_within` + `truncate` only when at least half of the backing buffer has been consumed (`head >= remaining`). `ReadBuf::extend_from_slice` also compacts in place before reallocating when the existing capacity fits `remaining + data.len()` and `head * 2 >= remaining`, keeping total shifted bytes amortized `O(1)` per byte consumed. `ReadBuf::reset` releases the buffer on connection finalization.
- `write_response`, `write_response_head`, `write_chunked_head`, and `write_request` append exact HTTP/1.1 bytes directly into `out` with zero temporary heap allocations; pre-sized `out` buffers undergo zero reallocations.
- `win::slab::Slab::install` publishes each new chunk's `[base, end)` span into an immutable, address-sorted `IndexNode` snapshot via `compare_exchange` before setting the chunk's `indexed` flag (`Release`), guaranteeing linearizable visibility to concurrent `slot_at` calls (`Acquire`) once `alloc` returns. `Slab::drop` frees every snapshot in the `prev` chain while preserving the existing leak-on-in-flight chunk contract and `OVERLAPPED` pointer stability.
- `positional.rs` delegates deadline/backoff heaps and intrusive wait/due lists to `euhedral-data-structures::collections`, preserving all epoll readiness, cancellation, deadline, and backoff semantics.

**Tests.**
- `euhedral-net`: `connection::tests::{read_buf_pipelined_parsing_shifts_linearly_and_yields_all_requests, read_buf_incremental_reads_match_across_chunk_sizes_with_amortized_linear_shifts, read_buf_extend_compacts_before_reallocating_when_capacity_suffices, read_buf_exact_consumption_and_reset_avoid_shifting}`; `write::tests::{push_decimal_formats_boundary_values_without_leading_zeros, writer_formats_edge_statuses_large_content_lengths_and_preserves_presized_buffer}`; `tests/server.rs::many_pipelined_requests_are_answered_in_order`.
- `euhedral-io`: `win::slab::tests::{slot_at_finds_boundaries_and_rejects_invalid_addresses_across_many_chunks, lookup_range_searches_logarithmically_across_256_chunks, concurrent_alloc_and_slot_at_across_chunks_is_linearizable}` (all covered by the `io: windows slab and handle set` Miri shard).

## Eliminate quadratic resident, admission, and owner-tree scans (`euhedral-memory`) (2026-11-30)

**What.** Replaced the three quadratic hot-path and control-path scans in `euhedral-memory`:
- `Mover` (`euhedral-memory/src/tiers.rs`) now maintains preallocated per-tier [`IndexedHeap`](euhedral-data-structures/src/collections/indexed_heap.rs) instances (evictable residents per tier, spilled residents per home tier, plus per-home-tier waiting-spilled counts) inside a lock-free [`ClaimCell`](euhedral-data-structures/src/sync/claim_cell.rs) synchronized via a lock-free intrusive dirty-cell stack (`dirty_head` / `Cell::dirty_next`) and contended request handoff (`pending_evicts` / `pending_bring_back`).
- `Planner::admit` (`euhedral-memory/src/admission.rs`) now maintains stack-allocated incremental per-location `u128` running totals instead of cloning `placed` and rescanning every item on each spill and drop candidate.
- `Planner::end_owner` and `Planner::end_scope` (`euhedral-memory/src/planner.rs`) now build a one-pass intrusive child adjacency list (`first_child` / `next_sibling`) and run an iterative post-order traversal instead of recursively rescanning all owner slots at every node.

**Why.** `Mover::evict`, `Mover::bring_back`, and `Mover::give_back` previously scanned all `R` resident cells per resident evicted or brought back (`O(R)` per idle pump and `O(R^2)` across multi-resident sweeps). `Planner::admit` rescanned all `m` items and cloned `placed` on every spill and drop candidate (`O(m^2)`) and accumulated totals in `u64` without overflow protection. `Planner::end_owner` and `Planner::end_scope` recursively scanned all `n` owner slots per descendant (`O(n^2)` on deep or wide trees and prone to stack overflow on deep owner chains).

**How to use.** No public API changes. `Mover`, `Planner::admit`, `Planner::end_owner`, and `Planner::end_scope` keep their existing signatures, lock-free concurrency contracts, tie-breaking rules, and error types.

**Semantics.**
- `Mover` preallocates its per-tier `IndexedHeap`s to the mover's resident capacity so steady-state updates allocate nothing. Eviction keys `(priority, cell_index)` select the lowest-priority resident (lowest cell index on ties), and bring-back keys `Reverse((priority, cell_index))` select the highest-priority spilled resident whose home tier has free slots (highest cell index on ties). Every cell transition (`place`, `release`, `move_to`, `with`, `finish_task`, and move rollbacks) marks the cell dirty via a `SeqCst` swap handshake and CAS-pushes it onto the intrusive `dirty_head` stack (detached atomically in `drain_dirty`, reading `dirty_next` before clearing `dirty` and refreshing the heaps); contended eviction and bring-back calls hand off through the `ClaimCell` wakeup protocol without blocking or dropping work.
- `Planner::admit` updates per-location `u128` totals in `O(1)` per placement change (subtracting an item's active placement, preferred or spilled, when dropped), checks spill trials against a stack copy without cloning `placed`, caps room comparisons at `u128::from(free.saturating_add(reclaim))` so admitted byte totals never exceed `u64::MAX`, and returns `Err(Shortfall)` with `asked` saturated to `u64::MAX` if multi-item sums exceed `u64::MAX`.
- `Planner::end_owner` takes a zero-allocation single-pass fast path for leaf owners; non-leaf `end_owner` and non-empty `end_scope` build the child adjacency list in reverse slot order (sandwiched between two `Acquire` loads of each slot's generation so recycled slots are discarded without pairing stale parent/scope fields with a new generation) and run an iterative post-order teardown visiting children in ascending slot-index order in `O(n)` total time and `O(n)` heap space without recursion.

**Tests.**
- `euhedral-memory` unit tests (`tiers::tests`): `resident_index_matches_ground_truth_across_all_transitions`, `evict_and_bring_back_preserve_exact_priority_and_index_tie_breaking`, `idle_pump_evict_bring_back_and_give_back_do_not_scan_all_residents`, `contended_evict_and_bring_back_handoff_drops_no_work`, `gated_contended_handoff_and_drain_index_recheck_across_threads`, `concurrent_mark_dirty_evict_bring_back_and_give_back_preserve_invariants`.
- `euhedral-memory` unit tests (`admission::tests`): `admit_matches_exact_reference_across_spills_rollbacks_and_drops`, `admit_handles_u64_sum_overflow_without_panicking`, `admit_scales_linearly_without_quadratic_rescans`, `admit_refuses_transient_u64_overflow_without_saturating_bytes`.
- `euhedral-memory` unit tests (`planner::tests`): `end_owner_tears_down_deep_and_wide_trees_in_exact_post_order_and_linear_visits`, `end_scope_tears_down_forest_in_exact_order_and_linear_visits`, `end_owner_handles_deep_chain_without_stack_overflow`, `child_graph_discards_slot_recycled_mid_snapshot_without_ending_new_owner`.
- `euhedral-memory` integration test (`tests/planner.rs`): `admission_refuses_overflowing_item_sum_without_wrapping`.

## Constant-time hot paths in `GraphCache`, `InstancePool`, and `SpanBook` (`euhedral-gpu`) (2026-11-30)

**What.** Replaced linear and quadratic hot-path scans across three `euhedral-gpu` structures:
- `GraphCache` (`euhedral-gpu/src/graph_cache.rs`): replaced its flat `Vec<Entry<G, K>>` with a preallocated `HashMap<K, usize>` + `Slab<Entry<G, K>>` + intrusive `ListHead`/`ListLink` (from `euhedral-data-structures::collections`), adding `Hash` to `GraphCache`'s key bound (`K: Copy + Eq + Hash`, matching `SharedGraphCache`).
- `InstancePool` (`euhedral-gpu/src/instances.rs`, backing `SharedGraphCache`): replaced full-table linear scans in `take`, `reserve`, `contains`, and `len` with a lock-free set-associative table (at most 8 slots per balanced set; 1 set covering the full capacity when `capacity <= 8`) and an atomic `live` slot counter.
- `SpanBook` (`euhedral-gpu/src/spans.rs`): replaced `begin`'s linear slot scan with `IndexPool` from `euhedral-data-structures::collections`.

**Why.** `GraphCache::run` and `contains` linearly scanned all cached entries (`O(n)`), eviction shifted the vector via `remove(0)` (`O(n)`), and `GraphCache::retain` called `remove(i)` inside a loop (`O(n^2)`). `InstancePool::take`, `contains`, and `len` scanned all slots (`O(n)`), and `InstancePool::reserve` scanned all slots on each retry (`O(n^2)` worst case under contention). `SpanBook::begin` linearly scanned its span ring for a free slot (`O(n)`).

**How to use.**
- `GraphCache` keys now require `Hash` in addition to `Copy + Eq`, matching `SharedGraphCache`. All other `GraphCache`, `SharedGraphCache`, and `Stream::span_*` method signatures are unchanged.

**Semantics.**
- `GraphCache`: `contains`, hit lookup in `run`, and FIFO eviction at capacity are `O(1)` with zero steady-state allocations on warm hits; `retain` removes rejected entries in a single `O(n)` pass without allocating a scratch buffer (and without growing the preallocated `stale` list while unfreed stale graphs stay within `capacity`) and leaves the cache consistent if the predicate unwinds. On a miss when full, `run` records the new graph before evicting the oldest entry so a failed recording preserves existing entries.
- `InstancePool` / `SharedGraphCache`: total capacity is `slots.max(1)`, partitioned into `capacity.div_ceil(8)` balanced sets (every set has `1..=8` slots; capacities `<= 8` form one set with exact global LRU). Each key's 62-bit tag maps via `euhedral_hashing::hasher_api::mix` and multiply-high to its home set, bounding every `take`, `contains`, and uncontended `reserve`/eviction to at most 8 slot probes (`O(1)` independent of capacity). Eviction is per-set approximately least recently used; contended `reserve` retries at most `set_len <= 8` passes. `len()` reads an `AtomicUsize` maintained across `EMPTY <-> non-EMPTY` transitions in `O(1)` time without touching slots.
- `SpanBook`: `begin`, `end`, `closed`, and `release` all run in `O(1)` time with zero allocations after construction, preserving generation checks, `Err(Invalid)` when `StreamOptions::spans == 0`, and `Err(Busy)` when all slots are open or unread.

**Tests.** Unit tests in `euhedral-gpu`:
- `graph_cache::tests::many_entries_lookup_fifo_eviction_and_retain_preserve_order_without_leaks`, `failed_record_on_full_cache_preserves_existing_entries`, and `retain_panic_leaves_cache_consistent`.
- `instances::tests::set_partition_covers_every_slot_once_for_edge_capacities`, `take_reserve_and_contains_probe_at_most_way_slots_regardless_of_capacity`, `a_panicking_eviction_drop_returns_the_slot_empty_and_keeps_len_exact`, and `evicting_a_free_slot_and_dropping_the_reservation_unfilled_decrements_len_and_reuses_the_slot` (verifying `<= 8` probes on 512-slot and 100-slot pools, per-set LRU eviction, unwind safety during eviction drop, and exact `len()` across all transitions), plus Loom models `instances::loom_tests::loom_eviction_and_discard_keep_live_exact` and `loom_unfilled_eviction_drop_and_reclaim_keep_live_exact`.
- `spans::tests::many_spans_acquire_release_exhaust_and_wrap_generation` (256-slot exhaustion, partial release, reuse, double-release refusal, and `u32::MAX -> 0` generation wraparound).

## Remove quadratic and linear hot-path scans in `Completions`, `LaneSource`, and `StageGraph` (`euhedral-graph`) (2026-11-30)

**What.** Replaced three quadratic/linear hot-path scans in `euhedral-graph` using `euhedral_data_structures::collections` and per-stage intrusive lists:
- `Completions` (`euhedral-graph/src/completions.rs`) and `RetireCell` (`euhedral-graph/src/lanes.rs`): replaced `Lists`'s flat `VecDeque<Waiting>` and private node vector with a `Slab<EntryNode>`, intrusive doubly-linked `ListHead` / `ListLink` lists (`polled`, `deferred_polled`, `killable`, and per-chain tails), an `IndexedHeap<Instant>` for active `Waits::At` timers, and a lock-free `MpscQueue<usize>` arrival channel on `RetireNotify` so claimed `Waits::Retired` entries wake in `O(1)` without scanning unarrived cells.
- `LaneSource` (`euhedral-graph/src/lane_source/source.rs`): replaced `Inner::blocked_keys: Vec<u64>` with a preallocated `HashSet<u64>` (cleared only when non-empty per `serve`) and replaced linear `armed.iter().position(...)` in `drain_retirements` with an `O(1)` front/range check plus `O(log a)` binary search across `armed.as_slices()`.
- `StageGraph` (`euhedral-graph/src/stage_graph.rs`): linked each run's active `ExtSlot`s into per-stage intrusive singly-linked lists (`ExtSlots::stage_lists` + `ExtSlot::next_for_stage`) during `stage_externals`, so `Run::run_stage` and `Run::release_pins` visit only the stage's own external edges (`O(deg_ext(stage))`, `O(S + E)` per quantum).

**Why.**
- `Completions::reap_entered` previously removed completed heads via `VecDeque::remove(index)` (`O(N^2)` per reap for unchained completions) and scanned all waiting timers and retirement cells on every timer expiry or retirement wake (`O(N)` per wake, `O(N^2)` across staggered completions).
- `LaneSource::run_waiting` and `admit` previously searched `blocked_keys` linearly (`O(w^2)` across distinct blocked order keys), and `drain_retirements` scanned `armed` linearly when an out-of-front or self-armed retirement arrived (`O(a)`).
- `StageGraph`'s `Run::run_stage` and `Run::release_pins` previously scanned all active external edge slots of the quantum on every stage (`O(S * E)`).

**How to use.** No public API changes. `LaneSubmit::arm_retirement` continues to return strictly increasing sequence numbers (now documented and debug-asserted in `LaneSource`), and all existing `Completions`, `LaneSource`, and `StageGraph` contracts and zero steady-state allocation guarantees hold unchanged.

**Semantics.**
- `Completions` stores every waiting entry in a single `Slab<EntryNode>` tagged with a monotonic registration sequence number `seq`.
  - Active `Waits::At` timers live in `IndexedHeap<Instant>`: `next_at` refreshes in `O(1)` via `peek()`, and `reap_entered` pops only due timers (`deadline <= now`) in `O(k log T)` without examining future timers.
  - Active `Waits::Retired` entries whose `RetireCell` was claimed by this `Completions` install their slab slot index on the cell via a `SeqCst` handshake (`RetireCell::watch` / `arrive` / `unwatch`), so `arrive` pushes the slot onto the lock-free `arrived_retirements` queue before ringing `events` and `reap_entered` settles only arrived cells in `O(1)` per arrival. Cells claimed by another source or shared by a second active registration on the same source fall back to blind polling (`polled`).
  - Only `Timer` and `RetiredWatched` entries whose frame carries a kill switch (`kill_switch().is_some()`) join `killable`, preserving kill-switch cancellation at the next reap without scanning plain timers or plain retirements.
  - Due timers, arrived watched retirements, and killed entries are sorted by `seq` (`O(k log k)`, skipped for `k <= 1`) and merge-walked against `polled` so exact cross-kind registration order, immediate lane-pool release before subsequent user queries, same-scan chain promotion, panic containment, and drop finalization order are all preserved.
- `LaneSource` preallocates `blocked_keys` to `bound` at construction, clears it only when non-empty in `serve`, and resolves retirement sequence numbers in `O(1)` for front or out-of-range sequences and `O(log a)` across wrapped `VecDeque` slices otherwise.
- `StageGraph` allocates `ExtSlots::stage_lists` once per pooled `Run` (`stages.len()` entries), links external edges in FIFO order per `to_stage` during `stage_externals`, resets only touched stage heads in `unbind` and `clear_staged_externals` (`O(E)`), and traverses only `stage_lists[stage.0]` in `run_stage` and `release_pins`.

**Tests.**
- `euhedral-graph` unit tests (`completions::tests`): `completing_many_unchained_entries_in_one_reap_visits_each_entry_once_in_order`, `reap_pops_only_due_timers_without_examining_future_plain_timers`, `reap_settles_arrived_claimed_retirement_in_constant_work_without_scanning_unarrived`, `a_killed_watched_retirement_ends_at_the_next_reap_and_releases_its_chain`, `reap_preserves_cross_kind_registration_order_across_timers_retirements_and_polled`, `duplicate_retirement_cell_on_same_source_emits_both_frames_in_order`.
- `euhedral-graph` loom test (`lanes::loom_tests`): `loom_a_watch_racing_the_callback_never_loses_the_arrival`.
- `euhedral-graph` unit and integration tests (`lane_source::source::tests`, `tests/lane_source.rs`): `find_armed_seq_checks_front_bounds_and_wrapped_slices`, `many_distinct_blocked_order_keys_preserve_per_key_fifo_order`, `out_of_front_and_self_armed_retirements_pair_across_wrapped_armed_queue`.
- `euhedral-graph` unit test (`stage_graph::tests`): `external_edges_on_many_stages_visit_only_each_stages_own_edges`, plus existing zero-allocation tests (`stage_graph_alloc`, `stage_graph_alloc_threads`, `stage_graph_lane_less_alloc`, `lane_intake_alloc`).

## Remove quadratic scans in upstream scheduling, registries, routing tables, and topology normalization (`euhedral-core`, `euhedral-hardware-utils`) (2026-11-30)

**What.** Eliminated five quadratic complexity paths across `euhedral-core` and `euhedral-hardware-utils`:
- `UpstreamQueue::remove_completed_handles` and `UpstreamQueue::service` (`euhedral-core/src/flow_control/upstream_queue.rs`): individual completed handles are dropped lazily in `O(1)` as `service` visits them, `pending_request` is reconciled in `O(1)`, bulk compaction in `remove_completed_handles` runs only when dead entries reach at least the live handle count (including when zero live handles remain), and `service` reclaims remaining completed handles when `cached_up_count` reaches zero.
- `UpstreamRegistry::add_handle` (`euhedral-core/src/flow_control/registry.rs`): replaced per-attach `handles.retain(...)` with amortized compaction triggered when `handles.len()` reaches `max(2 * live, 64)` (`register_with` still compacts before seeding a new worker).
- `Table::unique_handles` (`euhedral-core/src/flow_control/vertex.rs`): replaced `Vec::contains` deduplication with a `HashSet<usize>` keyed by edge address while preserving ascending-id first-occurrence order.
- `MetricsRegistry` (`euhedral-core/src/metrics/registry.rs`): replaced `Vec<Weak<dyn MeterSource>>` linear scans on `register` and `remove` with a `HashMap<usize, (u64, Weak<dyn MeterSource>)>` keyed by thin data pointer address (`as_ptr().cast::<()>() as usize`), with amortized dead-weak compaction on `register`, `O(1)` `remove`, and registration-sequence sorting in `snapshot`.
- `canonical_domains` and `normalize` (`euhedral-hardware-utils/src/topology/source.rs`) plus `CpuSet::is_subset` (`euhedral-hardware-utils/src/util/cpu_set.rs`): replaced `BTreeMap` + per-CPU socket lookup loops in `canonical_domains` with `HashSet<Domain>` deduplication followed by a single-socket word-wise `is_subset` check per unique domain, inverted cache selection in `normalize` to populate per-CPU match slots (`None` / `One` / `Ambiguous`) in one pass over unique domains, and made `CpuSet::is_subset` check words in place without allocating a difference set.

**Why.** Each path scaled quadratically as upstream handle counts, registered workers/meter sources, downstream routing slots, or logical CPU counts grew: `UpstreamQueue::remove_completed_handles` scanned the full handle queue on every single completion, `UpstreamRegistry::add_handle` and `MetricsRegistry::{register, remove}` scanned every existing entry per call, `Table::unique_handles` scanned all previously seen downstreams per slot, and topology normalization scanned every CPU bit per raw cache domain and every canonical domain per CPU.

**How to use.** No public API changes. Existing callers inherit the reduced complexity automatically, with zero added locks and no new hot-path allocations.

**Semantics.**
- `UpstreamQueue`: completed handles are dropped in `O(1)` when encountered in `service` or when held in `pending_request`; bulk queue sweeps run only when `surplus >= cached_up_count` (or `cached_up_count == 0`), keeping total scan work linear across bulk completions and bounding retained entries to at most twice the live count. `productive_handle_count()` computes `cached_up_count.min(retained.saturating_sub(nonproductive_count))` so unswept completed unproductive handles cancel against retained entries instead of masking live productive handles, while any unswept completed productive handle biases upward transiently until `service` drops it in `O(1)`.
- `UpstreamRegistry`: total completion checks across `H` attaches or churn cycles stay linear in `H`, dead handles in `State::handles` remain bounded by `max(2 * live, 64)`, and newly registered workers still receive only live handles.
- `Table::unique_handles`: yields each distinct active downstream once in ascending first-occurrence id order.
- `MetricsRegistry`: registering the same source address replaces its entry in place rather than duplicating it, `remove` deletes by thin data pointer in `O(1)`, dead weak entries are pruned during amortized `register` compaction and `snapshot`, and `snapshot` emits meters in registration order.
- `normalize` and `CpuSet::is_subset`: produce identical `Topology` and `CpuCacheLayout` values (including multi-socket filtering, inactive-sharer intersection, invalid line-size normalization, and ambiguous-domain fallbacks) with zero allocation in `CpuSet::is_subset`.

**Tests.**
- `euhedral-core` (`flow_control::upstream_queue::tests`): `bulk_completions_reconcile_in_linear_scans`, `service_reclaims_completed_handles_when_none_remain_live`, `lazy_service_drops_completed_handles_without_full_queue_scans`, `unswept_completed_unproductive_handle_does_not_mask_live_productive_handles` (all four fail on the previous implementation).
- `euhedral-core` (`flow_control::registry::tests`): `adding_many_live_handles_scans_linearly`, `churning_completed_handles_stays_bounded_and_linear` (both fail on the previous implementation).
- `euhedral-core` (`flow_control::vertex::tests`): `unique_handles_preserves_order_and_deduplicates_across_many_downstreams`.
- `euhedral-core` (`metrics::tests`): `duplicate_registration_deduplicates_and_snapshot_preserves_order` (fails on the previous implementation), `registering_removing_and_dropping_many_sources_stays_bounded_and_exact`.
- `euhedral-hardware-utils` (`util::cpu_set::tests`, `topology::source::tests`): `is_subset_checks_word_by_word_across_word_boundaries`, `cache_resolution_handles_multi_socket_duplicates_cross_socket_and_ambiguity`, `normalizes_large_multi_socket_topology_with_duplicate_shared_caches`.

## Miri shards for chunked queues and audited fake GPU tests (`euhedral-data-structures`, `euhedral-gpu`, CI) (2026-11-30)

**What.** Added Miri shards in `scripts/ci/miri-shards.json` covering the unsafe chunked queue code in `euhedral-data-structures` (`chunk.rs`, `core.rs`, `queue.rs`, and the `spsc_queue`, `mpsc_queue`, `multi_consumer_queues`, `queue_transfer`, and `queue_model` integration suites, split into single-threaded `seeds: 1` and multi-threaded `seeds: 16` shards) and audited all eleven `euhedral-gpu/tests/fake_*.rs` integration suites, adding five that exercise `unsafe` library paths (`fake_streams`, `fake_graph`, `fake_lanes`, `fake_tensor_map`, and `fake_reopen`) to `gpu: single-threaded (3)` and `gpu: threads`. Scaled loop counts, capacities, and spin-loop yields under `cfg!(miri)` strictly inside test code, and updated `euhedral-gpu/tests/fake_graph.rs`'s test fixture to store host output buffers in `Box<[UnsafeCell<[u8; BYTES]>; 2]>` so recorded host pointers retain valid provenance across replays.

**Why.** The lock-free chunked queue implementation (`Chunk`, `ChunkPool`, `Core`, `Queue`) carries substantial `unsafe` slot, pointer, and chunk-reclamation code that previously had Miri coverage only for `sp_fill`/`mp_fill`/`VecPrefixDrain` unit tests. Likewise, five `euhedral-gpu` fake-backend integration suites exercise `unsafe` paths in `Args` (including 64-byte-aligned `TensorMap` packing), `Poison`, `FakeGpu` host-copy pointers, `MarkerRing`, and `LaneSource` without yet running under Miri, and `fake_graph`'s test fixture previously invalidated its recorded host output pointer by taking `&mut` between replays.

**How to use.** Nothing to do: CI automatically builds and runs the new and updated shards via `scripts/ci/miri_build.py` and `scripts/ci/affected.py` whenever `euhedral-data-structures`, `euhedral-gpu`, or their dependencies change.

**Semantics.**
- `euhedral-data-structures` shards cover 100% of `queues::core::tests::`, `queues::chunk::tests::`, `spsc_queue`, `mpsc_queue`, `multi_consumer_queues`, `queue_transfer`, and `queue_model` with zero overlap between single-threaded (`seeds: 1`) and multi-threaded (`seeds: 16`) shards.
- Under `cfg!(miri)`, queue and fake GPU tests shrink element counts, seed ranges, and buffer sizes while still crossing chunk boundaries, pool reuse, ring wrap-around, and concurrent contention, and yield in busy-wait loops so Miri's scheduler makes immediate progress.
- In `euhedral-gpu`, `fake_streams`, `fake_graph`, `fake_lanes`, `fake_tensor_map`, and `fake_reopen` join `fake_lane_graphs` and `fake_shared_lane` under Miri; `fake_device_attributes`, `fake_kernel_options`, `fake_pitched_copy`, and `fake_residency` remain outside Miri because they exercise only safe host-side wrapper logic.
- No non-test library code was modified.

**Tests.** Verified `scripts/ci/miri_build.py` (`name_problems`) and full partition coverage against `cargo test --list` for every modified and added shard (0 problems, 0 duplicates, 0 missing tests); `/usr/bin/python3 -m unittest discover -s scripts/ci -p 'test_*.py' -v`; `cargo fmt --all -- --check`; `cargo clippy -p euhedral-data-structures -p euhedral-gpu --all-targets -- -D warnings` (plus `--features cuda` for `euhedral-gpu`); `cargo test -p euhedral-data-structures`; `cargo test -p euhedral-gpu --features fake`; `cargo test -p euhedral-gpu --features cuda --no-run`; and `cargo test -p euhedral-core --test hot_fix_ratchet`.

## Spread `Station` key-frame routing hashes per owner and harden pending-order emission (`euhedral-net`, `euhedral-memory`, `euhedral-gpu`, `euhedral-graph`, `euhedral-io`, CI) (2026-11-30)

**What.** `Station`'s key frame (`euhedral-net/src/station.rs`) now derives its `id_hash` and starting `Station::seed` from its owner's allocation address via `euhedral_hashing::hasher_api::mix_with_zero_check`, and `euhedral-net` depends directly on `euhedral-hashing` (with regenerated `euhedral-net/BUILD.bazel`). In `euhedral-memory/src/planner.rs`, `GiveBacks::emit` now decrements `orders_pending` only after `stop` accepts a frame through a single `Planner::order_emitted` helper instead of decrementing and re-incrementing via `hold_count(bool)`, and `orders_pending_never_underflows_when_drained_immediately_after_offer` captures a weak `Planner` reference. Accompanying test, doc, and CI check cleanups cover `gitea.token` rejection in `scripts/ci/test_workflow_twins.py`, combined storage-resize and stale-padding reuse testing in `euhedral-gpu/src/args.rs`, doc comments in `euhedral-gpu/src/graph_cache.rs` and `euhedral-graph/src/stage_graph.rs`, Miri shard coverage for `stage_graph::tests::start_refuses_an_external_edge`, monotonic `HandLane::completed` updates and inline retired-quantum identity checks in `euhedral-graph` allocation tests, `TestPeer::expect_closed` parity in `euhedral-net/src/server.rs`, and test imports in `euhedral-io`.

**Why.** `Station`'s `Key<T>` previously shared one fixed `id_hash` (`0x5747_4154_494F_4E00`) and a zero-initialized `seed`, so distinct listeners and connections collided on identical routing-hash sequences in lockstep. Decrementing `orders_pending` before `stop` ran also exposed a transient undercount while `stop` inspected a refused frame and multiplexed add/subtract behind a boolean flag.

**How to use.** No API changes. `Station` key frames remain unordered frames pushed only from `request`, and `Planner::orders_pending` continues to report queued orders not yet emitted.

**Semantics.**
- Each `Station<T>` assigns its `Key<T>` (and any replacement created on `Key::drop`) a non-zero `id_hash = mix_with_zero_check(owner_addr)` and initializes `Station::seed` to that `id_hash`, so distinct stations advance through independent routing-hash sequences without constant-XOR lockstep.
- `GiveBacks::emit` checks `stop(&*frame)` before calling `Planner::order_emitted()`, leaving `orders_pending` unchanged whenever `stop` refuses a frame.
- `check_repo_safety_violations` in `scripts/ci/test_workflow_twins.py` rejects `gitea.token` wherever `github.token` is rejected.

**Tests.**
- `euhedral-net`: `station::tests::two_stations_spread_key_frame_routing_hashes` (fails on the previous fixed-hash `Station` implementation).
- `euhedral-memory`: `planner::tests::orders_pending_stays_unchanged_while_stop_refuses_frame` (fails when `orders_pending` is decremented before `stop`) and `planner::tests::orders_pending_never_underflows_when_drained_immediately_after_offer`.
- `euhedral-gpu`: `args::tests::reused_args_growing_storage_zeroes_stale_padding`.
- `euhedral-graph`: `stage_graph_alloc_threads::quanta_reuse_pools_single_threaded_and_across_8_workers`, `stage_graph_lane_less_alloc` inline retired-quantum identity assertions, and `scripts/ci/miri-shards.json` (`stage_graph::tests::start_refuses_an_external_edge`).
- `scripts/ci/test_workflow_twins.py`: `gitea.token` rejection subtests in `Bazel::test_check_repo_rejects_weakened_checkout_and_environment` (fail on the previous checker).

## Device tests proving CUDA allocation retry succeeds after deferred frees (`euhedral-memory`, `euhedral-gpu`) (2026-11-30)

**What.** Added `#[cfg(test)]`-only thread-local `CUDA_ERROR_OUT_OF_MEMORY` fault injection around the four CUDA driver allocation calls in `euhedral-memory/src/cuda/backends.rs` (`cuMemAlloc`, `cuMemAllocAsync`, `cuMemCreate`, and `cuMemHostAlloc`) along with eight real-device unit tests covering successful retry after deferred reclamation and double-OOM non-looping behavior across `DeviceMemory`, `StreamPool`, `Vmm::alloc_vmm`, and `PinnedHost`. Clarified the scope comment in `euhedral-gpu/tests/cuda_deferred.rs` and noted the unit device tests in `euhedral-memory/README.md`.

**Why.** Previously, only `euhedral-gpu/tests/cuda_deferred.rs` exercised out-of-memory reclamation by asking `DeviceMemory` for more memory than the card holds, so both the first attempt and the retry failed; a backend that reclaimed deferred frees without retrying, or retried with the wrong size, still passed, and `StreamPool`, `Vmm::alloc_vmm`, and `PinnedHost` had no retry proof. Injecting a single first-attempt out-of-memory fault in unit tests proves the retry runs with the exact requested size and returns a real, usable allocation on the GPU with a small memory footprint and zero production overhead.

**How to use.** No production API or runtime behavior changes. In non-test builds, the fault-injection helper compiles away completely and adds no public surface.

**Semantics.**
- On a single first-attempt `CUDA_ERROR_OUT_OF_MEMORY` with a pending deferred free on the device, each backend (`DeviceMemory::alloc`, `StreamPool::alloc`, `Vmm::alloc_vmm`, and `PinnedHost::alloc`) reclaims the queued deferred frees (`calls.pending() == 0`), retries the driver allocation once with the exact requested or aligned size, and returns a usable allocation that frees cleanly.
- On two consecutive `CUDA_ERROR_OUT_OF_MEMORY` results, each backend reclaims deferred frees once and returns the retry's error without looping.
- When no deferred frees are pending (`reclaim_deferred()` returns `false`), a single `CUDA_ERROR_OUT_OF_MEMORY` does not retry.
- Each device unit test skips cleanly with `DEVICE-TEST-SKIPPED` when no CUDA driver or device is available, and fails closed when `EUHEDRAL_DEVICE_REQUIRED` is set.

**Tests.** `euhedral-memory` (`cuda::backends::tests`, feature `cuda`):
- `device_memory_oom_reclaims_deferred_frees_and_retries_successfully`, `device_memory_double_oom_reclaims_once_and_returns_error`
- `stream_pool_oom_reclaims_deferred_frees_and_retries_successfully`, `stream_pool_double_oom_reclaims_once_and_returns_error`
- `vmm_oom_reclaims_deferred_frees_and_retries_successfully`, `vmm_double_oom_reclaims_once_and_returns_error`
- `pinned_host_oom_reclaims_deferred_frees_and_retries_successfully`, `pinned_host_double_oom_reclaims_once_and_returns_error`

## Return the continuation and buffer on refused `AsyncIo` submissions (`euhedral-io`, `euhedral-net`) (2026-11-30)

**What.** Added `euhedral_io::Refused<T, B = ()>` (`{ error: io::Error, then: T, buf: B }`) and updated every `AsyncIo` submission method (`read`, `read_with`, `read_into`, `read_into_with`, `write`, `send`, `send_with`, `recv`, `recv_with`, `send_to`, `accept`, `accept_with`, `connect`, `connect_with`, `open_path`, `open_file`, `rename`, `file_len`) and `Engine::submit` (across `Uring`, `Positional`, and Windows `Engine`) to hand the caller's continuation (and buffer, when one was passed) back uncalled on refusal instead of dropping them. Updated `euhedral-net`'s HTTP client (`Call::start`, `Call::send`, `Call::receive`) to recover the call from the returned continuation and deliver the real `io::Error` (`NetError::Connect` or `NetError::Io`) instead of dropping the call into `NetError::Abandoned`.

**Why.** Previously, any refused `AsyncIo` submission dropped the continuation (and buffer) before returning `Err(io::Error)`. Callers whose continuation owned the operation's state—such as `euhedral-net`'s client `Call`, which moves itself into the continuation closure—lost ownership on refusal, forcing their `Drop` implementation to report a generic `Abandoned` error without access to the real `io::Error` and dropping caller-owned buffers (`IoBuf` / `IoMemory`).

**How to use.**
- Callers that need their continuation (or buffer) back on refusal match on `Err(refused)` and read `refused.error`, `refused.then`, and `refused.buf` (or call `refused.into_parts()`). For example, a continuation-owned state machine can invoke `(refused.then)(Err(refused.error))` or `(refused.then)(IoDone { buf: refused.buf, result: Err(refused.error) })` with the exact error.
- Callers that only want the `io::Error` continue to use `?` in functions returning `io::Result<_>` via `From<Refused<T, B>> for io::Error`, or call `refused.into_error()`.

**Semantics.**
- `Refused<T, B = ()>` implements `Debug` (unconditionally over `T` and `B`), `Display`, `std::error::Error` (with `source()` returning `Some(&self.error)`), and `From<Refused<T, B>> for io::Error`, and exposes `error()`, `into_error()`, and `into_parts()`.
- Buffer-taking submissions return `Result<_, Refused<IoThen, IoBuf>>`; `read_into` and `read_into_with` return `Result<(), Refused<Continuation<IoDoneOwned<B>>, B>>`; operations without a buffer return `Result<_, Refused<Continuation<_>>>` (with default `B = ()`).
- Every refusal path—early argument validation, a completed `AsyncIo`, Linux `Uring::submit` (`kind` / `ring`), Linux `Positional::submit` (`kind`), and Windows `Engine::submit` (`check_handle`, `accept_socket`, `bind_any`, `OpenAt`, and full slab `begin`)—returns `then` and `buf` intact without calling or dropping them, closes any freshly created Windows accept socket on slab exhaustion, and leaves `pending()` and `unreaped` at `0`.
- Internal `Then` now stores typed continuations (`Io`, `Sock`, `File`, `Unit`, `Len`, `Owned`) directly instead of double-boxing non-buffer continuations through a wrapper closure.
- In `euhedral-net`, a refused `connect_with` ends the call with `NetError::Connect(error)`, and a refused `send_with` or `recv_with` ends the call with `NetError::Io { stage, error }`. `NetError::Abandoned` now applies only when the `AsyncIo` is gone or dropped with an operation in flight, or when the lattice discards the step frame.

**Tests.**
- `euhedral-io` (`lib.rs`, `tests`): `refused_error_conversions_and_formatting_preserve_error`, `fake_engine_refusal_hands_back_continuation_and_buffer_without_dropping`, `completed_async_io_refuses_every_submission_and_returns_continuation_and_buffer`, `validation_refusals_return_continuation_and_buffer_without_dropping`, `engine_refusals_on_uring_and_positional_return_continuation_without_dropping`, `question_mark_converts_refused_into_io_error`; `uring.rs`: updated `a_refused_operation_whose_continuation_panics_on_drop_leaves_the_counts` and `a_refused_operation_whose_continuation_submits_as_it_drops_leaves_the_right_counts`; `win::tests`: `refused_submissions_hand_back_continuation_and_buffer_without_dropping` and `slab_full_refusal_hands_back_continuation_and_closes_accept_socket`.
- `euhedral-net` (`client.rs`, `tests`): `refused_connect_delivers_real_io_error_instead_of_abandoned`, `refused_send_and_receive_deliver_real_io_error_instead_of_abandoned`, `gone_io_still_delivers_abandoned`; `tests/client.rs`: `an_operation_the_engine_refuses_delivers_the_real_io_error`.

## Reusable hot-path `collections` and linear-time queue `fill` (`euhedral-data-structures`) (2026-11-30)

**What.** Added `euhedral_data_structures::collections` with three reusable, single-owner, zero-steady-state-allocation structures—`IndexedHeap<K>`, `Slab<T>` paired with intrusive doubly-linked `ListHead` / `ListLink` / `SlotStore`, and `IndexPool`—along with a module README and crate README doctests. Replaced per-chunk `Vec::drain(..count)` in `Core::sp_fill` and `Core::mp_fill` (`euhedral-data-structures/src/queues/core.rs`) with a forward-cursor prefix drain guard (`VecPrefixDrain`) that shifts any unconsumed suffix at most once on return or unwind. Added a Miri shard in `scripts/ci/miri-shards.json` covering `collections::` and the `sp_fill`/`mp_fill`/`VecPrefixDrain` unit tests.

**Why.** Higher crates (`euhedral-io`, `euhedral-graph`, `euhedral-gpu`, `euhedral-memory`) need tombstone-free indexed priority queues, dense slabs with intrusive doubly-linked lists, and fixed-capacity free-index pools on hot paths without duplicating private structures. Separately, `Core::sp_fill` and `Core::mp_fill` previously called `items.drain(..count)` inside the chunk/reservation loop, shifting the unconsumed tail of `items` left on every chunk and on every single-slot resize reservation (`O(n^2)` element moves).

**How to use.**
- `use euhedral_data_structures::collections::{IndexedHeap, Slab, ListHead, ListLink, SlotStore, IndexPool};`
- Use `IndexedHeap::with_capacity(n)` for `O(log n)` indexed min-heap operations (`push`, `pop`, `remove`, `update`, `set`) and `IndexedHeap<std::cmp::Reverse<K>>` for max-heap ordering.
- Use `Slab::with_capacity(n)` with one or more `ListHead`s and node-embedded `ListLink` fields (`push_back`, `push_front`, `pop_front`, `pop_back`, `unlink`, `move_to_back`, `move_to_front`, `append`, `iter`).
- Use `IndexPool::new(capacity)` for `O(1)` `acquire` / `release` over `0..capacity` with structural double-release protection.
- `Producer::fill` keeps the exact same signature and behavior for single-producer and multi-producer queues.

**Semantics.**
- `IndexedHeap<K>` maintains an internal `positions` table keyed by dense `usize` slot index (`usize::MAX` is a reserved sentinel rejected by `push` and `set`). `peek`, `contains`, `get`, `len`, and `is_empty` are `O(1)`; `push`, `pop`, `remove`, `update`, and `set` are `O(log n)`; `clear` is `O(len)` and resets slot positions before dropping keys so a panicking `Drop` leaves the heap empty and consistent. `push` returns `Err(key)` if the slot is already present; `update` returns `Err(key)` if the slot is absent; `set` upserts and returns `Option<K>`.
- `Slab<T>` threads its vacant-slot LIFO free list directly inside vacant `Slot<T>` variants (no separate free-list vector). `insert`, `insert_with`, `remove`, `get`, `get_mut`, and `contains` are `O(1)`.
- `ListHead` and `ListLink` are non-`Copy` and non-`Clone`. Each `ListHead` lazily acquires a unique non-zero identity on its first push and stamps every linked `ListLink` with that identity until unlinked or transferred by `append`. `push_back` / `push_front` return `false` without mutating if a slot is absent, already linked, or collides with internal sentinels (`>= usize::MAX - 1`); `unlink`, `move_to_back`, and `move_to_front` return `false` without mutating if the list is empty, the slot is unlinked, the slot belongs to another list (including interior nodes), or its boundary/neighbor pointers disagree with the list. `append` is `O(1)` when either list is empty (transferring `other`'s identity when `self` is empty) and `O(other.len())` when both are non-empty (validating `other` before relabeling nodes to `self`'s identity so corrupt or mismatched storage panics without partial relabels). `pop_front`, `pop_back`, `move_to_back`, and `move_to_front` assert on storage mismatch so release builds fail fast instead of looping, and `ListIter` stops on any sentinel `>= NONE`.
- `IndexPool` preallocates `0..capacity` (handed out in ascending order, then reused LIFO) and guards `release` with a 1-bit-per-slot occupancy bitset so out-of-bounds and duplicate releases return `false` without corrupting the free stack.
- `Core::sp_fill` and `Core::mp_fill` set `items`'s length to `0` inside `VecPrefixDrain`, read each published element once via `ptr::read`, and on drop (normal return or panic unwind) shift any unconsumed suffix `taken..original_len` down to `0..remaining` with a single `ptr::copy` before restoring `items.len`.

**Tests.** Unit tests in `euhedral-data-structures`:
- `collections::indexed_heap::tests::*` (empty edges, duplicate refusal, up/down `update`/`set`, root/middle/tail `remove`, `Reverse` max-heap, `O(len)` `clear` capacity preservation and panic-safe `Drop` unwind, deterministic `BTreeMap` model check, sentinel rejection).
- `collections::slab::tests::*` (empty edges, LIFO slot reuse with stable capacity, panic-safe `insert_with`, `iter`/`iter_mut`/early-dropped `drain` drop counts, `clear`, `reserve`).
- `collections::intrusive_list::tests::*` (push/pop/unlink/double-ended `iter` over `Slab`, `move_to_back`/`move_to_front` LRU order, structural refusal on double-push/vacant/cross-list boundary and interior unlinks/moves, `append` ownership transfer for empty and non-empty targets plus panic safety on vacant slots, `ListIter` `UNLINKED` sentinel guard, fail-fast `pop_front`/`pop_back` on mismatched storage, multi-link nodes over `Vec`/slice).
- `collections::index_pool::tests::*` (zero capacity, ascending-then-LIFO order without reallocation, double-release and out-of-bounds refusal, 64/65/128/129 bitset word boundaries and `reset`).
- `queues::core::tests::*` (`sp_fill` and `mp_fill` multi-chunk batches with drop tracking, bounded partial fills retaining the exact unconsumed suffix, empty and zero-sized types including a `Drop` ZST, and `VecPrefixDrain` mid-fill panic unwind compaction without double-drop).
- Crate and module README doctests plus `scripts/ci/test_affected.py` verifying the new Miri shard.

## Miri shards transfer the Cargo registry from `miri-build` and run offline (build) (2026-11-29)

**What.** Both `.github/workflows/ci.yml` and `.gitea/workflows/ci.yml` now pin `CARGO_HOME` to `$HOME/.cargo` after installing the nightly Miri toolchain in `miri-build` and `miri`, pack `$HOME/.cargo/registry/index` (and `$HOME/.cargo/registry/cache` when present) into `miri-build.tar.zst` alongside `target/miri` and `$HOME/.cache/miri`, unpack with `--no-same-owner`, and run every Miri shard's `Miri` step with `CARGO_NET_OFFLINE: "true"`. Updated `scripts/ci/miri_build.py`'s module docstring to match.

**Why.** Each Miri shard previously ran with an empty Cargo registry on ephemeral runners and without `CARGO_NET_OFFLINE=true`, repeating crates.io index updates and crate downloads on every shard even though `miri-build` had already fetched and compiled the dependencies. On Gitea, the container image sets `CARGO_HOME=/cache/cargo` on a shared repository cache volume, so unpacking a shared archive into `/cache/cargo` across parallel shards would race with other shards and concurrent jobs; scoping Miri's `CARGO_HOME` to the job-private `$HOME/.cargo` after toolchain installation isolates both packing and unpacking while keeping GitHub's `rust-cache` path unchanged.

**How to use.** Nothing to do. `miri-build` fetches dependencies once and hands its registry cache to every `miri` shard in the `miri-build` artifact; shards fail closed if any command attempts network access or if the unpacked registry index is missing.

**Semantics.**
- `Install the pinned nightly toolchain with Miri` installs the nightly toolchain into the runner's `RUSTUP_HOME`, then exports `CARGO_HOME=$HOME/.cargo` to `GITHUB_ENV` for later steps.
- `Pack the target directory, sysroot, and Cargo registry` verifies absolute `GITHUB_WORKSPACE` and `HOME`, requires `CARGO_HOME == $HOME/.cargo` and `$HOME/.cargo/registry/index`, and includes `$HOME/.cargo/registry/cache` only when present (so a build selecting only crates with no crates.io dependencies still succeeds). Cargo unpacks crate sources locally from `registry/cache` with deterministic timestamps without rebuilding dependencies.
- `Unpack the target directory, sysroot, and Cargo registry` requires `CARGO_HOME == $HOME/.cargo` before extraction, unpacks with `--no-same-owner` without `-P`/`--absolute-names`, verifies `built-from-commit` equals `HEAD`, and verifies `$HOME/.cargo/registry/index` exists after extraction.
- The `Miri` step sets `CARGO_NET_OFFLINE: "true"`, failing closed if any shard attempts to contact crates.io.

**Tests.** `scripts/ci/test_workflow_twins.py` (`Twins`): `test_miri_shards_transfer_the_cargo_registry_and_run_offline` and `test_miri_offline_registry_rejects_weakened_isolation_and_offline_enforcement` pin the private `CARGO_HOME` export, pack/unpack guards, tar flags, and `CARGO_NET_OFFLINE: "true"` enforcement on both workflows (both tests fail on the previous workflows).

## Spread key-frame routing hashes per source (`euhedral-graph`, `euhedral-io`, `euhedral-memory`) (2026-11-30)

**What.** `Completions`'s `PollFrame` (`euhedral-graph/src/completions.rs`), `IdleWatch`'s `DetachFrame` (`euhedral-graph/src/lake.rs`), and `AsyncIo`'s `ReapFrame` (`euhedral-io/src/lib.rs`) now derive their key-frame id hash and starting routing seed from the source's address via `euhedral_hashing::hasher_api::mix_with_zero_check`, replacing the fixed `0x9e37_79b9_7f4a_7c15` id and zero seed. `Moves`'s `PumpFrame` (`euhedral-memory/src/tiers.rs`) now also initializes its starting routing seed from its per-source id hash (and reads the mover's address via strict provenance `.addr()`). `euhedral-graph` and `euhedral-io` now depend directly on `euhedral-hashing` (with regenerated `BUILD.bazel` files).

**Why.** `Completions`, `IdleWatch`, and `AsyncIo` previously shared one fixed id hash and a seed counting `1, 2, 3, ...`, so distinct live sources produced identical routing-hash sequences and collided on the same worker in lockstep. Even with a per-source id hash, starting the seed at `0` left `routing_hash_A(k) ^ routing_hash_B(k)` constant across pushes, so pairs whose id hashes agreed in their upper bits still collided in lockstep on power-of-two worker counts (and half of all pairs shared the same SMT lane). Seeding each key frame's push counter from its mixed source address makes every push of every source route independently.

**How to use.** No API changes. Key frames remain unordered control frames (`RoutingPolicy::Anywhere`) pushed only from `request` so any idle worker can run or steal them.

**Semantics.**
- Each live `Completions`, `IdleWatch`, `AsyncIo`, and `Moves` instance assigns its key frame a non-zero `id_hash = mix_with_zero_check(addr)` derived from its `Arc` allocation address and starts its per-push `seed` at that `id_hash`.
- Each `arm()` increments `seed` (wrapping) and calls `FrameHeader::randomize_hash(seed)`, keeping the frame unordered (`routing_hash != id_hash`), advancing its routing hash on every consecutive push, and producing independent routing-hash sequences across distinct live sources without constant-XOR lockstep.
- `Lost` placeholder frames created when an `AsyncIo` continuation panics (dropped immediately during `reap`, never routed) now use `FrameHeader::new(0)` instead of sharing a key-frame constant.

**Tests.** Deterministic unit tests (all four fail on the previous code):
- `euhedral-graph`: `completions::tests::two_completions_sources_spread_poll_frame_routing_hashes` and `lake::tests::two_idle_watches_spread_detach_frame_routing_hashes`
- `euhedral-io`: `tests::two_async_io_sources_spread_reap_frame_routing_hashes`
- `euhedral-memory`: `tiers::two_moves_sources_spread_pump_frame_routing_hashes`

## Portable `IoBackend` and `AsyncIo::backend()` on all platforms (`euhedral-io`) (2026-11-30)

**What.** Moved `IoBackend` and `AsyncIo::backend()` out of the Linux/Android-only module into `euhedral-io/src/lib.rs` so both exist on every platform where `AsyncIo` builds. Extended `IoBackend` (`#[repr(u8)]`) with explicit discriminants for all four backends (`IoUring = 0`, `Positional = 1`, `Iocp = 2`, `IoRing = 3`), added `IoBackend::as_u8`, `IoBackend::from_u8`, `From<IoBackend> for u8`, and `Display`, and added `Engine::backend(&self) -> IoBackend` across `Uring`, `Positional`, `linux::Platform`, and `win::Engine`.

**Why.** `IoBackend` and `AsyncIo::backend()` were previously gated behind Linux/Android `cfg`, forcing portable callers that log or inspect the active backend to add platform `cfg` guards at every call site and leaving Windows unable to report whether `AsyncIo` chose kernel IoRing or I/O completion ports.

**How to use.** Call `io.backend()` on any platform where `AsyncIo` builds without platform `cfg` guards, match on `IoBackend::{IoUring, Positional, Iocp, IoRing}`, format it with `Display` (`"io_uring"`, `"positional"`, `"iocp"`, `"ioring"`), or encode and decode its `u8` discriminant with `as_u8()` / `u8::from(...)` and `IoBackend::from_u8(...)`.

**Semantics.**
- `IoBackend` has fixed `#[repr(u8)]` discriminants: `IoUring = 0`, `Positional = 1`, `Iocp = 2`, `IoRing = 3`. `IoBackend::from_u8` round-trips every defined variant and returns `None` for any value `>= 4`.
- On Linux and Android, `AsyncIo::backend()` returns `IoBackend::IoUring` or `IoBackend::Positional` as before.
- On Windows, `AsyncIo::backend()` returns `IoBackend::IoRing` when `AsyncIoOptions::windows_ioring` is enabled and the OS provides a non-emulated version 3+ kernel IoRing supporting file reads and writes, and `IoBackend::Iocp` otherwise.
- `AsyncIo`'s `Debug` representation also includes the active `backend` field.

**Tests.** `euhedral-io` unit tests (`lib.rs`, `tests`): `io_backend_discriminants_round_trip_and_reject_unknown_values`, `io_backend_display_names_all_variants`, `async_io_backend_is_callable_without_platform_cfg`; simulated Windows engine unit test (`win::tests`): `backend_reports_ioring_when_kernel_ring_is_active_and_iocp_otherwise`; Windows live tests (`win::live`): `both` backend assertions and `backend_reports_expected_windows_engine`; portable integration test (`tests/io_owned.rs`): `backend_is_queryable_portably`; README doctest exercises `AsyncIo::backend()` without platform guards.

## Positional fallback readiness uses `epoll` with `O(ready)` reaps (io) (2026-11-30)

**What.** On Linux and Android, `euhedral-io`'s positional fallback engine (`Positional`) replaces per-reap `poll(2)` and full active-list scans with an engine-owned `epoll(7)` instance (`EPOLL_CLOEXEC`, closed on drop via `OwnedFd`), per-descriptor read/write waiter lists inside an operation slab with `O(1)` token cancel lookup, and indexed min-heaps for deadlines (`limit`) and open retries. `Positional::new` now returns `io::Result<Self>` so an `epoll_create1` failure surfaces from `AsyncIo::open` / `open_with_options`.

**Why.** Previously, every reap rebuilt a `pollfd` array over all waiting operations, called `poll(2)` across all of them, and walked the entire active queue for deadlines, cancels, and stepping—costing `O(N)` per reap even when zero operations were ready.

**How to use.** Nothing changes for callers: `AsyncIo::open`, `AsyncIo::open_with_options`, `AsyncIoOptions::positional_io`, `cancel`, `limit`, and all file and socket operations keep the same public API and semantics.

**Semantics.**
- Each distinct waiting descriptor has one registration in the engine's `epoll(7)` set carrying the union of read (`EPOLLIN | EPOLLRDHUP`) and write (`EPOLLOUT`) interest across its waiting operations; `EPOLLERR | EPOLLHUP` wakes both directions.
- Each reap flushes pending descriptor interest updates (`EPOLL_CTL_ADD` / `MOD` / `DEL`), makes at most one non-blocking `epoll_wait(2)` call with a preallocated event buffer (`attempts_per_poll.clamp(64, 4096)`), and examines only ready operations (`O(ready)` per reap; idle reaps examine zero waiting operations).
- Deadlines (`limit`) and open backoff retries sit in tombstone-free indexed min-heaps checked in `O(1)` when nothing is due, and cancels look up operations in `O(1)` by token.
- When a waiting operation finishes, is canceled, or expires, its descriptor's epoll interest is updated or removed before the continuation frame is handed out (preventing stale registrations across `dup` or descriptor reuse); `EBADF`/`ENOENT` on removal or modification and `EEXIST` on addition are handled cleanly, and descriptors rejected by `epoll_ctl` (such as `EPERM` on a regular file or `EBADF` on a bad descriptor) fall through to `due` so their own syscalls report the OS error.
- Dropping `Positional` closes the `epoll` descriptor and frees in-flight operations without running continuations.

**Tests.** `euhedral-io`: `uring::tests::idle_reaps_with_many_waiting_operations_examine_zero_entries`, `uring::tests::completing_canceling_or_expiring_one_operation_on_a_shared_fd_keeps_the_other_armed`, and `uring::tests::deadline_expiry_and_cancel_wake_only_affected_operations_and_clean_up_epoll` (all three fail on the previous `poll(2)` implementation), plus `uring::tests::peer_close_hup_rdhup_and_error_wake_waiting_operations_and_clean_up_epoll`, `uring::tests::fd_reuse_regular_file_eperm_and_bad_fd_settle_cleanly`, `uring::tests::trailing_ready_recv_completes_before_multi_piece_sends_exhausting_attempt_budget`, `positional::tests::min_heap_maintains_order_and_positions_across_push_pop_and_remove`, `positional::tests::epoll_sets_cloexec_and_closes_on_drop`, `positional::tests::drain_non_epollable_and_sync_after_completion_do_not_leak_epoll_registration`, and `positional::tests::stale_buffered_event_with_mismatched_generation_is_skipped`.

## Document the retirement device-error contract and add an isolated CUDA fault test (`euhedral-gpu`) (2026-11-30)

**What.** States the retirement device-error contract across the public retirement API (`euhedral-gpu/src/api.rs`, `euhedral-gpu/src/retire.rs`, `euhedral-gpu/src/lib.rs`), the CUDA callback implementation (`euhedral-gpu/src/cuda/retire.rs`, `euhedral-gpu/src/cuda/fns.rs`), the fake backend (`euhedral-gpu/src/fake/mod.rs`), `euhedral-gpu/README.md`, `euhedral-gpu/GLOSSARY.md`, and `GLOSSARY.md`. Adds an isolated real-device integration test (`euhedral-gpu/tests/cuda_retire_fault.rs`) and a matching shared-lane fake test (`euhedral-gpu/tests/fake_shared_lane.rs`), plus updated `euhedral-gpu/BUILD.bazel` targets. No production runtime behavior changed.

**Why.** Retirement on CUDA deliberately relies on `cuStreamAddCallback` being invoked with the non-zero `CUresult` status when a stream or context faults. `cuLaunchHostFunc` takes no status parameter and is not called when a CUDA context enters an error state; replacing `cuStreamAddCallback` with `cuLaunchHostFunc` without an explicit fault-sweep mechanism that answers every armed retirement (both owned stream queues and shared-lane `RetireCell`s) would violate the contract and hang callers. Documenting this contract explicitly and pinning it with a dedicated trapping-kernel device test prevents accidental regression.

**How to use.** No API or behavior changes. Callers of `Stream::notify_retired`, `Stream::arm_retirement`, `retire_into`, and `LaneControl::notify_retired` continue to arm retirements as before and settle outcomes through `confirm_retired`.

**Semantics.**
- Every armed retirement (owned `Stream` listener, owned `Stream` ticket, `retire_into` continuation, and shared-lane `RetireCell`) delivers **exactly one** callback or completion carrying `0` on success or the backend's non-zero device error status on a stream or context fault, rather than hanging unanswered. On an owned `Stream`, `Stream::poll_retired` also synthesizes `POISONED_STATUS` for still-outstanding retirements once the device is observed poisoned; shared-lane `RetireCell`s have no host-side queue or poison sweep—their callback stores the backend's error status directly (the driver's `CUresult` on CUDA), and `LaneControl::notify_retired` refuses new arms once the device is poisoned.
- On CUDA, `cuStreamAddCallback` is required when the backend loads; `cuLaunchHostFunc` cannot replace it without an explicit fault-sweep mechanism answering every armed retirement on context error. For a retirement armed on another stream waiting behind a faulted lane's marker, `LaneSubmit::poll_retired` pairs callback polling with an idle event query (`probe_fault`) that poisons the device so still-outstanding retirements settle with `POISONED_STATUS`.
- Both the CUDA backend and the `fake` backend (`FakeGpu`) uphold the same contract.

**Tests.** `euhedral-gpu/tests/cuda_retire_fault.rs` (`retirements_behind_a_trapping_kernel_deliver_device_error_once_without_hanging`, isolated single-test binary compiling a host-gated `asm("trap;");` kernel via NVRTC and proving all three CUDA retirement paths receive the non-zero driver fault status exactly once directly from `cuStreamAddCallback`) and `euhedral-gpu/tests/fake_shared_lane.rs` (`a_device_fault_delivers_its_error_status_once_to_a_shared_lane_retire_cell`).

## `SharedGraphCache` ages out failed-recording and unrecordable entries (`euhedral-gpu`) (2026-11-30)

**What.** `SharedGraphCache` now ages out failed-recording and unrecordable entries after a configurable number of completed cache uses (`DEFAULT_FAILED_AGE_OUT_USES = 1024` by default, configured via `SharedGraphCache::with_capacity_and_age_out` and read via `SharedGraphCache::failed_age_out_uses`), reuses cleared and expired slots in its lock-free failed-recordings table, and reports aged-out unrecordable marks in `GraphStats::aged_out_unrecordable`. `DEFAULT_FAILED_AGE_OUT_USES` and `MAX_FAILED_RECORDINGS` are re-exported at the `euhedral-gpu` crate root.

**Why.** Previously, a key whose recordings failed `MAX_FAILED_RECORDINGS` (3) times in a row stayed marked unrecordable forever, and cleared slots in the failed-recordings table were never reused, allowing the table to fill permanently over long runs.

**How to use.** Existing callers of `SharedGraphCache::new` and `SharedGraphCache::with_capacity` inherit `DEFAULT_FAILED_AGE_OUT_USES` with no API change. Callers that want a shorter or longer aging window construct the cache with `SharedGraphCache::with_capacity_and_age_out(instances, failed_age_out_uses)?`, which refuses `failed_age_out_uses == 0` with `GpuError::Invalid`. Read `cache.stats().aged_out_unrecordable` alongside `unrecordable_keys`.

**Semantics.**
- The aging clock is the monotonic count of completed cache uses (`replays + records + rerecords + directs`), adding no extra atomic update on replay hits and using no wall-clock time.
- Failure counts and unrecordable marks share one power-of-two lock-free table of 64-bit sequence-guarded `(seq, word, stamp)` slots with claim-verify-promote probe inserts, so transitioning to unrecordable, clearing on success (`recorded`), aging out, and reclaiming an expired slot are atomic, free of generation wraparound, and cannot leave duplicate slots for one key.
- An unrecordable key remains unrecordable until `failed_age_out_uses` completed cache uses have elapsed since it was marked. Once aged out, `GraphStats::aged_out_unrecordable` increments exactly once (whether aged out on lookup or reclaimed by another key's probe), its slot is reused, and the key receives a fresh set of `MAX_FAILED_RECORDINGS` recording attempts.
- A body that requests a library stream (`LaneStream::raw_stream`) and later ages out is re-detected by the host-only probe without attempting a device capture and continues to run directly on every unit.
- `GraphCache` (the single-owner lane cache) has no failed-recordings or unrecordable table and is unchanged apart from carrying the new zero-initialized `GraphStats::aged_out_unrecordable` field.

**Tests.** `euhedral-gpu` (`graph_cache::shared_tests`): `with_capacity_and_age_out_refuses_zero_uses`, `an_unrecordable_key_ages_out_after_the_configured_uses_and_records_again`, `an_aged_out_key_gets_a_fresh_set_of_recording_attempts_and_can_become_unrecordable_again`, `an_unrecordable_key_with_a_stale_instance_ages_out_and_rerecords_when_its_shape_changes`, `cleared_and_aged_out_failed_slots_are_reused_across_more_keys_than_the_table_holds`, `duplicate_slot_race_keeps_one_slot_and_counts_every_failure`, `concurrent_slot_zero_churn_and_failed_recordings_never_duplicate_or_lose_counts`, `slot_reuse_past_generation_wraparound_never_bricks_or_prematurely_expires`, `check_unrecordable_re_reads_slot_when_expired_entry_is_concurrently_reclaimed`, `concurrent_age_out_of_one_unrecordable_key_counts_once`, and `a_library_work_key_that_ages_out_reprobes_without_capturing`.

## Guard `Completions` drop/cancel finalizers against panics and clarify `complete()` docs (`euhedral-graph`) (2026-11-29)

**What.** `Completions::drop`, `Completions::cancel`, `AfterRelease::drop`, `serve_requests`, and `reap_entered` now wrap every `frame.do_finally()`, marker reachability check during cancel, and user-object drop (`Ready`, `Wake`, `Pending`) in `catch_unwind(AssertUnwindSafe(...))`, log caught panics, and also guard dropping each caught panic payload inside `catch_unwind`. Updated `Completions` docs (`euhedral-graph/src/completions.rs`, `euhedral-graph/README.md`, `GLOSSARY.md`) to document what `complete()` does with pending and racing entries and what happens to entries whose condition never arrives while alive.

**Why.** An unguarded panicking `do_finally()` (or panicking panic-payload drop) during `Completions::drop` or `cancel_late` skipped `do_finally()` on all remaining entries, left `pending`/`waiting` un-decremented on late-entry sweeps, and aborted the process when `Completions` dropped during an active unwind. The previous docs also stated "complete only once pending is zero" as a general invariant rather than explaining `Closed`-marker cancellation and never-arriving entries.

**How to use.** No API changes. Callers still must not register new entries after `complete()` (which cancels immediately and panics in debug builds), and lane-pool owners still wait for `pending() == 0` before completing and dropping the pool if they want in-flight marker registrations emitted rather than leaked.

**Semantics.**
- During `Completions::drop`, every pending entry in `incoming`/`lists` (`ends`) and every ready frame in `out.held` and `out.ready` runs its finalizer inside `catch_unwind`, with caught panic payloads dropped inside `catch_unwind` as well. A panicking finalizer (including one whose panic payload panics on drop) logs an error, never skips remaining frames, and never aborts an active outer unwind.
- During `cancel_late` (via `reap()` or `sweep()`), every entry behind the `Closed` marker runs its guarded cancellation in order and `pending`/`waiting` are always decremented for the full batch.
- `complete()` offers one `Closed` marker and stops poll-frame pushes: entries behind the marker are canceled via `do_finally` without `execute` by the next poll, a sweep, or the last drop; entries ahead of the marker stay pending until polled by hand or canceled on the last drop (leaking unreached markers and unarrived retirement cells). Entries whose condition never arrives while the source is alive stay pending and keep their resources alive.

**Tests.** `euhedral-graph` (`completions::tests`): `dropping_with_panicking_finalizers_still_finalizes_remaining_frames_in_order`, `dropping_during_an_outer_unwind_finalizes_all_frames_without_aborting`, and `a_panicking_late_finalizer_still_cancels_remaining_late_entries_and_clears_pending` (all three fail on the previous code), plus `complete_with_pending_and_late_entries_cancels_via_do_finally_without_execute`.

## Zero-allocation test coverage for the `Elsewhere` pooled `Retire` frame path (`euhedral-graph`, test) (2026-11-29)

**What.** Adds `a_held_quantum_ref_retires_in_one_pooled_frame_with_no_allocations_after_warm_up` to `euhedral-graph/tests/stage_graph_lane_less_alloc.rs` and switches that test binary's counting allocator from a process-wide atomic to a thread-local `Cell` so multiple tests in the binary measure allocations independently. No production code changed.

**Why.** `stage_graph_lane_less_alloc.rs` previously dropped each quantum's `QuantumRef` immediately after `StageGraph::start`, so every measured quantum concluded inline in its own last stage frame (`Ends::OwnFrame`) and never exercised the `Ends::Elsewhere` pooled `Kind::Retire` frame path.

**How to use.** No API or behavior changes.

**Semantics.** Production execution is unchanged. The new test keeps each quantum's `QuantumRef` across the initial stage-frame drain across completed, killed, and failed quanta, verifies the quantum remains live while held and does not retire inline inside `Drop`, then drains the stage queue a second time to run the offered `Kind::Retire` frame. Across the measured rounds after warm-up, it asserts zero allocations, exactly one extra frame (`Kind::Retire`) per quantum, and clean retirement of every quantum (`live() == 0`).

**Tests.** `euhedral-graph`: `stage_graph_lane_less_alloc::a_held_quantum_ref_retires_in_one_pooled_frame_with_no_allocations_after_warm_up` (verified against a temporary non-pooled `offer_retirement` mutant to fail deterministically with 2 allocations per measured quantum while the existing own-frame test still passes) and `stage_graph_lane_less_alloc::a_quantum_with_no_lane_allocates_nothing_after_warm_up_and_runs_only_its_stages_frames`.

## Document and pin the `Stage::abandoned` external-edge arrival contract (`euhedral-graph`) (2026-11-29)

**What.** States as an explicit contract in `Stage::abandoned`, `ExternalEdge`, the `stage_graph` module docs, `StageGraph`, `euhedral-graph/README.md`, `euhedral-graph/GLOSSARY.md`, and `GLOSSARY.md` that none of a quantum's `Stage::abandoned` hooks run while any `ExternalEdge` targeting that quantum is still outstanding, and derives that contract from the lower-crate guarantees of `euhedral-core` and `euhedral-data-structures`. Adds deterministic unit tests in `euhedral-graph/src/stage_graph.rs` pinning the contract.

**Why.** `StageGraph` already holds one live count per incoming `ExternalEdge` on the target quantum from `StageGraph::start` until arrival, so `Stage::abandoned` never runs prematurely, but this ordering was previously implicit rather than stated as a contract derived from lower-crate guarantees or pinned directly by unit tests.

**How to use.** No API or production behavior changes. Callers implementing `Stage::abandoned` may rely on every `ExternalEdge` targeting that quantum having arrived before `abandoned` runs, even when the quantum was killed or an earlier stage failed.

**Semantics.**
- While any `ExternalEdge` targeting a quantum is outstanding, none of that quantum's `Stage::abandoned` hooks run — whether the quantum is pre-killed, killed mid-flight, or fails in an earlier stage.
- Every `Stage::abandoned` hook runs strictly after every incoming `ExternalEdge` arrives — after normal upstream submission or after the upstream quantum finishes its own `Stage::abandoned` hooks and sweeps its waiters on upstream kill or failure. For an `EdgeKind::Completion` edge carrying upstream markers, if the target quantum is unhalted at arrival the edge's live hold passes to killable marker frames: an unkilled failing target waits for those upstream markers to complete before `abandoned` runs, whereas killing the target mid-flight cancels those marker frames immediately so `abandoned` runs without waiting for unreached upstream markers (a target already halted at arrival skips marker frames altogether).
- With multiple external edges targeting the same quantum, `Stage::abandoned` runs only after the last external edge arrives (and any still-live completion marker frames finish).
- The contract derives from `euhedral-core`'s single-finalizer frame lifecycle (`AbstractExecutor::run`, `Frame::do_finally` / `do_finally_with_error`, `FrameHeader` kill switches, and `FrameSink::offer`'s accept-or-return contract) and `euhedral-data-structures`'s release-acquire queue publication (`MpmcQueue` pools and `MpscQueue` sinks/completions), combined with `StageGraph`'s `Release`/`AcqRel` live count (`roots + 1 + edges` at `start`) and each upstream stage's `AcqRel`-sealed `TakeAllStack`.

**Tests.** `euhedral-graph` (`stage_graph::tests`): `abandoned_waits_for_outstanding_external_edge_when_killed_or_failing_early`, `abandoned_runs_strictly_after_upstream_arrival_on_submit_completion_kill_and_failure` (including unkilled failing, mid-flight killed, and pre-killed `EdgeKind::Completion` subcases), and `abandoned_waits_for_the_last_of_multiple_external_edges_to_arrive` (all three fail when the external-edge live-count hold is removed).

## The 8-worker allocation test judges the pools, not the interleaving (`euhedral-graph`) (2026-11-29)

**What.** Test change only; no product code changed. `stage_graph_alloc_threads.rs` no longer asserts that the allocations after warm-up stay under `3 * 8 * 32`. The pools were checked against it and are correct: a take makes an object only when the queue is empty (or after 65,536 failed polls with something in it, which is the documented bound on a take that never waits), and a frame comes back in `recycle`. The 8 workers now run inside `thread::scope` with drop guards for shutdown and panic detection, a start gate so all workers are live before counting begins, and one shared hang-guard deadline on every threaded wait.

**Why.** The previous bound counted 8 frames out at once per quantum (4 stages, 4 boundaries) and 3 allocations per frame. A quantum can also have its retirement frame out, so 9, and each `GraphFrame` makes up to 4 allocations over its lifetime (the boxed frame, its `Arc<HostBack>` slot, and its `inputs` and `waits` marker lists). The highest number of frames out at once is reached only when workers are preempted at the wrong moments, so warm-up reached it on some runs and not on others; on a loaded runner the pools grew past 8 per quantum, which is what they are meant to do, and the test failed.

**How to use.** Nothing to change.

**Semantics.**
- One thread drives 4-stage, 4-lane quanta in a fixed order; after warm-up it allocates exactly nothing, the same every run.
- 8 workers run the same quanta; the allocations of the whole run are bounded by what the pools can ever be asked for: `BATCH` quanta in flight plus one lagging frame and run per worker, each at most what the first, cold quantum cost (measured by the test) plus 9 frames of 4 allocations each. No count of the interleaving is asserted.
- Threaded waits fail fast on a worker panic or a generous shared deadline, and a drop guard stops the workers on unwind before `thread::scope` joins them.

**Tests.** `quanta_reuse_pools_single_threaded_and_across_8_workers` (`euhedral-graph/tests/stage_graph_alloc_threads.rs`).

## `AsyncIo` finishes reaped frames on drop and documents unbounded reaping (`euhedral-io`) (2026-11-29)

**What.** `Front` now implements `Drop` to finish every reaped continuation frame that was not yet handed out (`out.held`, then `out.ready`) through `Frame::do_finally` in hand-out order, catching panics in each finalizer and its panic-payload drop so later frames still finalize and unwinding drops cannot abort. Documentation on `AsyncIo`, `Front`, `AsyncIo::reap`, and `euhedral-io/README.md` states both the drop finalizer contract (including panic containment) and why reaping drains all completed engine operations regardless of banked demand while `request` and `pull` enforce demand at hand-out.

**Why.** `Front` previously had no `Drop` implementation, so dropping the last reference to an `AsyncIo` while frames sat in `out.held` or `out.ready` dropped them plainly without invoking `do_finally` (unlike `Completions`, which finishes both queues on drop). In addition, `Front::reap_ready` polls the engine with an unbounded room check (`&mut || true`) rather than capping by banked demand, and that contract needed to be stated explicitly rather than left implicit.

**How to use.** No API changes. Continue to call `AsyncIo::complete` once `pending()` reaches zero during orderly shutdown. If an `AsyncIo` is dropped while already-reaped frames remain in `held` or `ready`, each such frame now has its `do_finally` called without `execute`; unreaped operations still in flight in the engine still run no continuation (their buffers are leaked by kernel-ring engines and freed by the positional engine).

**Semantics.**
- On the last drop of an `AsyncIo` (dropping `Front`), `out.held` is drained oldest-first and then `out.ready` is drained in reap order, invoking `Frame::do_finally` on every frame without running `execute` or `do_finally_with_error`. Each `do_finally` call and any panic-payload drop are caught so a panicking finalizer neither skips later frames nor aborts the process when `Front` drops during an unwind.
- `Front::reap_ready` drains all completed operations from the engine regardless of banked `demand`: reaping and hand-out are separate layers, kernel completion queues must stay drained so backlogged operations can submit and multi-piece operations can advance, hand-driven `reap`/`pull` and lattice `pull` carry zero banked demand, and queued reaped frames remain bounded by the caller's in-flight submissions (`pending`).
- `request` and `pull` strictly enforce `demand` and `stop` at hand-out and never deliver more frames than requested.

**Tests.** `euhedral-io` portable unit tests (`lib.rs`, `tests`): `dropping_front_finishes_held_and_ready_frames_in_hand_out_order`, `dropping_front_finishes_ready_frames_when_none_are_held`, `dropping_front_finishes_held_frame_when_ready_is_empty`, `dropping_front_contains_finalizer_panics_across_held_and_ready`, `dropping_front_during_unwind_contains_finalizer_panics_without_aborting`, and `reap_ready_drains_engine_regardless_of_demand_while_hand_out_caps_delivery`. `euhedral-io` integration tests (`tests/key_frame.rs`, both `io_uring` and `positional` engines): `dropping_async_io_finishes_reaped_held_and_ready_frames_via_do_finally` and `reap_drains_completed_operations_with_zero_demand_while_request_caps_delivery`. The drop tests fail on the previous code's missing `Front::drop` or unguarded `do_finally` calls.

## Deterministic unit tests pin `Server`'s `max_connections` accept cap (`euhedral-net`) (2026-11-29)

**What.** Added deterministic unit tests in `euhedral-net/src/server.rs` (`mod tests`) covering `ServerConfig::max_connections` at `0`, `1`, and `2`, driving the listener's event loop synchronously on the test thread while accepted connections and `AsyncIo` run on a real lattice.

**Why.** Verifying the connection cap solely through end-to-end observation cannot directly assert `ListenerState::accepting` right after each `Accepted` and `Closed` transition without races or timing windows, and adding test counters on the hot path would cost production builds. Driving `Shared` directly in `#[cfg(test)]` keeps production builds unchanged while pinning `arm_accept`'s exact boundary condition and re-arm behavior.

**How to use.** No API or runtime behavior changes. Run `cargo test -p euhedral-net --lib server::tests::max_connections` to execute the cap tests.

**Semantics.** No change to `Server` behavior: `arm_accept` arms an accept while `open < max_connections`, withholds arming once `open >= max_connections` (including `max_connections == 0` and `Retry` events at the cap), and re-arms accept on `ListenerEvent::Closed` once `open` drops below `max_connections` without double-arming when an accept is already in flight. No extra fields, counters, or instructions exist in non-test builds.

**Tests.** `euhedral-net` unit tests (`server::tests`): `max_connections_zero_never_arms_accept`, `max_connections_one_withholds_accept_at_cap_and_rearms_on_close`, and `max_connections_two_keeps_accept_armed_below_cap_then_withholds_and_rearms_on_close` (all three fail deterministically if `>=` in `arm_accept` is weakened to `>`, and the non-zero cap tests fail deterministically if `ListenerEvent::Closed` omits `arm_accept`).

## `Planner::orders_pending` counts before offering, and `GiveBacks` / `Moves` use `MpscQueue` (memory) (2026-11-29)

**What.** `Planner::claim_or_reclaim` now increments `orders_pending` before offering a give-back order to its queue, and rolls back `orders_pending` and the `ordered` byte counters cleanly if an offer were ever refused. Both `Planner`'s give-back order queue and `Mover`'s move completion queue now use unbounded `MpscQueue` instead of `MpmcQueue`, with the single `Consumer` handle held inside `GiveBacks`'s and `Moves`'s `SourceCell` state; `Mover::finish_task` delivers inline rather than silently dropping if an offer were ever refused.

**Why.** Incrementing `orders_pending` after `offer` allowed a worker calling `GiveBacks::pull` or `GiveBacks::request` immediately after publication to decrement `orders_pending` past zero (underflowing transiently to `u64::MAX`). Both queues have multiple producers and a single consumer serialized by `SourceCell`, so `MpmcQueue`'s consumer lock was unnecessary and `MpscQueue` makes the single-consumer role structural.

**How to use.** Nothing changes for callers: `Planner::claim_or_reclaim`, `Planner::orders_pending`, `Planner::give_backs`, `Mover::moves`, and `GiveBacks`/`Moves` keep the same public API.

**Semantics.** `Planner::orders_pending` never underflows when a worker drains an order immediately after it is offered. Both queues remain unbounded chunked queues (`MpscQueue::new`) and deliver any number of queued orders or completions across chunk boundaries without dropping. Neither queue panics on a refused offer: `Planner::claim_or_reclaim` rolls back its accounting (`orders_pending`, per-slot `ordered`, and location `ordered`) and omits the order from `ClaimResult::Reclaiming`, while `Mover::finish_task` invokes the handler directly.

**Tests.** `planner::tests::orders_pending_never_underflows_when_drained_immediately_after_offer` (unit test with a deterministic post-offer hook; fails on the previous post-offer increment with `u64::MAX`), `more_than_one_chunk_of_give_back_orders_delivers_every_order_without_dropping` (`euhedral-memory/tests/planner.rs`), and `more_than_one_chunk_of_move_completions_delivers_every_completion_without_dropping` (`euhedral-memory/tests/tiers.rs`).

## Service-time finalizer exclusion test uses deterministic lifecycle gates (`euhedral-core`) (2026-11-29)

**What.** Rewrites `impls::base_cloneable::tests::the_service_time_is_execute_alone_not_the_finalizer` to pause a single metered worker at `execute` and finalizer boundaries with deadline-bounded gates instead of spinning and asserting wall-clock bounds on the mean service time. Removes the test-only `SlowFinalizer` fixture and `spin` helper.

**Why.** Asserting wall-clock bounds on mean service time depended on host scheduling and could fail under OS preemption on a loaded runner even when every finalizer was excluded from `service_time`.

**How to use.** No production API or behavior changes.

**Semantics.** Production execution and metrics recording are unchanged. The test submits live frames covering `Ok`, `FrameError::Cancelled`, and `FrameError::Failed`, plus a dead frame whose kill switch is set, one at a time on a single-worker metered lattice. Reading the metrics snapshot from the test thread outside the worker's hot scope, it checks that `service_time` is unchanged while `execute` is running, already incremented when `do_finally` or `do_finally_with_error` begins, unchanged after the finalizer and worker cycle finish, and untouched by a dead frame.

**Tests.** `euhedral-core`: `impls::base_cloneable::tests::the_service_time_is_execute_alone_not_the_finalizer` passes deterministically without wall-clock assertions and fails when `time_execute` is mutated to include or also time `do_finally`.

## The running-worker reset test waits for the reset request instead of sleeping (`euhedral-core`, test) (2026-11-29)

**What.** `a_running_worker_resets_itself` in `euhedral-core/src/control_plane/fragment/tests.rs` no longer sleeps before opening the receiver gate. It runs `ControlPlaneFragment::reset` inside `thread::scope`, waits with `wait_until` until `fragment.reset_requested` is published (or the reset thread finishes), opens the gate via a drop guard, and asserts that the worker completed the reset (`reset_completed == 1`). No production code changed.

**Why.** The test slept 20 ms after spawning the reset thread before opening the receiver gate. Under load, the reset thread could fail to publish `reset_requested` before the sleep ended, allowing the unblocked worker to drain all 49 queued frames before the reset ran and failing `assert!(cleared > 0)`.

**How to use.** Nothing to change.

**Semantics.**
- Because frame 0 is the first frame the worker runs, its initial cycle batch limit is 2. While the worker is held on frame 0, frames `1..50` are queued and the test waits until `reset()` increments `reset_requested`.
- Once `reset_requested > 0` is observed with `Acquire` ordering, opening the gate allows the worker to take at most one more frame in that cycle before entering the next cycle and running `handle_reset_request`, strictly guaranteeing `cleared > 0` and `received + cleared == 50` under arbitrary scheduling delays.
- A drop guard opens `fixture.receiver` on unwind before `thread::scope` joins the reset thread, preventing hangs on failure.

**Tests.** `euhedral-core`: `control_plane::fragment::tests::a_running_worker_resets_itself`.

## Stage counts are unbounded and unknown stage ids are refused by return value (`euhedral-graph`) (2026-11-29)

**What.** `StageId` widens from `StageId(pub u16)` to `StageId(pub usize)`, and `StageGraphSpec::stage` no longer caps a graph at 65,536 stages or panics. `Placement::Fixed` and `LanePool::choose` take `usize` stage indices instead of `u16`. `StageGraphSpec::edge` now returns `Result<&mut Self, GraphError>` and refuses any `from` or `to` id that names no stage in the spec. `StageGraph::start` now returns `Result<QuantumRef, StartError<Q>>` (re-exported at the crate root) and refuses any `ExternalEdge` whose `to_stage` or `from_stage` names no stage, handing `quantum` back inside `StartError`.

**Why.** `StageGraphSpec::stage` panicked on the 65,537th stage (`u16::try_from`), and `StageGraph::start` panicked on an out-of-range `ExternalEdge` (`to_stage` asserted, `from_stage` indexed past the upstream run's stage slice). The stage count belongs to the caller's memory budget, and invalid stage ids are refusals returned as values rather than panics.

**How to use.** Construct `StageId` from `usize` (or use the ids returned by `StageGraphSpec::stage`), handle `Result` from `StageGraphSpec::edge` (`spec.edge(a, b, kind)?`) and `StageGraph::start` (`graph.start(quantum, kill, external)?`), and pass `fn(usize) -> usize` to `Placement::Fixed`.

**Semantics.**
- `StageGraphSpec::stage` accepts any number of stages a `Vec` can hold and cannot panic on a count limit; memory is the caller's responsibility.
- `StageGraphSpec::edge` checks both endpoints against the stages already added; on an unknown id it leaves `edges` unchanged and returns `Err(GraphError::UnknownStage(id))`. `StageGraphSpec::validate` and `StageGraph::new` keep the same check.
- `StageGraph::start` validates every `ExternalEdge`'s `to_stage` against this graph and `from_stage` against the upstream quantum before binding `quantum` or incrementing `live()`. On refusal, every earlier staged external edge's pin is released, the pooled run returns to the pool, nothing starts, and `Err(StartError { quantum, error })` returns the quantum to the caller. After warm-up, valid starts still allocate nothing.
- Topology construction, path predecessors, cycle reporting, `Placement::Fixed`, external-edge delivery, stage failures and hook panics preserve the full `usize` stage id without narrowing.

**Tests.** `euhedral-graph`: `a_graph_with_more_than_65536_stages_builds_and_runs_to_its_sink` (builds and runs two 65,537-stage quanta with `Placement::Fixed` and an external edge on `StageId(65_536)`), `an_edge_naming_a_missing_stage_is_refused` (refuses out-of-range `from` and `to` on `edge` and `validate`), `start_refuses_an_external_edge_naming_a_missing_stage_and_hands_the_quantum_back` (refuses out-of-range `to_stage` and `from_stage`, rolls back earlier pins, and reuses the pooled run), `wide_stage_ids_survive_cycles_failures_and_hook_panics` (cycles, failures and hooks at `StageId(65_536)`), and `a_fixed_placement_is_a_function_of_the_stage_whichever_thread_asks` (stage index 65,536 in `lanes.rs`).

## Deterministic host-gated span test in `cuda_launch_alloc` (`euhedral-gpu`) (2026-11-29)

**What.** `euhedral-gpu/tests/cuda_launch_alloc.rs` replaces the fixed-cycle `spin` kernel in `warm_launches_updates_and_replays_allocate_nothing_and_a_span_reads_without_waiting` with a host-gated `wait_flag` kernel (added to `euhedral-gpu/tests/kernels/ops.cu` and regenerated in `ops.ptx`) backed by device-mapped pinned host memory (`CU_MEMHOSTALLOC_DEVICEMAP`), and removes its wall-clock pass/fail bounds.

**Why.** The test previously asserted that the first `span_poll` finished within a fixed wall-clock window and that a fixed-cycle spin ran for more than a fixed duration floor. Because a cycle-count loop finishes in less wall-clock time at higher GPU clock frequencies, the duration floor failed intermittently on unchanged product code, and wall-clock bounds violate deterministic testing rules.

**How to use.** No API changes. Run the device test under a GPU grant with `cargo test -p euhedral-gpu --features cuda --test cuda_launch_alloc`.

**Semantics.** The test allocates two cache-line-separated `AtomicU32` flags (`started` and `release`) in device-mapped host memory. After `span_begin`, launching `wait_flag`, and `span_end`, the host waits (under a hang deadline) for `started` to become non-zero, proves `span_poll` returns `Ok(None)` without waiting while the kernel is held, stores `release = 1` (`Release`), polls (under a hang deadline) until `span_poll` returns `Ok(Some(duration))`, asserts `duration > Duration::ZERO`, and confirms a second `span_poll` on the freed span returns an error. A drop guard declared after the stream always sets `release = 1` on panic unwind before the stream drops and synchronizes, and before the mapped host memory is freed. Existing zero-allocation assertions for direct launches, graph updates/replays, and warm graph-cache hits are unchanged.

**Tests.** `euhedral-gpu/tests/cuda_launch_alloc.rs`: `warm_launches_updates_and_replays_allocate_nothing_and_a_span_reads_without_waiting` passes on the GPU without skipping or relying on wall-clock pass/fail bounds.

## Reused `Args` buffers zero alignment padding so equality matches fresh ones (`euhedral-gpu`) (2026-11-29)

**What.** `Args::push` zeroes alignment padding bytes between arguments, `Args::arg` delegates to `Args::push`, `Args::assign` copies only the used storage words, and `Args` implements `Eq`.

**Why.** Reusing an `Args` buffer with `clear()` and `push()` across mixed alignments (for example a `u64`, then `clear()`, then a `u32` and a `u64`) left stale bytes from earlier uses in the alignment gap between arguments. Because `PartialEq` compares the used prefix of the backing storage, a reused `Args` compared unequal to a freshly built one with identical arguments, causing debug replay checks to panic and graph updates to rewrite unchanged kernel nodes.

**How to use.** No API changes. Reuse `Args` buffers via `clear()` and `push()` or `assign()` as before; equality depends only on the argument layouts and values.

**Semantics.** Every alignment padding byte within the used storage prefix is zeroed on append, and `Args::set` writes only within an existing argument slot's bytes. `PartialEq` and `Eq` compare argument layouts and bytes regardless of prior buffer contents, and `Args::assign` copies only the source's used storage words without allocating when the target's capacity is already sufficient.

**Tests.** `euhedral-gpu` unit tests (`args::tests`): `reused_args_with_alignment_padding_compares_equal_to_fresh` and `assign_after_clear_preserves_equality_with_mixed_alignments` (both fail on the previous code), plus `different_argument_values_compare_unequal_after_reuse`.

## Windows handle joins preserve non-87 errors and isolate claims against concurrent `forget` (io) (2026-11-29)

**What.** On Windows, `poll_joins` now retries `join_port` for a held operation whose handle has no recorded route (instead of unconditionally failing with `InvalidInput` "belongs to another completion port"), and `HandleStates` now stores a 62-bit monotonic claim generation (`ClaimToken`) alongside each handle's route state so `JoinClaim` only advances or clears its own `Joining` claim, while `HandleStates::clear` (`forget`) clears only settled routes (`Joined` and `Ring`) and leaves in-flight `Joining` claims to their owners.

**Why.** When a claimer's `associate` failed with a non-87 error (such as `ERROR_INVALID_HANDLE` or `ERROR_NOT_ENOUGH_MEMORY`) and cleared its claim, held operations on the same handle saw no state in `poll_joins` and were mislabeled as `InvalidInput` ("belongs to another completion port"). Separately, a `forget` racing an in-flight join cleared the active `Joining` claim, causing a succeeding `associate` to lose its `Joined` state (so later operations were refused) or allowing a second thread to claim `Joining` concurrently and have its claim corrupted or its `associate` refused with error 87 on our own port.

**How to use.** Nothing to do; submission still never refuses a handle. Operations held behind a failing join now receive the real OS error (or succeed if a transient error clears) in their completion.

**Semantics.**
- A held operation in `poll_joins` that finds no state (or a stale `Ring` state for a socket) runs `join_port` itself: it launches on `Ready`, stays queued on `Pending`, and ends in its completion with the real OS error (or `InvalidInput` for error 87) on `Refused`.
- Every winning `HandleStates::claim` returns a fresh `ClaimToken`. `advance` and `clear_token` succeed only when the slot still holds that exact `(token, state)` pair; dropping `JoinClaim` never clears or advances another thread's claim.
- `HandleStates::clear` clears `Joined` and `Ring` states and leaves `Joining` intact for its claimer. If `JoinClaim::settle` still returns `false`, `join_port` claims `Joined` only when the slot is empty, without disturbing another claim.
- Each handle slot stores the owner (`handle + 1`) and 64-bit state word separately, so every handle value except `usize::MAX` (`INVALID_HANDLE_VALUE`) fits.

**Tests.** `win::tests`: `a_held_operation_gets_the_real_error_when_the_claimers_associate_fails`, `a_held_operation_succeeds_when_a_transient_associate_error_clears`, `a_forget_during_a_join_does_not_lose_the_joined_state`, and `a_forget_and_competing_submit_during_a_join_do_not_corrupt_either_operation` all fail on the previous code; `a_stale_join_guard_never_clears_or_advances_another_claim` and `join_port_restores_joined_if_claim_was_cleared_before_settling` pin guard token isolation and settle-fallback recovery. `win::handles::tests`: `route_state_discriminants_round_trip` and `a_stale_token_never_advances_or_clears_a_later_claim_and_clear_leaves_joining_intact`.

## The Gitea repo check uses a git-only checkout under the system PATH (build) (2026-11-29)

**What.** The Gitea `check-repo` job replaces `actions/checkout@v4` with a git-only checkout step (`Check out the commit (gitea)`) that runs under `PATH=/usr/bin:/bin` and the job's absolute shell. No step in `check-repo` uses a `uses:` action.

**Why.** `actions/checkout@v4` defaults its `token` input to `${{ github.token }}` and launches `node` by name from the image's `PATH`. Because `/cache` precedes system directories on the image's `PATH` and an earlier pull request job can write to `/cache`, a planted `node` binary would receive the job token and could alter `GITHUB_ENV` or `GITHUB_PATH` for later token-holding steps.

**How to use.** Nothing to do. Every step of `check-repo` runs with `PATH=/usr/bin:/bin` and the absolute shell. Three steps hold `${{ github.token }}` in their environment: the checkout step, the forge fetch step, and the repo check step.

**Semantics.** The checkout step fetches `${{ github.ref }}` shallowly (`--depth 1`) with the token passed as a one-command HTTP header scoped to `${{ github.server_url }}` and `http.followRedirects=false`, writes no credentials to git configuration, fails if `FETCH_HEAD` does not equal `${{ github.sha }}`, and checks out detached `FETCH_HEAD`. A missing server URL or a moved ref fails the job.

**Tests.** `scripts/ci/test_workflow_twins.py` pins the checkout step's environment, exact script, and safety invariants, requires that `check-repo` has no `uses:` step and sets `PATH=/usr/bin:/bin` on every step, pins all three token holders, and tests that adding a `uses:` step or weakening the checkout or environment safety checks fails validation; the new checks fail on the previous workflow.

## The piece size of an `AsyncIo` read and send is the caller's setting (io) (2026-11-26)

**What.** `AsyncIoOptions` gains `read_piece`, `send_piece`, `write_piece` (positional engine and Windows), `attempts_per_poll` and `pieces_per_turn` (positional engine), and `ReadOptions` (non-exhaustive, built with `ReadOptions::with_piece`) with `AsyncIo::read_with` and `read_into_with` sets the piece of one read. `DEFAULT_PIECE` (256 KiB, the value every read, send and cut write used), `DEFAULT_ATTEMPTS_PER_POLL` (64), `DEFAULT_PIECES_PER_TURN` (4) and `MAX_PIECE` are public. `read` and `read_into` use the `AsyncIo`'s `read_piece`.

**Why.** Every read was cut to 256 KiB pieces issued one after another, so a large read of a file opened for direct I/O ran as a serial chain of round trips, each waiting for the one before. The cut is there so that a read the page cache serves (copied inside the submitting call) does not hold a worker; that reason does not hold for a direct file. The size is the user system's to choose, not the crate's.

**How to use.** `AsyncIo::open_with_options(AsyncIoOptions { read_piece: MAX_PIECE, ..Default::default() })` for an `AsyncIo` of direct files, or `io.read_into_with(file, offset, region, ReadOptions::with_piece(MAX_PIECE), then)` for one read among buffered ones. For a direct file keep the piece a multiple of the device's logical block size (4096 is safe). Callers that set nothing behave as before.

**Semantics.** A read or send goes in pieces of at most its size; one piece is one kernel read or send, and a short one is resubmitted for the rest as before. A size of 0 or above `MAX_PIECE`, or a count of 0, is refused where given (`open_with_options`, `read_with`, `read_into_with`), with an `InvalidInput` error naming the value and the limit, and nothing starts. The positional engine's per-visit budget of 64 attempts and its 4 pieces per turn were fixed; they are the defaults of the new settings. Their cost per piece differs by engine, and the option docs say how. All three engines (io_uring, positional, Windows) apply the read and send sizes; io_uring writes are unchanged (not cut below `MAX_PIECE`). Code that builds `AsyncIoOptions` by naming every field needs `..AsyncIoOptions::default()` now.

**Tests.** `euhedral-io` unit tests: a read with a piece issues pieces of that size, a read with `MAX_PIECE` goes whole and lands every byte, the `AsyncIo`'s option sets a plain read's piece, a bad size or count is refused naming it; on the io_uring stand-in, the positional engine and the Windows simulation, a read, a send and (positional, Windows) a write go in pieces of the size given, and the positional per-visit attempts and pieces per turn follow the options. `tests/io_owned.rs`: a direct read through the real ring with `MAX_PIECE` lands every byte.

## The Gitea repo check runs the pin alignment and the vendored-copy check (build) (2026-11-25)

**What.** The Gitea `check-repo` job runs forge's checker with `--pins`, so C5 (pin alignment) and C13 (a vendored copy of a published module is byte for byte that version's archive) run on every pull request. The step fails unless the output has the C5 pass line and a C13 line that compared at least one copy. Every step of the job runs under an absolute shell.

**Why.** Both checks were skipped, so a drifted vendored copy was caught only by the `bazel` job's own script, and a later forge change that dropped either check would have gone unseen.

**How to use.** Nothing to do. The job token reaches the checker as `FORGE_READ_TOKEN`. The checkout step receives the token through the action's default input; the fetch step and this step are the only ones that put it in their environment, and this one has `PATH=/usr/bin:/bin`.

**Semantics.** forge's registry branch is fetched with the token; a failed fetch fails the step. `scripts/ci/check_vendored_module.py` and the `bazel` job are unchanged.

**Tests.** `scripts/ci/test_workflow_twins.py` pins `--pins`, the exact script of the step (fail closed), the job's env and defaults, the token holders, the step's `PATH` and the absolute shell; it fails on the previous workflow.

## euhedral_build is a published version, and a check keeps the vendored copy equal to it (build) (2026-11-24)

**What.** `MODULE.bazel` names `euhedral_build` at the registry version `0.0.0-20261125015307`. `build/module` is that version's source. `scripts/ci/check_vendored_module.py` compares the two, and the Gitea `bazel` job runs it.

**Why.** A published `euhedral_rustee` must name a dependency its consumers can resolve: Bazel ignores the root's path override in a consumer, which then resolves the declared version from the registry. The root keeps the copy because GitHub-hosted jobs cannot reach the registry.

**How to use.** To bump, change the version in `MODULE.bazel`, replace `build/module` with the new archive's tree, and refresh the locks. `python3 scripts/ci/check_vendored_module.py <registry dir>` reports what differs.

**Semantics.** The check reads the version from `MODULE.bazel`, verifies the archive's sha256 against its `source.json`, and fails on any added, missing or changed file. It also fails on any `source.json` key besides `url`, `integrity` and `strip_prefix` (patches, overlay and the like change what Bazel builds) and on a `strip_prefix` other than `euhedral_build`; on a registry `MODULE.bazel` (the file Bazel resolves dependencies from) that differs from `build/module/MODULE.bazel` (read byte for byte, line ends included) in anything but the `version` string of the `module()` call, whose version must equal the pin (or the pin followed by `+` build metadata), or is missing; and on a version that `metadata.json` yanks (the message carries the reason) or does not list. It fails when the registry copy is missing. The generated BUILD files and the platforms are unchanged.

**Tests.** `scripts/ci/test_check_vendored_module.py`: a matching copy passes, as does one whose registry `MODULE.bazel` differs only in the `module()` version; one byte of drift, a tampered archive, an unpublished version, `patches`, `overlay`, an unknown `source.json` key, a changed `strip_prefix`, a registry `MODULE.bazel` with an added dependency or missing, a yanked version, a version absent from `metadata.json`, malformed `metadata.json`, CR line ends and a registry `module()` version other than the pin fail. The workflow twin test knows the Gitea-only step.

## euhedral-hashing's package leaves out the workspace toolchain pin test (build) (2026-11-24)

**What.** `euhedral-hashing/Cargo.toml` excludes `tests/toolchain_pin.rs` from the published crate. The test still runs in the workspace under Cargo and under Bazel.

**Why.** The test reads `mise.toml`, `rust-toolchain.toml` and `MODULE.bazel` from the workspace root, which a packaged copy does not have, so it panicked outside the workspace.

**How to use.** Nothing changes for a developer: `cargo test -p euhedral-hashing --test toolchain_pin` and `bazel test //euhedral-hashing:toolchain_pin_test` run it as before. `cargo package -p euhedral-hashing --list` no longer lists it.

**Semantics.** Only the packaged file list changes. The crate has no `publish = false`, so it stays publishable. The Bazel target and the BUILD file are unchanged.

**Tests.** `cargo package -p euhedral-hashing --list` omits `tests/toolchain_pin.rs` and keeps the other test files; `cargo test -p euhedral-hashing --test toolchain_pin` runs its three tests and passes; `bazel run //:gazelle -- -mode=diff` exits 0 and `bazel test //euhedral-hashing:toolchain_pin_test //:bazel_gen_stale_test` passes.

## The Windows path flags are the repository's, the output base is the machine's (build) (2026-11-24)

**What.** `--experimental_platform_in_output_dir`, `--experimental_override_platform_cpu_name=...=w` and `--compilation_mode=dbg` move from the GitHub Windows job's `user.bazelrc` into the repository's `.bazelrc` as `common:windows` lines. The job writes only `startup --output_base=C:/b`. The design document and the README give the path budget.

**Why.** MSVC's linker opens no path of 260 characters or more; with the four settings the longest path (a doc test's input in `euhedral-data-structures`) is 256. Only the output base is a machine path, so only it belongs in the machine layer; the rest are project flags (with `--platforms` set to the platform the cpu-name override names, so a plain local `bazel test //...` gets the short directory too) a Windows developer should not have to know.

**How to use.** On Windows, set a short output base in `user.bazelrc` (`startup --output_base=C:/b`; the personal layer, until forge's machine layer can set it). Linux and macOS read nothing new.

**Semantics.** The three lines apply only on a Windows host (`--enable_platform_specific_config`). A Windows build with a long output base still fails at link time (`LNK1181`). No source changes.

**Tests.** The workflow twins test pins the job's step and that the three lines are in `.bazelrc` (a deleted line fails only on Windows otherwise); forge's repository check accepts the file.

## RustEE's BUILD files come from the shared generator (build)

**What.** `tools/bazel-gen` (the `euhedral-bazel-gen` workspace member) is gone. `bazel run //:gazelle` and the stale test are forge's shared generator, `@euhedral_build//bazel-gen`, in the vendored `build/module`, configured by the new root `bazel_gen.toml`. The toolchain pin test moved to `euhedral-hashing/tests/toolchain_pin.rs`. The `bazel` CI job has a step "The BUILD files are generated" (`bazel run //:gazelle --config=ci -- -mode=diff`).

**Why.** One generator serves every Rust repo on the forge, so a fix or a new feature there reaches RustEE without a second copy to keep equal, and the Cargo workspace loses a member that only Bazel needed.

**How to use.** Nothing changes for a developer: `bazel run //:gazelle` writes the BUILD files, `-- -mode=diff` checks them, `bazel test //...` runs the stale test, and `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update` refreshes the locks. `cargo run -p euhedral-bazel-gen` no longer exists.

**Semantics.** The generated BUILD files are the same except for the removed package, the root's generated rules (`//:gazelle`, `//:bazel_gen_stale_test`, `bazel_gen.toml` in `workspace_sources`), the pin test's target in `euhedral-hashing`, and `CARGO_BIN_EXE_*` data for the benchmarks' smoke test (the shared generator gives an integration test its package's binaries). The stale test runs under Bazel only; a BUILD file added by hand outside the files the BUILD files gather is found by the diff-mode CI step. `Cargo.lock` and `cargo-bazel-lock.json` lose the generator's package. The Cargo build and every crate's dependencies and features are unchanged.

**Tests.** Each check of the old stale test fails on a changed manifest, a crate in only one of the two locks, a stray BUILD file (diff mode) and a differing toolchain pin (`mise.toml` or `rust-toolchain.toml`); `scripts/ci` tests pin the new CI step in both workflow files and no longer name a generator crate.

## The crate lock docs and checks say what is enforced (build) (2026-11-24)

**What.** `MODULE.bazel`, `.bazelrc` and `docs/design/bazel.md` no longer say a stale `cargo-bazel-lock.json` fails every Bazel command: with `lockfile` set, rules_rust treats the `crate` extension as reproducible and leaves it out of `MODULE.bazel.lock`, so a local Bazel build does not notice a stale crate lock. bazel-gen's stale test now compares every `Cargo.lock` package that is not a workspace member with the crates of `cargo-bazel-lock.json` (it compared registry packages only, so a git, sparse or out-of-workspace path dependency could never match). The CI step "The crate lock is current" also compares `Cargo.lock`, which a repin can rewrite. The consumer section says rules_rust takes the Rust toolchain from the root module only; stale text about SHA-256 and the lock check is fixed.

**Why.** A stated guarantee that nothing enforces misleads: the checks that hold are the CI step (feature and requirement changes included) and the stale test (packages and versions only).

**How to use.** Nothing changes for a developer: after `cargo update` or an edit of a `Cargo.toml` or `MODULE.bazel`, run `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update` and commit the locks (and `Cargo.lock` if the repin changed it).

**Semantics.** The stale test's failure message is unchanged; it now names any non-member package either lock lacks. The CI step fails when the repin changes `Cargo.lock` as well as the two lock files. No library source changes.

**Tests.** `a_git_sparse_or_path_package_is_compared_like_a_registry_one` in `tools/bazel-gen` (fails on the registry-only filter); the workflow twins test pins the step text in both workflow files.

## Two threads' first operations on one Windows handle both succeed (`euhedral-io`) (2026-11-24)

**What.** On Windows, two threads that make the first operation on one handle at the same time no longer refuse one of them with "the handle already belongs to another completion port". The engine records a handle's route (joining the port, on the port, or served by a ring) with one compare-and-set before it makes the system call, and the first claim decides for every thread. A thread that meets a join still in flight cannot tell a handle that is ours from another port's (the OS refuses both with the same error), and does not wait: its operation is accepted and held, and the next poll launches it once the join succeeded, or ends it with the refusal if the handle belongs to another port. A file for which one thread took a ring route and another, with no ring, was about to join the port is likewise decided once: the thread without a ring has its operation taken and ended with the ring-served error.

**Why.** The engine called `associate` and recorded the handle after it returned. A second thread whose own call was refused (the handle was ours by then) looked the handle up before the first had recorded it, and failed a correct operation (seen in CI on a runner that served the file through the port). The route check of a file had the same gap between the ring decision and its record.

**How to use.** Submit never refuses a handle on Windows. A handle of another port (the claimer's `associate` answers 87), a ring-served file used by a thread with no ring, and a handle the engine cannot hold are all taken like any operation and end in their completion with the error (`InvalidInput`, the ring-served error, "too many handles"), through the failed-operations path of the next poll. A first operation on a handle that another thread is joining may end a poll later than usual. Submit returns an error only for what it cannot take (a handle that would block or skip the port, a full operation table). Code that matched on a submit-time `InvalidInput` for these handles reads the completion instead.

**Semantics.**
- Exactly one thread calls `associate` for a handle; a refusal or an error removes its claim, so no mark is left behind.
- A refusal ends the operation in its completion once, whether it was decided by this thread's call, by another thread's, or at once.
- An operation held for a join is launched on the first poll after the join succeeded, or ended once with `InvalidInput` if it was refused; a cancel or a time limit meanwhile ends it as for any operation that is being issued.
- `forget` clears the handle's route, as before.

**Tests.** `win::tests`: `a_second_first_operation_during_a_join_is_held_until_it_ends_and_then_runs` and `a_file_one_thread_joins_while_another_makes_its_ring_goes_to_the_port_for_both` fail on the old code; `a_handle_that_belongs_to_another_port_is_taken_and_ends_with_the_refusal`, `a_file_a_ring_serves_is_taken_by_the_port_route_and_ends_with_the_refusal` and `a_handle_the_set_cannot_hold_is_taken_and_ends_with_an_error` fail on the old code (submit refused); `a_handle_on_another_port_is_refused_to_both_threads_and_leaves_no_claim` and `a_thread_without_a_ring_never_joins_a_file_a_ring_serves` pin the refusals in the race. `win::handles::tests`: one claimer wins of racing threads.

## Another Bazel module can depend on RustEE (build) (2026-11-24)

**What.** `crate.from_cargo` sets `lockfile = "//:cargo-bazel-lock.json"` and the file is committed, so a module that depends on `euhedral_rustee` resolves (Bazel refused a non-root crate_universe repository without a lock). `cargo-bazel-lock.json` has the same `eol=lf` entry as `MODULE.bazel.lock`. The stale test's check of `MODULE.bazel.lock`'s manifest digests (which the lock no longer records) is replaced by a comparison of `Cargo.lock`'s registry packages with the crates of `cargo-bazel-lock.json`, and the `bazel` CI job repins a copy of the tree and fails when either lock changes.

**Why.** crate_universe's digest does not cover `Cargo.lock` or a manifest's contents (checked on rules_rust 0.75.0), so a `cargo update` without a repin would otherwise build the old crate versions without a word.

**How to use.** After `cargo update`, or an edit of a `Cargo.toml` or `MODULE.bazel`, run `CARGO_BAZEL_REPIN=1 bazel mod deps --lockfile_mode=update` and commit `cargo-bazel-lock.json` and `MODULE.bazel.lock`. A consumer declares its own `euhedral_build` override and has a root `BUILD.bazel`; the target is `@euhedral_rustee//euhedral-core:euhedral_core` (docs/design/bazel.md, "Using RustEE from another Bazel module").

**Semantics.** No library code, `Cargo.toml` or `Cargo.lock` changed. The repin is deterministic.

**Tests.** `the_lock_check_names_a_package_only_one_lock_has` (a planted version mismatch) and `the_crate_lock_matches_cargo_lock` in `tools/bazel-gen`; with `cargo update -p cfg-if --precise 1.0.4` the second fails naming both versions.

## The net stop test makes a connection whose server half the kernel lost say so (`euhedral-net`, test) (2026-11-24)

**What.** `a_stopped_server_refuses_new_connections_while_a_request_drains` sends one byte (`G`, the start of a request) on each connection that got in after the stop before it reads it, connects in batches of at most 32, and reads every connection of a batch to its end (closed, reset or aborted) before it starts the next, until a connect is refused. Its failure message names the server's `accepted` and `open` counts, whether a refusal was seen, and the connection's addresses. The server is unchanged.

**Why.** The test failed about once in 200 runs of the whole `server` test binary on a loaded machine (and once under `bazel test //...`): a connection that got in before the listener closed was neither closed nor reset within 20 s. A run caught with the kernel's socket table at the failure showed the client's socket established and no socket at all on the server's side for that pair of ports: not held by the process, not in the accept queue, not a pending handshake. The server had accepted only the connection with the request in flight. So the kernel lost the server half of a handshake it was completing as the listener closed, sent the client nothing, and a client that sends nothing never learns. The server never had that connection and cannot close it. The same happens at a full listen backlog (128 for a standard-library `TcpListener`), where Linux drops the last ACK of a handshake the client saw complete (`tcp_abort_on_overflow` is 0): a scratch run with backlog 8 and 32 concurrent connects left one client in that state after the close. A byte sent on such a connection is answered with a reset, since no socket owns its ports; on a connection the server holds it is the start of a request, which the stop must close as it closes an idle connection, so a server that kept either open still fails the test.

**How to use.** Nothing changes for callers. A client of a stopping server that sends nothing may not learn that a connection racing the close is gone; that is the kernel's behaviour, not the server's.

**Semantics.**
- A connection the server accepted before or after the stop is closed by it at once (it carries no request).
- A connection in the backlog when the listener closes is reset by the kernel.
- A handshake the kernel was completing as the listener closed (or dropped at a full backlog) has no server socket; its client hears of it only when it sends.

**Tests.** The test itself. It cannot fail on the old code on demand: the loss needs the client's last ACK to meet the listener's close. Counted runs of the whole binary: old test 1 failure in 200; the batches alone 1 in 200 (the case above); with the byte, no failure in about 420 runs (stopped there).

## The Bazel generator sees harness in a multi-line target array, skips every `target/` and names an unreadable directory (build) (2026-11-24)

**What.** `euhedral-bazel-gen` refuses a `harness` key inside a target array written over several lines (`test = [\n { name = "t", harness = false },\n]`), as it already did on one line. The disk walk for stray BUILD files skips every directory called `target`, not only the root one, and its error for an unreadable directory names the directory. `scripts/ci/affected.py` treats a BUILD or BUILD.bazel file under `docs/` as a BUILD file outside every member (everything), not as documentation.

**Why.** A multi-line inline target array lost `harness = false` silently, a member's `target/` (from a Cargo run inside it) was walked as packages, and a BUILD file under `docs/` was routed as documentation and so never checked.

**How to use.** Nothing to do. An unreadable directory still stops the walk: skipping it could hide a BUILD file the generator should own; fix its permissions or list it in `.bazelignore`.

**Semantics.**
- Any `harness` key inside a `bin`, `test`, `bench` or `example` array value is refused, on one line or several.
- A directory named `target` at any depth is not walked.
- A BUILD file anywhere that no member owns runs every crate's checks.

**Tests.** `scripts/ci/test_affected.py::test_a_build_file_under_docs_is_not_documentation`; `model.rs` `only_a_target_tables_harness_key_is_refused` (multi-line case); `tests/stale.rs` `the_disk_walk_skips_a_members_target_directory` and `the_disk_walk_names_a_directory_it_cannot_list` (the unreadable-directory test skips itself as root). The first three fail on the old code.

## Net `Post` frames are unordered (2026-11-24)

**What.** The frame an I/O end or a timer hands the lattice for an event of a connection or the listener (`Post`) is unordered and carries a routing hash of its own, as the station's key already did. It had an ordered header with id 0.

**Why.** Every `Post` of every server and connection rode one ordered chain, so the I/O ends and timer events of unrelated connections queued behind each other. The events are independent: running a `Post` only pushes into the owner's inbox, and the key runs them one at a time in push order.

**How to use.** Nothing changes for callers.

**Semantics.**
- The routing hash mixes the owner's address and the station's push counter (the one the key uses), so frames of one owner and of different owners spread over the workers.
- A `Post` dropped without having run still delivers its event.

**Tests.** `station::tests::posts_are_unordered_and_routed_by_hashes_of_their_own` (fails on the old code: the header was ordered and the hashes equal).

## The listener stops re-arming its retry when the caller completed the timers early (`euhedral-net`) (2026-11-24)

**What.** When an accept fails and the server's `timers` were completed before the server was stopped, the listener no longer schedules the retry: it treats the accept as ended. The retry frame the timers cancel still posts its event (a frame dropped unrun delivers it, as for every operation's frame); that event no longer arms anything.

**Why.** Completing `timers` early is a misuse, but it made the retry frame cancel at once, post `Retry`, fail the accept again and schedule another retry, and the listener's key, which runs events until its inbox is empty, never returned: a worker spun.

**How to use.** Complete `timers` only after the server is stopped. A server whose timers are complete while it runs begins its stop at the next failed accept: the listener closes, its stop completes, a later stop is reported at once, and no later event arms an accept.

**Semantics.**
- `accept_failed` counts the error and, when the timers are complete, begins the stop (as a lost lattice does) instead of setting `retrying` or posting a frame.
- The dropped-frame delivery of the I/O operations' frames is unchanged.

**Tests.** `timers_completed_early_end_the_listener_at_a_failed_accept` (`euhedral-net/src/server.rs`; on the old code it fails in release with "the listener kept re-arming the retry", and in debug at the `debug_assert` in `Completions` (`euhedral-graph/src/completions.rs`) that refuses a completion registered after `complete`; it also fails there without a Stop, as the listener is left unfinished). The hand-driven server tests now fail with "the accept's frame was never handed out" instead of spinning.

## Device tests run under Bazel and fail when they skip (build) (2026-11-24)

**What.** `bazel test --config=gpu //...` runs every `gpu`-tagged target against the card. `--config=gpu` selects only the `gpu` targets, passes `EUHEDRAL_NVRTC`, `CUDA_HOME`, `CUDA_PATH` and `LD_LIBRARY_PATH` through, sets `EUHEDRAL_DEVICE_REQUIRED=1` and passes `--nocapture` to the tests. Both `skip` helpers (`euhedral-gpu/tests/common/skip.rs`, `euhedral-memory/tests/cuda.rs`) panic when `EUHEDRAL_DEVICE_REQUIRED` is set. Four silent early exits in `euhedral-gpu/tests/cuda.rs` now say they skipped: a driver older than 13.1 in `missing_kernels_are_not_found` and `arguments_that_do_not_fit_are_refused_before_launch`, and both halves of `axpb_from_source_and_from_ptx_match_the_cpu_bit_for_bit` (NVRTC missing, driver older than 13.1).

**Why.** A device test that finds no driver, card or NVRTC returned early and reported `ok`, so a Bazel run on a machine without them proved nothing. Cargo's device job catches this by reading the output (`scripts/ci/device_check.py`, unchanged); Bazel has no such reader, so the test itself fails.

**How to use.** Run `system-run --gpu shared:8 --mem 16G -- bazel test --config=gpu //...`. The `gpu` targets are also tagged `external`, so no run is served from the cache. Without `EUHEDRAL_DEVICE_REQUIRED` (Cargo, a plain `cargo test`) a skip prints `DEVICE-TEST-SKIPPED:` and returns as before.

**Semantics.**
- `skip` (no driver, card, NVRTC or kernel) prints its line and then panics when `EUHEDRAL_DEVICE_REQUIRED` is set.
- `skip_hardware` (the card or driver lacks the feature under test) prints `DEVICE-TEST-SKIPPED-HARDWARE:` and returns, set or not.
- The Linux sandbox exposes the card, so the `gpu` targets need no `no-sandbox` tag.

**Tests.** `euhedral-gpu/tests/skip_helpers.rs`: `a_skip_prints_its_line_and_returns_when_a_device_is_not_required` and `a_skip_fails_the_test_when_a_device_is_required` (a child process calls `skip`; the second fails on the old helper, which returned).

## The server's stop is reported after its operations' frames are handed out (`euhedral-net`) (2026-11-24)

**What.** The continuations of the server's accept, and of a connection's recv and send, no longer post the end of the operation to the listener or the connection themselves. Each returns a frame that posts it when the lattice runs the frame.

**Why.** `AsyncIo::pending` drops when a continuation's frame is handed out, not when the continuation runs. The old continuations posted from inside the reap, so the listener could hear that the last operation had ended and report the stop while that frame was still to be handed out: `pending` was then 1 after the stop was reported.

**How to use.** Nothing changes for a caller whose lattice runs the `AsyncIo`. When the stop is reported, `AsyncIo::pending` counts none of the server's operations, so the `AsyncIo` can be dropped after it. An owner now hears an operation's end only when the frame the `AsyncIo` hands out for it runs, so a caller that drives the `AsyncIo` by hand or from another lattice must run (or drop) the frames it pulls.

**Semantics.**
- An operation's end is an event of its owner only after its frame was handed out and run; stop, drain and listener close are otherwise as before.
- The events of an owner reach it in the order the frames run, which is the order the lattice gives them.
- A frame dropped without having run (a lattice that discarded it) posts its event as it is dropped, so the end of an operation is never lost.

**Tests.** In `server.rs`: `the_accepts_end_reaches_the_listener_when_its_frame_runs` (the listener driven by hand: the reaped continuation posts nothing, and the end of the accept is heard when its frame runs) and `a_dropped_frame_still_delivers_the_accepts_end` (the frame dropped: the stop is still reported).

## The generated BUILD files (build) (2026-11-24)

**What.** `tools/bazel-gen` now generates every member's `BUILD.bazel` and the root's from the Cargo manifests, and `bazel build //...` and `bazel test //...` build and test every crate on Linux. `bazel run //:gazelle` writes the files (`-- -mode=diff` checks them); `cargo run -p euhedral-bazel-gen` does the same without Bazel. The root `BUILD.bazel` exports `Cargo.toml`, `Cargo.lock`, `MODULE.bazel`, `MODULE.bazel.lock`, `mise.toml` and `rust-toolchain.toml`, and every root file a test names in its `data` (the audit `hot_fix_ratchet` reads), aliases `//:gazelle` and gathers `//:workspace_sources`. `[package.metadata.bazel]` in four manifests gives the tests that read the workspace (`hot_fix_ratchet`, `layering`, the generator's own) their files, and the lattice tests (`credit_graph`, `lane_source_lattice`, `lane_source_liveness`) a `cpu:4` tag.

**Why.** Bazel caches test results across runs and machines; generating its files from Cargo's keeps one source of truth, and the stale test catches a manifest or target change committed without regenerating.

**How to use.** After changing a manifest or adding, removing or renaming a target, run `bazel run //:gazelle` and commit the BUILD files; after editing a `Cargo.toml` or `Cargo.lock`, also `bazel mod deps --lockfile_mode=update`. Device tests are tagged `gpu` and `external` and run only with `--config=gpu`.

**Semantics.**
- Three feature worlds: production (each crate's defaults, no dev-dependencies), testing (`cargo test --workspace`'s features) and cuda testing (testing plus `cuda` on `euhedral-memory` and `euhedral-gpu`). Only `euhedral-graph`, `euhedral-gpu`, `euhedral-memory` and `euhedral-net` have a testing library of their own, and `euhedral-memory` and `euhedral-gpu` a cuda one; the others are aliases.
- Every test that links `euhedral-memory` with `cuda` is tagged `gpu` and `external`; the generator refuses to write when no `euhedral-memory` declares it, when the testing world resolves it, and when a manifest uses a form it does not model (the generator's README lists them).
- Cargo, its features and CI are unchanged; no library code changed. The generator adds no dependency.

**Tests.** The generator's unit tests (feature worlds, tags, refusals, stale comparison, lock check, Windows paths) each fail on a planted fault. `tools/bazel-gen/tests/stale.rs` fails when a BUILD file is stale, when one on disk is not the generator's, or when `MODULE.bazel.lock` does not record the current manifests; `scripts/ci/affected.py` runs it for a change to any member's BUILD file. Bazel lists the same tests as Cargo, name by name: 2295 in 100 test binaries and 39 doctests in the testing world, 376 in the 42 cuda-world binaries of `euhedral-gpu` and `euhedral-memory`.

## The Bazel skeleton (build) (2026-11-24)

**What.** `MODULE.bazel` (rules_rust, platforms and skylib at the shared version table, the toolchain at 1.99.1, `crate_universe` over the workspace's `Cargo.toml` and `Cargo.lock` for the Linux and Windows triples), `MODULE.bazel.lock`, `.bazelversion`, `.bazelrc`, `.bazelignore`, a root `BUILD.bazel`, `.gitattributes` (LF for the Bazel files and the Cargo manifests) and a copy of the shared `euhedral_build` module under `build/module`. `bazel query @crates//...` lists the third-party crates. No crate has a `BUILD.bazel` yet, and no CI job runs Bazel.

**Why.** The step before the generated BUILD files: the dependency graph resolves and is locked, so the next step only adds targets.

**How to use.** After editing `MODULE.bazel`, a `Cargo.toml` or `Cargo.lock`, run `bazel mod deps --lockfile_mode=update` and commit `MODULE.bazel.lock`. Cargo is unchanged and stays the owner of the lock.

**Semantics.** No library code and no Cargo file changed. `scripts/ci/affected.py` treats the root Bazel files as root build files (the full Cargo run and every Miri shard), and a change to any member's `Cargo.toml`, `src/`, `tests/`, `examples/`, `benches/` or `build.rs` also affects `euhedral-bazel-gen`, whose later check reads those files.

**Tests.** `tools/bazel-gen/tests/toolchain_pin.rs` now compares the two toolchain lines of `MODULE.bazel` with `rust-toolchain.toml`; `scripts/ci/test_affected.py` covers the new rules.

## The server closes its listener at stop (`euhedral-net`) (2026-11-23)

**What.** `ServerHandle::stop` closes the listening socket as soon as the cancelled accept has ended, not when the last connection has ended.

**Why.** A client that connected after the stop was completed by the kernel into the backlog and then waited, unanswered, for as long as other connections drained. Draining means no new work is taken.

**How to use.** Nothing changes for callers. After `stop`, the listening socket is closed and a new connect is refused.

**Semantics.**
- A socket the in-flight accept returns after the stop began is dropped; the peer sees it close.
- Open connections are served and drained as before; the stop frame is still offered when the last one has ended.

**Tests.** `a_stopped_server_refuses_new_connections_while_a_request_drains` (a request held in the handler, a stop, connects refused, the held request answered and closed).

## The production build is lint-clean (CI) (2026-11-24)

**What.** `euhedral-gpu` built with neither `fake` nor `cuda` had 15 dead-code findings (backend-only items: the lane submit macro and `Retired` import, `check_pitched`, `over_shared_limit`, `RawStream::new`, `GraphHold::add_frozen`/`add_value`, `freeze`, the span book, the tensor map `code` methods). They are now behind `cfg(any(feature = "fake", feature = "cuda"))` (the span book, `freeze` and the hold methods also stay for `cfg(test)`, which exercises them). The clippy job of both workflows gains `cargo clippy --workspace --lib -- -D warnings`.

**Why.** A build with no dev features is what a Bazel build compiles, and Bazel never fails on a warning; this step keeps that build clean.

**How to use.** Run `cargo clippy --workspace --lib -- -D warnings` before pushing. Gate an item only a backend uses the same way.

**Semantics.** Attributes only: no item changed meaning, and no feature's contents changed.

**Tests.** The new step fails on the old tree (15 errors in `euhedral-gpu`) and passes now; the existing clippy and test steps cover every feature combination.

## The Rust toolchain is pinned in `rust-toolchain.toml` (build) (2026-11-24)

**What.** `rust-toolchain.toml` names the toolchain `mise.toml` already pins (1.99.1, profile default). A new workspace member, `tools/bazel-gen` (`euhedral-bazel-gen`, not published), holds a test that compares the two pins.

**Why.** Plain `cargo` outside `mise` now picks the same compiler, and the Bazel build that follows needs one pin file it can read.

**How to use.** Change the version in both files together; the test names the one that differs.

**Semantics.** No library code changed. Miri and the other jobs that set `RUSTUP_TOOLCHAIN` keep their own toolchain.

**Tests.** `tools/bazel-gen/tests/toolchain_pin.rs`.

## The GitLab pipeline is removed (CI) (2026-11-20)

**What.** `.gitlab-ci.yml`, its generator `scripts/ci/gitlab_pipeline.py` and that script's test are gone. CI is the Gitea workflow (`.gitea/workflows/ci.yml`) and its twin, the GitHub workflow (`.github/workflows/ci.yml`); the `Test the scripts` step of both no longer runs the removed test. The README's merge request section is now about pull requests.

**Why.** The repository moved from GitLab to Gitea, and the GitLab pipeline checked nothing the two workflows do not.

**How to use.** Require `ci / ci-ok (pull_request)` on Gitea. Bring a branch up to date with `git fetch gitea && git merge gitea/main`.

**Semantics.** No job's behaviour changed: the `changes` job only stops running the removed test.

**Tests.** `scripts/ci/test_workflow_twins.py` still pins the two workflows together.

## The Windows engine takes no lock (`euhedral-io`) (2026-11-19)

**What.** `AsyncIo`'s Windows engine has no mutex. The operation table is a slab of records that never move, each with one atomic word (state, end reason, cancel pin, route, ring, generation). Failures and pool results reach the poller through queues. A ring's submit side and pop belong to one claimant at a time (a `ClaimCell`); other threads only queue their entries. The joined and ring-served handle sets are lock-free, and the limits are queued to the poller, which keeps them in a set only it touches. The `HOT-FIX` marks I7 to I15 are gone.

**Why.** Every submission, completion and cancel of the engine took one table lock, and a submission could wait behind a poll.

**How to use.** Nothing changes for callers; `forget_file` and `forget_socket` keep their contract.

**Semantics.**
- A cancel pins its slot while `CancelIoEx` is made: a packet for a pinned slot is left for the next poll, so a record is never reused under a cancel that names it.
- A limit ends its operation at the first poll after the deadline, as before; `next_deadline` falls back to none once the last limited operation ends.
- A thread that finds its ring claimed leaves its entry for the holder, who looks again after it lets go, or for the next poll.
- One thread at a time is on a ring's submit and pop (as before); whether a ring tolerates two is not relied on.

**Tests.** `win::slab` and `win::handles` unit tests (also run under Miri), `failures_from_4_submitters_are_each_delivered_once`, `pool_results_from_many_threads_are_each_polled_once`, `one_poll_walks_the_ring_of_every_submitting_thread`, `a_packet_for_a_slot_with_a_cancel_in_the_call_waits_for_the_next_poll`, `limits_begun_on_8_threads_each_expire_once`, `a_ring_that_breaks_while_another_thread_submits_hands_nothing_to_the_kernel` and `a_handle_value_the_system_gave_again_joins_the_port_again`.

## Three load-sensitive core tests judge the code, not the scheduler (`euhedral-core`) (2026-11-19)

**What.** Test changes only; no product code changed. `PublishedFlow`'s sequence lock was checked against its reader and is correct (writer: odd sequence, release fence, fields, even sequence with release; reader: acquire load, fields, acquire fence, sequence compared): a torn publish cannot be returned.

**Why.** `readers_never_see_a_torn_publish` asserted that 20,000 reads returned at least one value. A read returns nothing when it meets a publish in progress for 64 attempts, so a publisher descheduled between its stores on a loaded runner made every read return nothing and the test failed, although nothing was torn. `waits_for_another_thread` asserted that 20 ms of wall time had passed, which a stalled releaser thread or a coarse clock can break either way. `run_times_execute_alone_on_a_thread_with_a_sink` bounded two 100 us executes at 2 ms, which a preempted thread exceeds.

**How to use.** Nothing to change.

**Semantics.**
- The torn-read test publishes once before the publisher thread starts, no longer counts successful reads, asserts every read that succeeds is whole, and stops the publisher from a drop guard so a failed assertion does not hang. A new test stops a publish after each of 0 to 5 fields and asserts the read returns nothing, then the whole new value once the publish ends (it runs under Miri).
- The wait test orders events: the releaser sets the flag only after the waiter has checked 1,000 times (through its spins, yields and parks); the waiter must return because the flag was set, with at least 1,000 checks made. Both waits also end at a 30 s deadline, so a wait that never returns fails instead of hanging.
- The run-time test no longer measures time. Each frame's finalizer records how many executes the metrics had timed when it began: 0 with no sink, 1 and 2 for the two timed frames (a frame's own execute is counted before its finalizer starts), and 2 for the dead frame and the frame after the sink. Count 2 and a sum of at least 200 us are kept.

**Tests.** The three tests above. A wait that returned before the flag was set or after fewer than 1,000 checks fails the wait test; a finalizer inside the timed span makes the first timed frame's finalizer see 0 instead of 1.

## The resource monitor's dispatcher takes no lock and waits for nothing on the offer path (`euhedral-hardware-utils`) (2026-11-19)

**What.** The monitor's dispatcher no longer uses a mutex and condvar. The pending value is one pointer cell: `offer` swaps its box in, drops the value it replaced and unparks the dispatch thread; the dispatch thread swaps the cell empty and owns what it took. The listener list is the dispatch thread's own: `add_listener` and `remove_listener` edit a master list under a lifecycle lock (cold) and hand the new list over through a second pointer cell, which the dispatch thread takes before each delivery. `closing` and `closed` are atomics, and the close hook sits in the cold lock. An idle dispatch thread parks.

**Why.** The poller offered a value every tick through a lock the dispatch thread also took, and the thread slept on a condvar.

**How to use.** Nothing changes: the API and the documented behaviour (latest value only, one listener's panic isolated, a delivery in progress may still reach a removed listener once, the hook runs after the last delivery) are as before.

**Semantics.**
- A listener added or removed during a delivery takes effect from the next value.
- An offer racing a close is delivered or dropped, never both; values left in the cell at close are dropped by the dispatch thread or when the monitor is dropped.
- A removed listener is released on the dispatch thread as soon as it takes the new list (an idle thread is woken for it), not at the next value.
- Registered listeners, including ones removed while the close runs, are released on the dispatch thread at close, as before.

**Tests.** `offers_racing_close_deliver_the_latest_or_nothing_after_close`, `a_burst_of_offers_delivers_the_last` (each replaced value dropped once), `listeners_added_during_dispatch_see_the_next_value`, `a_removed_listener_is_gone_for_the_next_value_and_the_list_is_freed`, `a_listener_removed_while_idle_is_freed_at_once`, `a_listener_destructor_that_eats_the_park_token_does_not_stall_the_thread`, `a_remove_racing_the_close_tail_leaves_nothing_behind`, `a_superseded_list_is_freed`, `an_offer_takes_no_lock`; the H5 row of the ratchet is gone. The module runs under Miri in its own shard.

## The credit-graph scenario runs on a clock the test steps (`euhedral-graph` tests and `testing`) (2026-11-19)

**What.** `testing::StepClock` is a clock a test owns, and `FakeDevice::pool_stepped(names, &clock)` builds a pool whose submissions complete when that clock reaches them (`FakeDevice::pool` keeps the wall clock). `FakeDevice::next_done_after_ns` gives the next time a submission on the pool completes. In `tests/credit_graph.rs` the fake consumer's schedule (the 0.5 s buffer, 120 items a second, the seek, the pause, the credit) and the device's completions read that one clock. The test counts what the graph still owes (a ledger of its own callbacks and timers, nothing read from the lattice) and moves the clock to the next event only when nothing is owed, so a late item is one the graph delivered after the consumer's frame, whatever the machine's speed, and the numbers of each scenario are the same on every run.

**Why.** The scenario ran on wall-clock time: with the 7 ms pack the margin over the consumer's rate is about 19 %, so a loaded machine could make an item late (or hit the 30 s and 5 s deadlines) although the graph was correct.

**How to use.** `StepClock::new()`, `FakeDevice::pool_stepped`, then `advance_to` when the code under test has gone quiet. Nothing changes for users of `FakeDevice::pool`. The test's `EUHEDRAL_TEST_TIMING` checks (callbacks over 200 µs, shutdown under 100 ms) stay: they time real frames on the real clock, which a stepped clock does not replace, and stay printed unless the variable is set. The completions' wall-clock lateness line is no longer printed (on a stepped clock it measures only the harness).

**Semantics.** Asserted always, on the stepped clock: the exact numbers of each scenario (shown, late, made, sent, dropped, the start and seek latencies in scenario time), no timeout (the stream finishes within 30 s of scenario time and at most a million steps), nothing left after the drain (which steps time until the pool and the graph are empty), no order break at any hop, nothing beyond credit, made = sent + dropped, every quantum retired once, in flight <= pool. The ledger: every stage run, sequencer release, pack, dispatch, send, control frame and retirement the graph owes is counted by the test when it is created and paid when it ends; a marker that releases one is a timer at the marker's completion; an item's retirement timer is the latest marker of each lane it used (the rule `stage_graph.rs` states), killed or not; a seek makes the dispatch entries of the old generation owed at once, as the lattice ends them at its next visit. Real time decides only how long the harness waits for the count to reach zero, and a 60 s guard: a ledger that disagrees with the graph hangs into it and fails (a retirement timer one marker early did, on all three scenarios). No assertion is on a real-time bound.

**Tests.** `the_credit_graph_with_a_fast_pack`, `the_credit_graph_with_a_slow_pack`, and `a_pack_slower_than_the_consumer_makes_items_late` (a 16 ms pack, slower than the consumer: pins 63 late while every other check holds), which shows the stepped scenario counts a real lateness. Each pins its numbers exactly; sixteen runs of the test binary, eight alone and eight with a second copy running beside them, gave the same numbers every time.

## The device tests run on the card in CI, and a skip fails the job (CI) (2026-11-19)

**What.** The GitLab pipeline has a `device` job that runs `cargo test --features cuda` of `euhedral-memory` and `euhedral-gpu` on the machine's card, under a shared grant of card memory, with the card's device nodes, the host's driver libraries and NVRTC in its container. Every device test that cannot run prints a `DEVICE-TEST-SKIPPED` line through one helper per crate, and `scripts/ci/device_check.py` fails the job on such a line or on a `tests/cuda*.rs` binary that did not run. A skip for a feature this card lacks prints `DEVICE-TEST-SKIPPED-HARDWARE` and is listed and accepted.

**Why.** A device test with no driver or card returned early and passed, so a green pipeline said nothing about the device code. The cuda test steps also made the workspace job wait for the card.

**How to use.** Nothing for callers. A device test that must skip calls `skip::skip(..)` (`skip_hardware` for a missing card feature), never a bare `return`. The project variable `EUHEDRAL_NVRTC_DIR` names the NVRTC library directory on the runner's host. GitHub's runners have no card: the job is GitLab-only.

**Semantics.**
- The job runs the tests with `--nocapture` so the skip lines reach the log.
- `an_allocation_that_runs_out_of_memory_makes_the_deferred_frees_and_tries_again` asks for more than the card has, so it holds one 64 MiB block instead of most of the free memory; it proves the deferred free is made on the out-of-memory, not that the retried allocation succeeds.

**Tests.** `scripts/ci/test_device_check.py` (a skip fails, a hardware skip is accepted, a binary that did not run fails) and `test_gitlab_pipeline.py` (the job, its grant and its steps). On a pipeline without the card the job fails with the skip lines.

## The stream-drop-after-pool device test holds its callbacks back instead of racing them (`euhedral-gpu`, tests only) (2026-11-19)

**What.** `a_stream_dropped_after_its_pool_is_safe_with_callbacks_still_to_come` no longer relies on a 125M-cycle `spin` kernel still running when the stream is dropped. The stream under test starts with a host callback that the test holds, and the four retirements and a last callback follow it in the stream. The fault is made on a second lane, whose stream is dropped (and so waited for) after the arming. `CudaStream::raw_stream_for_tests` is added under the `test-hooks` feature; no behaviour changed.

**Why.** On a slow test thread the driver delivered the callbacks before `drop(stream)`, nothing was pending and the exact assertion on `leaked_shared_sides()` saw 0 where it expects 1.

**How to use.** Nothing: a test change.

**Semantics.** A host callback blocks the later work of its stream until it returns, so the four retirements cannot be delivered while the test holds the first callback, and the fault comes from another lane after they are armed. The test lets the hold go after the drop and waits, bounded only by a 60 s fail-fast guard, for the last callback queued behind the retirements. A drop guard releases the hold if the test panics.

**Tests.** The same test; with a 1 s sleep before the retirements are armed and another before `drop(pool)` it passes every run, where the old test, with a 1 s delay before the arming, armed after the fault and panicked with error 700.

## Give-back orders, move completions and deferred calls reach the lattice at the next worker `request` (`euhedral-memory`) (2026-11-19)

**What.** `GiveBacks`, `Moves` and `DeferredCalls` no longer push to their downstream from a producer's thread. A claim that orders a give-back, a finished move and a `defer` or `drain_soon` only enqueue (or set a flag). Delivery happens when a worker serving the source hands items out in `pull` (orders and completions, within the `pull`'s own demand) or pushes them in `request` (within the demand it banked). A `pull` never pushes and never changes the bank. `DeferredCalls::poll` and `Deferral::poll` are removed: `request` evaluates the conditions. A stop-matched order or completion stays at the head of its source and is the first handed out next time, where it used to be re-queued at the tail. The `HOT-FIX` marks S1 and S2 are gone.

**Why.** A push outside `request` ran a source's hand-out on arbitrary threads: two emitters could push more than the demand, and the re-queue at the tail reordered one owner's orders.

**How to use.** Nothing changes for the callers of `claim_or_reclaim`, `Mover` or `Deferral::defer`. `Deferral::poll` is gone: nothing but a worker's visit to the source delivers. The receiver of a source must be a vertex of the lattice whose workers visit the source: a receiver that requests once (such as an executor terminal's `add_upstream`, which calls `request(u64::MAX)` once) and is never visited again never gets a later call, so for `DeferredCalls` frees never drain and `drain_soon` and the bounds do nothing. Latency: an order, a completion or a drain frame waits for the next visit of a worker to the source (an idle worker asks again on every cycle), not for the next instruction of the thread that produced it. A lattice with no running worker delivers nothing. `DeferredCalls::drain` and the out-of-memory retry's direct paths are unchanged, so `drain_soon` is for the thread that must not block and `drain`, `run_through` or `reclaim` for the one that may.

**Semantics.**
- The source's plain state (banked demand, the held head) lives in a `SourceCell`; a `request` or `pull` that finds the cell entered returns without effect.
- `request` banks demand and pushes up to it; `pull` hands out at most its own demand to its consumer, pushes nothing and banks nothing. The pump frame of `Moves` is pushed only by `request`.
- `Planner::orders_pending` still counts an order the source holds at its head.

**Tests.** `an_order_enqueued_after_demand_was_banked_is_delivered_by_the_next_request`, `a_stop_matched_order_stays_first_for_its_owner`, `a_completion_finished_after_demand_was_banked_is_delivered_by_the_next_request`, `a_stop_matched_completion_stays_first` and `defer_and_drain_soon_from_another_thread_push_nothing_until_a_request` (fail before), `orders_are_pushed_only_within_the_demand_asked_for` and `completions_are_pushed_only_within_the_demand_asked_for` (guards), `a_pull_pushes_nothing_and_leaves_the_banked_demand_to_the_next_request` (orders and completions) and `a_pull_pushes_nothing_even_when_a_frame_is_due` (deferred calls). `orders_are_pushed_only_within_the_demand_asked_for` and `completions_are_pushed_one_request_at_a_time` fail when `request` stops subtracting what it pushed from the bank, and `an_order_a_pull_refused_is_pushed_first_by_the_next_request` and `a_completion_a_pull_refused_is_pushed_first_by_the_next_request` are the refused-first twins; the latter fails when `Moves::request` ignores the held head.

## `Reaper` frees the retired prefix of its queue in order and never waits (`euhedral-memory`) (2026-11-19)

**What.** `Reaper::reap` has one consumer at a time (a `ClaimCell` holds the queue's single consumer). It drops items from the front while their work has retired and stops at the first unretired one, which stays at the front. A `reap` that finds another running returns 0 at once. The per-call keep-`Vec` and the re-offer of unretired items behind newer ones are gone, and so is the `HOT-FIX` marker M1.

**Why.** The old `reap` drained the queue, kept unretired items in a `Vec` (an allocation per call) and offered them back behind newer ones, which reordered the queue.

**How to use.** Nothing changes in the calls. Keep one stream's frees in one `Reaper`. A long free (`cuMemFree`, `cuMemFreeHost`) still runs on the worker that calls `reap`, as service time of that work; attach a `DeferredCalls` (`Device::attach_deferral`) to keep frees off busy moments.

**Semantics.** Behaviour change: a retired item behind an unretired one now waits for it (head-of-line) instead of being freed first and the unretired one moved to the back. An item whose work never retires (a marker of another queue, or of a queue that faulted and never reaches it) now holds every item behind it until `reap_all` or the drop of the `Reaper`; before, only that one item stayed queued. Items are freed in push order. Producers push from any thread.

**Tests.** `reap_frees_the_retired_prefix_and_allocates_nothing` and `an_unretired_head_is_kept_at_the_front` (fail before), `a_reap_from_inside_a_reap_returns_at_once` (a guard) and `a_panicking_free_releases_the_claim`.

## A quantum retires on a lane it used (`euhedral-graph`) (2026-11-19)

**What.** A `StageGraph` quantum arms its retirement on a lane it used, not always on its run's home lane. With one lane used, that lane; with several, its home lane when it is one of them, else the lowest of them that has control. The other lanes it used join that lane first, as before.

**Why.** A run takes its home lane in turn over the pool. A quantum whose stages all ran on another lane retired behind whatever unrelated work sat on its home lane: a short query beside long documents waited for the documents' device work although its own finished in milliseconds.

**How to use.** Nothing changes for callers; no new option.

**Semantics.**
- Every lane the quantum used is still joined before `retire` and the `retired` hooks run, and a killed quantum still holds for every host completion and the latest marker of each lane it used.
- The home lane is still the retire lane when a stage that never submitted names a lane (its `abandoned` hook may enqueue on home, which the retirement must cover), and when the quantum used it. It stays the lane roots continue and the lane `abandoned` receives; a quantum that used no lane arms no retirement unless such a hook ran (the lane-less conclusion of 2026-11-05 is unchanged).
- With several lanes used and none of them home, the lowest with control is chosen: any lane is correct, because the others are joined on the device.

**Tests.** `stage_graph.rs`: `a_quantum_retires_on_a_lane_it_used_not_behind_work_on_its_home_lane` (fails on the old code: the retirement was armed on the held home lane) and `a_quantum_that_used_two_lanes_retires_after_joining_both`.

## `Completions::lateness_us` measures from when a wait could first have been seen done (`euhedral-graph`) (2026-11-19)

**What.** A wait claimed by a lane's retirement (`after_retired`) is measured from the instant the callback arrived (`RetireCell::arrive` stamps it), not from the registration or the last look. A timer was already measured from its deadline. A marker, a `Ready`, a `Wake` and a `Pending` keep the last look.

**Why.** A retirement that rings the source's bell is not polled before it rings, so its last look stayed the registration and the poll that found it done counted the whole wait (a long callback) as lateness: a maximum of 113,546 us for a 110 ms wait, against a true lateness of a few hundred us.

**How to use.** Nothing changes for callers; the numbers from `lateness_us` for such waits drop to the real delay of the poll. `RetireCell::arrive` reads the clock once.

**Semantics.** Each sample is the poll that found the wait done minus: the deadline (timer), the arrival of the callback (retirement, rung or polled blind), the last look that found it in flight or its registration (the polled kinds, an upper bound of at most one blind-poll window). `rearm` clears the stamp.

**Tests.** `lateness_of_a_timer_counts_from_its_deadline_not_its_registration` (a guard: the timer was already exact), `lateness_of_a_bell_gated_wait_counts_from_the_ring_not_its_registration` and `lateness_of_a_retirement_polled_blind_counts_from_its_arrival_too` (fail before), `lateness_of_a_polled_condition_counts_from_the_last_look` (guard).

## CI runs the hot-path lock ratchet for every library change (CI) (2026-11-19)

**What.** The workspace job runs `cargo test -p euhedral-core --test hot_fix_ratchet` whenever any crate is affected and `euhedral-core` is not (when it is, `cargo test` already runs it).

**Why.** The ratchet counts `lock!` sites and `HOT-FIX` tags in every crate's library sources, but a change confined to another crate never affects `euhedral-core`, so a new lock site passed the pipeline that added it and turned main red.

**How to use.** Nothing: a change that adds a lock site, or a tag use, fails its own pipeline.

**Semantics.** One extra test binary on pipelines that do not affect `euhedral-core`; the GitLab child pipeline and `ci.yml` do the same.

**Ratchet.** A file's `lock!` count in `LOCK_MACRO_SITES` still only shrinks (exact), except for a file on the new `LOCK_MACRO_CEILINGS` list, whose count is a ceiling (more sites fail, fewer pass). Only `euhedral-io/src/win/mod.rs` is on it, set far above its sites (1_000_000) until its locks go in the lock removal campaign, which removes the list. `HOT_FIX_TAGS` stays exact.

**Tests.** `scripts/ci/test_gitlab_pipeline.py`: the ratchet step is present when only another crate is affected and absent when `euhedral-core` is (fails on the old script). `hot_fix_ratchet.rs`: an exact row fails with fewer or more sites, a ceiling row passes with fewer and fails with more.

## A killed quantum holds for everything it started, and killed waiting entries end at the next visit (`euhedral-graph`) (2026-11-19)

**What.** A killed `StageGraph` quantum runs no `abandoned` hook, and lets go of nothing it holds, until every host completion it started is ready and the latest marker of each lane it used is reached. Before, only a stage that returned a completion held it, and an ordered stage's host completion with no marker held nothing once the kill ended it. In `Completions`, a waiting entry whose frame is killed (unordered, timer, marker, retirement, `Ready`, `Wake`) ends at the next visit of the source as a dead continuation, not only a chain head.

**Why.** A stage's work (a model request, a driver call polled on the host, device work with a marker only) may still use what the quantum holds when the kill comes; quiescing runs the hooks that release it. A killed timer an hour out, or an entry whose condition never comes, occupied the source until it did.

**How to use.** A `StageGraph` user changes nothing. A direct `Completions` user whose frame has a kill switch and waits on `after_marker` or `after_retired` now gets its `do_finally` before the marker is reached, at the next visit after a kill (before, only a chain head did): a consumer whose frame stands for work that may still use what it holds registers a frame with no kill switch, or keeps the hold itself. A host completion that never gets ready, or a marker a lane never reaches, now holds a killed quantum for ever (it did for an unordered stage's completion already): make the `Ready` end when its work does.

**Semantics.**
- The kill is found at the next visit of the source (a poll); it does not wake it, and an entry behind a chain head ends when it becomes the head.
- The entry's `Ready` is dropped before its frame's `do_finally` runs. The stage graph keeps a host completion in a slot of the pooled completion frame, which the source's entry only polls (a `Wake`, no allocation of its own); the dead completion frame takes it from the slot and waits for it again in a frame with no kill switch and no order, then for the stage's marker if that is not reached. Nothing waits in a `Drop`.
- When the last frame of a killed quantum ends, the quantum waits for the latest marker of each lane it used (one pooled frame per unreached lane) before it quiesces. A quantum that fails without a kill is unchanged.
- Nothing changes for a quantum that is not killed.

**Tests.** `completions.rs`: a killed unordered entry, a killed timer and a killed marker whose conditions never come end at the next reap and `pending` drops. `stage_graph.rs`: a killed quantum with a marker-only stage queued runs no `abandoned` hook until the marker is reached; a killed quantum whose stage returned a host completion with no marker runs none until it is ready (ordered and unordered: only the ordered half fails on the old code, the unordered one passes there); the existing kill tests also make the host completions ready before the hooks. These fail on the old code.

## Handle reuse on Windows, and the positional fallback's long reads, FIFO opens and leased files (`euhedral-io`) (2026-11-19)

**What.** The engine forgets the value of every socket, accepted socket and file it makes itself; `AsyncIo::forget_socket(socket)` and `forget_file(file)` tell it that a handle the caller made is about to close, and `euhedral-net` calls the former before its client, connection and listener sockets close. In the positional engine, an operation that is the only one due in a visit takes the whole attempt budget, and an open that cannot proceed backs off between attempts.

**Why.** On Windows the engine remembered every handle it joined to its port and never forgot one. The system reuses a closed handle's value, so a new socket of that value on another port was taken for the engine's own (the system's refusal was read as "already joined"), and a new file of a value that had joined the port was kept off IoRing. In the positional engine one operation moved at most 4 pieces (1 MiB) a visit even when it was alone and 60 of the 64 attempts went unused; an open of a FIFO that has no reader was attempted, with a `stat`, at every visit; and a file leased to another process made the non-blocking open fail with `EWOULDBLOCK`, where a blocking open waits for the lease to break.

**How to use.** Call `io.forget_socket(raw)` or `forget_file(raw)` before closing a handle you made and used with the engine, with nothing in flight on it (it does nothing off Windows). Nothing else changes for callers.

**Semantics.**
- The engine cannot see a close: handles are the caller's and arrive per operation. A generation key would need an identity to read at join time, and a handle has none that the system does not reuse; so the engine clears the value whenever it makes a handle, and the owner says when a handle of its own closes. A handle forgotten while still open fails its later operations with `InvalidInput` (the system refuses its next join); none hangs.
- Positional: when exactly one operation is due in a visit (the others wait for a descriptor that is not ready or back off; a cancelled operation or one past its limit is due, it takes an attempt to end) it goes on until the visit's 64 attempts are used; with two or more due, each moves at most 4 pieces in a row, as before.
- Positional: a write open of a FIFO with no reader, and an open of a regular file refused with `EWOULDBLOCK` (a lease held elsewhere) when the caller did not ask for `O_NONBLOCK`, are retried with growing gaps of 1, 2, 4 ... 64 visits, until they open, are cancelled or pass their limit (both end them at the next visit). There is no signal for "a reader appeared" or "the lease broke", so the wait is the longest gap at most. A lease breaks after `/proc/sys/fs/lease-break-time` seconds (45 by default); a caller with a limit shorter than that gets `LimitPassed`, as a blocking open would not.

**Tests.** `win::tests`: a socket from `socket_for`, an accepted socket and an opened file that reuse a closed value (one that had joined the port) behave as fresh without any call, and so do caller-made ones after `forget` (all fail without it). `uring::tests`: a lone long read moves 12 pieces in one reap and two share 4 each; a FIFO open with no reader makes at most 10 attempts in 100 visits and opens once a reader is there; an open of a file leased with `F_SETLEASE` waits and succeeds after `F_UNLCK` (these three fail on the old code); a cancelled operation in the same visit as a long read leaves the read 4 pieces and ends in that visit (fails on the old code, where the read took the whole visit).

## A frame placed again is judged on its owner's policy, not on the picker's mark (`euhedral-core`) (2026-11-19)

**What.** `PlacementPicker::pick` remembers the routing policy and origin the owner had set and, on the next placement of the same header, puts back each one the owner has not written since, before it calls the predicate. `FrameHeader::set_routing_policy` and `set_origin` mark their field as the owner's (any call, whatever the value); the picker writes through private setters that keep its mark. The mark is the owner's policy (one byte), the owner's origin as a CPU index (`u16`) and two flags, in the header's padding: the header stays 64 bytes.

**Why.** The picker marks every frame it places `CacheLocal` with the chosen CPU. A key frame (Completions, AsyncIo, Moves) is pushed again with its header kept, so it arrived already `CacheLocal` and a predicate such as `policy == CacheLocal` sent it to set A on its second push, behind a long call. A pooled frame had the same fault: `FrameFactory::replace` stamps its own origin and leaves the policy.

**How to use.** Nothing to change. The predicate's contract is on `PlacementPicker::new`: it sees the frame as its owner left it, on a first and on every later placement.

**Semantics.** A field the owner wrote after a placement (even with the value the picker wrote) is judged as written; a field it did not write is restored. `FrameFactory::replace` and `create` write the origin through the public setter, so a recycled frame is judged on the factory's origin and the owner's policy. A frame that cannot be placed on a later push keeps the owner's fields. An owner origin that is not one of the picker's topology CPUs cannot be given back, so a later placement sees the picker's origin in its place.

**Tests.** `an_untouched_frame_pushed_again_stays_out_of_the_set_for_long_calls`, `an_owner_policy_survives_a_placement_and_the_origin_comes_back_too` and `a_recycled_frame_is_judged_on_the_policy_its_owner_left` (each fails on the code without the restore). `an_owner_that_marks_a_placed_frame_as_long_sends_it_to_set_a` and `the_header_does_not_grow` (64 bytes) are guards: they pass on the old code and pin the owner's own re-mark and the header size.


## A panic in `AsyncIo`'s completion and refusal paths neither stalls a ring nor skews the counts (`euhedral-io`) (2026-11-19)

**What.** The io_uring engine takes a completion-queue or submission-queue lock a panic poisoned instead of skipping it, and a completion of no operation is raised by `AsyncIo::reap` after its counts are done. The reap drops the frame of an operation whose continuation panicked (it is counted by `panicked()` and by `pending`, and no consumer sees a frame for it). `submit` takes its `pending` and `unreaped` counts back through a guard, so they are right when dropping a refused continuation panics; the engine sets a flag the guard owns (`Engine::submit`'s `taken`) once it holds the operation, so a later panic does not undo the counts and a submission made while the refused continuation drops does not hide the refusal. An enter that unwinds leaves the ring's entries marked unsubmitted, so a later poll hands them over. A reap run inside a continuation keeps the enclosing reap's stray check. The Windows engine takes its poisoned ring lock the same way.

**Why.** A failed `debug_assert!` inside the guard poisoned the lock, and `try_lock` treated the poisoned lock as busy for ever: the ring was never reaped again and its operations hung. A hand-driven caller that downcast every frame it pulled to its own type panicked on the frame of a panicked continuation. A continuation whose drop runs user code and panics skipped the decrements of a refused submission, leaving `pending` above zero for ever.

**How to use.** Nothing to change. A consumer that counted a frame per panicked operation now sees none; `panicked()` is the count.

**Semantics.** The locks guard no state a panic can leave half-changed. A reap still panics in a debug build on a completion of no operation, but after the ring's queue is let go, so the next reap goes on. The refused submission's panic still unwinds to the caller, with the counts as before the call.

**Tests.** `a_panic_under_the_submission_lock_does_not_stop_the_ring_from_submitting` and `a_panic_under_the_completion_lock_does_not_stop_the_ring_from_being_reaped` (a panicking enter hook with no later submission; a panicking consumer of the direct reap), `a_refused_operation_whose_continuation_submits_as_it_drops_leaves_the_right_counts`, `a_reap_inside_a_continuation_leaves_the_enclosing_reaps_stray_check`, `a_stray_completion_does_not_stop_the_ring_from_being_reaped` (the next reap after the failed check still completes an operation, and `unreaped` ends at zero) and `a_refused_operation_whose_continuation_panics_on_drop_leaves_the_counts` in `uring.rs`; `a_continuation_that_panics_loses_its_operation_and_not_the_others` in `tests/key_frame.rs` now counts the frames the consumer sees. Each fails on the code without its fix. The Windows poison arms are not driven by a test: the simulated system has no hook that panics under the ring lock.

## A fake lane keeps its marker slot through a panic, and two lane tests stop depending on scheduling (`euhedral-gpu`) (2026-11-19)

**What.** The fake lane's `submit_marked` gives its reserved marker slot back when the closure panics. The ring's pin race stress test is replaced by a Loom test of `pin` against `reserve` and `Claim::record`. The replay-contention device test stocks the lane with one stream per worker first and asserts none is made beyond them. A test hook `stock_forks` (feature `test-hooks`) stocks a CUDA lane's private streams.

**Why.** A panic in the closure left the slot reserved for the fake device's life, so enough panics made every later marker answer `Busy` (the CUDA lane's claim already gives its slot up on drop). The ring stress test asserted that its race granted a pin, which a loaded runner did not do. The device test failed about one run in twenty with one more stream than the warm-up had made: a worker that had not overlapped the others in the warm-up takes its first private stream later, which is the lane working, not a missed take.

**How to use.** Nothing to change. In the ring, the model build (`--cfg loom`) yields in the claimant's wait and orders the pin handshake with fences, since the model checker does not order SeqCst accesses against each other.

**Semantics.** A marked submission on the fake lane holds its slot from the reservation until the marker is pushed; an error or a panic before that releases it. A CUDA lane makes a private stream only when more workers overlap than ever did; with N streams stocked and at most N holders, none is made. No change to ring, replay or stream behaviour outside the model build.

**Tests.** `a_panicking_submission_gives_its_marker_slot_back` (fails on the old code: the lane stays `Busy`). `loom_a_granted_pin_sees_its_own_marker_in_the_slot` (fails when the claimant does not wait out a pin). `six_workers_replaying_on_a_lane_stocked_with_six_streams_make_no_other_stream` (device): six streams before and after 1,560 contended rounds.

## Frames a refusing sink ends in place keep a flat stack and count their panics (`euhedral-graph`) (2026-11-19)

**What.** A frame the stage sink refuses (a closed or full sink: a Retire frame, a stage a gate released, a stage frame the sink would not take) is ended in place through one trampoline per thread. The outermost end drains a list; an end that one of those ends causes is linked into the list through a field of the frame and runs after the current one. A stage run in place has its panic contained, so the frame still finishes and the stage's count drops. Every panic contained at an in-place end is counted: `StageGraph::contained_panics()`.

**Why.** Dropping the last reference of a quantum on a refusing sink ended its Retire frame inside the dropping call; if its state held the previous quantum's reference, that ended in place inside it, one nested call per link, so a long chain overflowed the stack at shutdown. A stage that took its gate and released it before returning was run again inside the end of its previous run, one level per run. A panic in an in-place stage run unwound out of the releaser or the ending frame and left the stage's count undropped, so the quantum never retired. The payload of a contained panic was dropped with no trace.

**How to use.** Nothing to call. Read `graph.contained_panics()` to see that a panic was contained at a refused frame's end (for instance in a shutdown report).

**Semantics.**
- The ends run newest first on the thread that found the refusal, after the call that found it has returned to the outermost one; a refused frame no longer ends inside the call that offered it when that call is itself inside an in-place end.
- A stage whose in-place run panics fails its quantum with a fatal error (as a stage that returns an error) and its frame ends with `do_finally_with_error`.
- The counter is per graph, counts the contained panics of stage runs and of ends, and is a relaxed atomic add. Nothing allocates, locks or waits; the link is a field of the pooled frame.
- A sink that hands back a frame that is not the graph's (checked with one `TypeId` comparison, no cast) has lost the graph's frame: its quantum never retires; the frame it handed back is ended. `StageGraph::refused_foreign()` counts those, so an owner that waits for `live() == 0` can tell.
- The counter counts every panic that leaves a refused frame's end (a `retire`, a stage or the runtime dropped with the last run, a debug assertion of a closed `Completions`), and a stage's in-place run, whose message the quantum's failure carries. A payload whose own drop panics is contained and not counted again. The drain loop catches whatever still unwinds out of an end, so the list always drains; the end holds only the counter, never a strong reference to the run.
- A trampoline was chosen over handing refused frames to `Completions`: the source may be closed exactly when the sink is (shutdown), and it would add a registration and a scan per frame.

**Tests.** `stage_graph.rs`: `a_long_chain_of_held_quanta_retires_in_a_flat_stack_when_the_sink_refuses_the_retirements` (100,000 links on a 256 KiB stack), `a_stage_that_releases_itself_on_a_refusing_sink_runs_again_in_a_flat_stack` (20,000 runs on a 256 KiB stack) and `a_stage_that_panics_in_an_in_place_run_on_a_refusing_sink_still_retires_its_quantum` (counter 1, quantum retired, panic does not reach the releaser). With the trampoline off the first two overflow the stack; with the catch around the in-place `execute` off the third fails. Added after review: `a_fan_out_of_held_quanta_ends_in_place_newest_first_after_the_one_that_dropped_them` (pins the order: the frame that dropped them, then newest first), `a_last_run_whose_stage_drop_panics_in_an_in_place_end_leaves_no_frame_pending` (the stage's drop panics when the last run drops inside an in-place end, with a second frame pending; with a strong run reference held past the catches and no catch in the drain loop it aborts the test process) and `a_sink_that_hands_back_another_frame_has_that_frame_ended_and_nothing_else`.

## The credit-graph timing checks are opt-in (`euhedral-graph` tests) (2026-11-19)

**What.** `euhedral-graph/tests/credit_graph.rs` prints the number of frame callbacks over 200 µs and the shutdown time, and asserts them only when `EUHEDRAL_TEST_TIMING` is set. Every functional check stays asserted.

**Why.** On a busy machine the slow-pack test failed with one callback over 200 µs although every count was right: the delay came with no involuntary context switch (CPU quota, hypervisor steal, a hardware sibling), which the preemption count cannot tell apart from a slow frame.

**How to use.** `EUHEDRAL_TEST_TIMING=1 cargo test -p euhedral-graph --test credit_graph` on a quiet machine asserts the timing. Without it, with `-- --nocapture` (libtest hides a passing test's output), the line `timing (reported, not asserted ...)` is printed. This replaces the earlier rule that asserted unless `CI` was set.

**Semantics.** Asserted always: no late item, no order break at any hop, nothing beyond credit, nothing left over, made = sent + dropped, every quantum retired once, in flight <= pool. Asserted only with the variable: zero non-preempted callbacks over 200 µs, shutdown under 100 ms.

**Tests.** `the_credit_graph_with_a_fast_pack`, `the_credit_graph_with_a_slow_pack`.

## `AsyncIo` runs where the system refuses io_uring (`euhedral-io`) (2026-11-19)

**What.** On Linux and Android `AsyncIo::open` no longer fails when io_uring is refused. A positional engine (`pread`, `pwrite`, `open`, `rename`, `fstat` and non-blocking socket calls, made by the source's reap frame) takes over, with the same contract. `AsyncIo::backend()` returns `IoBackend::IoUring` or `IoBackend::Positional`, and `AsyncIoOptions::positional_io` forces the fallback.

**Why.** Docker's and Podman's default seccomp profile, Kubernetes `RuntimeDefault`, `kernel.io_uring_disabled` and gVisor refuse `io_uring_setup`, and a program that did its file I/O through `AsyncIo` stopped at startup with "Operation not permitted". Only `--security-opt seccomp=unconfined` made it start.

**How to use.** Nothing to change: `AsyncIo::open()` picks the engine. `io.backend()` says which one it picked; `AsyncIo::open_with_options(AsyncIoOptions { positional_io: true, ..AsyncIoOptions::default() })` forces the fallback on a machine where io_uring works. `AsyncIoOptions` has a new field, so code that builds it with a struct literal adds `..AsyncIoOptions::default()`.

**Semantics.**
- The fallback is chosen when the first ring's setup, or a probe of it (a no-op entered without waiting), fails with `EPERM`, `EACCES` or `ENOSYS`. Any other error fails the open as before; so does `ENOMEM` from the memlock limit on kernels before 5.12.
- It owns no thread and waits for nothing. A submission queues the operation; the reap frame walks the line once per visit, makes one `poll(2)` call with a zero timeout over the descriptors operations wait for, and attempts only the ready ones plus the operations that wait for no descriptor (files, open, rename, length), at most 64 attempts a visit, every attempt counted. A reap with 500 idle receives costs one readiness call and no receive attempt (before: 64 `recvfrom` per reap, 64,000 in two reaps). It hands the ended ones on in the order they ended. One reap runs at a time, so its file calls run one after another on the reaping worker.
- A read or write on a pipe, tty or character device (`ESPIPE`) goes on as a stream (readiness, then `read` or `write`). A path open uses `O_NONBLOCK` and clears it on the result, so a FIFO open never holds the worker; `ENXIO` on a write open is retried at later visits, so a limit or cancel reaches it. An accept on a blocking listener sets `O_NONBLOCK` only around `accept4` and restores it on every path (a listener shared with another blocking accepter may see `EAGAIN` in that window).
- The descriptor's flags are read before every call and never cached. A stream write never toggles `O_NONBLOCK`: on a blocking descriptor it moves at most `PIPE_BUF` after `POLLOUT`, on a non-blocking one the whole piece. The readiness call gets one entry per distinct descriptor with the events of its operations merged, so its size never passes the descriptor limit.
- Every operation of the io_uring engine is offered: reads (into a `Vec` or caller memory), writes, sends, receives, accept, connect, datagrams, `open_path`, `open_file`, `rename`, `file_len`, time limits and `cancel`. Short reads and writes go on with the rest; a read that finds no bytes is `UnexpectedEof`; a write that moves nothing is `WriteZero`; a limit or cancel is looked at before each step. A connect makes a blocking socket non-blocking for its handshake and restores its flags when it ends or when the `AsyncIo` is dropped.
- Dropping an `AsyncIo` with operations in flight frees their buffers and runs no continuation (the io_uring engine leaks them, as the kernel may still write them).
- The io_uring engine and the Windows engines are unchanged.

**Tests.** The file and socket tests of the engine module run once on io_uring and once on the positional engine (`on_io_uring`, `on_positional`); the short read, write and send tests and the send that a closed peer stops run on both. `linux.rs`: a setup refused with `EPERM`, `EACCES` or `ENOSYS` selects the fallback and `backend()` reports it, any other error fails the open, the option forces it without trying io_uring (these fail on the old code, which has neither the fallback nor the accessor). Fallback only: a refused read, a cancel and a limit of an idle receive, drop with operations in flight, and a connect that restores a blocking socket's flags.

## A stage graph, its runs and the completions scan let go of the lanes before the stages drop (`euhedral-graph`) (2026-11-19)

**What.** When the last of a `StageGraph` handle and its runs drops, the graph's shared state drops its `GraphRuntime` (the lane pool) before the stages, and each run drops its retry wake-ups (each holds the pool) before its reference to that state. The `Completions` scan no longer holds the pool across entries, and drops a finished entry's operation (a `MarkerAndHost` or retry wake-up) before it offers the entry's frame. No stage runs, retires or is abandoned differently, and frames are emitted in the same order.

**Why.** The stages dropped first and the pool references after, on the same thread. An owner that took the drop of a token held by a stage as the sign that the graph no longer holds the lanes, and started tearing the lanes down on another frame, raced that tail: the lanes could still be held, and their streams (and the device) ended up destroyed on whichever worker dropped the last run. The scan had the same tail: it upgraded the pool at its first marker and kept it for the rest of the scan, and kept a finished operation alive past `offer`, while another worker could already run the frame it offered (the polling and the handing-out are separate claims). When the last quantum ended with a boundary or retry frame, the stage token dropped while the scan still held the pool.

**How to use.** Nothing to call. A stage may carry a token whose drop tells the owner the graph holds no lane; the owner may then tear the lanes down once its own references are gone.

**Semantics.**
- `Core` declares `runtime` first and `Run` declares `retry_wakes` before `core`; both carry a comment that the order is a guarantee. No lock or allocation is added.
- `Completions::reap`: the upgrade of the pool lives for one marker entry (a pool upgrade per marker entry instead of one per scan), is released before the entry's frame is offered, and is not held while a panicked query's entry ends. A finished `Ready` or `Wake` operation is dropped before its frame is offered.
- Once a stage's own state has dropped (no earlier than the last of the graph handle and runs going: a caller's clone of a stage's `Arc` outlives the graph), the graph, its runs and the source hold none of the runtime's lanes for it. Not covered: a `GraphRuntime` clone held elsewhere, and the application's own operations. The source may still upgrade the pool for the length of one marker query (backend code) while it scans any marker entry, of any graph sharing it, so the pool's last reference can drop on a polling worker: a lane teardown must be safe there, or the owner must complete the `Completions` first. `Completions::pending()` is no signal for it: it drops when a frame is handed out, before the frame ends.

**Tests.** `stage_graph.rs`: `a_dropped_graph_holds_no_lane_once_its_stage_state_drops`, `the_last_run_dropping_on_a_worker_holds_no_lane_once_the_stage_state_drops` and `a_run_with_a_retry_wake_armed_holds_no_lane_once_the_stage_state_drops` (a stage's token reads the pool's strong count as it drops; all three fail on the old order). `completions.rs`: `a_scan_holds_no_lane_pool_while_a_later_entrys_application_code_runs` (a later entry's query blocks on a deadline-bounded channel while another thread runs the frame emitted before it; the pool count there is 2 with the scan's old whole-scan upgrade, 1 now).

## A lake dropped by a frame takes its lifecycle lock off the hot scope (`euhedral-graph`) (2026-11-19)

**What.** `Drop for Lake` suspends the hot scopes of its thread before it takes the attached-set lock, as `complete` and `detach` do.

**Why.** The last `Arc<Lake>` can be held by a frame or by its `UnitGuard` and dropped on a lattice worker inside the hot scope. In a debug build that tripped the lifecycle-lock check and aborted the process, now and then at the end of a run. Release builds were not affected.

**How to use.** Nothing to change: a frame may own the last reference to a lake.

**Semantics.** Only the debug check changes; the drop still takes the set, clears the registry cell and lets the set finish.

**Tests.** `tests/lake_drop_cold.rs`: `the_last_reference_to_a_lake_dropped_by_a_frame_takes_no_lock_inside_the_hot_scope` (reports a violation at the drop's lock on the old code; own binary because the hook is process-wide).

## A replay on a lane that fails after its launch keeps the recording's values in the caller's hold (`euhedral-gpu`) (2026-11-19)

**What.** `Graph::replay_on` on the CUDA backend adds the recording's kept values to the caller's `GraphHold` as soon as the graph launch succeeded. If the join back into the lane then fails (the join event's record, or the lane's wait for it), the device is marked unrecoverable and the private stream and the recording's values are leaked on purpose. The same holds when `LaneFork::finish` fails to join a private stream lent for library work in `submit`, `submit_held` and `submit_marked` (`submit_held` also leaks what its hold took).

**Why.** The hold took the values only after the whole launch closure succeeded, so a failed join left the graph queued with the hold empty. Filling the hold first was not enough: the queued work sits on the private stream, which the lane never joined, so no marker the caller can wait on covers it; the stage's retirement concluded at once and dropped the hold while the graph could still read the buffers. Only a fault poisoned the device, so later work could run too. Nothing can wait here (no stream synchronize), so the values are never freed.

**Migration.** None for a healthy driver. An `Err` from `replay_on` before the launch leaves the hold as it was and the device usable. An `Err` after the launch means the device is unrecoverable (`Gpu::poisoned()` reports the cause) and the hold's values are kept forever: the caller cannot observe that the work ended, and need not try; releasing the hold frees nothing it took for that work.

**Semantics.**
- One helper (`strand_fork`) does it for every join failure after work was queued: records the cause with `note_unrecoverable`, forgets the fork and forgets a clone of the values the work reads.
- The fake backend's `replay_on` queues the work and then fills the hold with nothing fallible between them, so it needed no change; it has no private stream.
- Feature `test-hooks`: `CudaGraph::fail_next_join`, `FakeGraph::fail_next_join` (the next `replay_on` fails after the launch with `Call { call: "cuEventRecord", .. }`) and `CudaQueue::fail_next_join` (the next join of a lent private stream fails). One shot.

**Tests.** `cuda_lane_graphs.rs`: `a_replay_that_fails_after_its_launch_keeps_the_recordings_values_in_the_hold` and `a_failed_join_of_a_lent_private_stream_makes_the_device_unrecoverable` (both fail on the old code by assertion); `fake_lane_graphs.rs`: `a_replay_that_fails_after_its_work_was_queued_keeps_the_recordings_values_in_the_hold` (pins the fake's order).

## A killed quantum quiesces only behind its ordered stages' device work (`euhedral-graph`) (2026-11-18)

**What.** A `StageGraph` quantum that is killed while an ordered stage's device work is not reached no longer quiesces at once: no `abandoned` hook runs and nothing it holds is let go until that work is reached. Then both happen, once.

**Why.** An ordered stage's completion is an ordered frame with the quantum's kill switch, so it is a `Completions` chain entry, and a kill ends a chain head at once (the chain contract). Its end dropped the quantum's last live count, and the quantum quiesced and ran its `abandoned` hooks while the device could still write what the quantum held. That broke the stage graph's own rule that a host completion holds the quantum live while its work may still use what the quantum holds. Unordered stages were not affected, because their killed completion waited for its condition.

**Migration.** None. A consumer that waits for a killed quantum's `retire` sees it at the same time as before on lanes without control, where the retirement was already behind the boundary. On controlled lanes it comes later: the home join and the retirement are armed after the hold ends, behind other quanta's work on home. The `abandoned` hooks of a killed quantum, and the release of later quanta's external edges into its unsubmitted stages, now come after its ordered stages' device work instead of before it.

**Semantics.**
- A completion that ends dead (its kill switch set) while its stage's marker is not reached hands its live count to one pooled frame with no kill switch and no order, registered on that marker (`Completions::after_marker`), or on the completion edge's retirement cell when one was armed (`after_retired`, so the lane's callback has arrived before the run is reused and the cell armed again). Its end drops the count. A marker reached already holds nothing.
- A stage that submits into a quantum the kill already halted, with a completion edge and no host completion (nothing is registered for the edge), holds the quantum the same way until its marker.
- `Completions` is unchanged: a killed chain head still ends at the next visit and promotes the next entry of its chain. The hold is no chain entry, so it holds no chain back, and the next entry's device work is ordered behind the marker on the device.
- Not covered: a stage that submitted a marker and has no completion (no completion edge, no host completion) holds no quantum live, killed or not, as before; its work is ordered on the device ahead of what the `abandoned` hooks submit to the home lane, and the retirement covers both. An ordered stage's host completion with no marker holds nothing once a kill ended it: its `Ready` is dropped with the chain entry, and there is no marker to wait for.
- After warm-up nothing allocates: the frame comes from the graph's frame pool.

**Tests.** `stage_graph.rs`: `a_killed_quantum_waits_for_its_ordered_stages_device_work_before_it_quiesces` (query-only and controlled lanes, with and without a host completion), `a_killed_head_lets_its_chain_go_on_and_its_quantum_waits_for_its_own_work`, `a_quantum_killed_once_its_completion_heads_the_chain_waits_for_its_device_work`, `a_quantum_killed_with_two_ordered_stages_queued_waits_for_the_work_of_both`, `a_stage_that_submits_into_its_killed_quantum_holds_it_until_its_marker`.

## The fake device can stand in for a card in residency and failure tests (`euhedral-gpu`) (2026-11-17)

**What.** On `FakeGpu` (feature `fake`): `bytes_held()`, `peak_bytes()`, `set_capacity(Option<usize>)` (also on `FakeContext`, with `capacity()`), `free_bytes()`, `try_alloc(bytes) -> Result<u64, GpuError>`, `fail_allocs(skip, count)`, `fail_module_loads(skip, count)`, `calls() -> Vec<FakeCall>`, `memory_log() -> Vec<FakeMemoryEvent>` and `label_caller(label) -> CallerLabel`. New types `FakeCaller { thread, name, cpu, label }`, `FakeCall { op, caller }`, `FakeMemoryEvent` and `CallerLabel`. The `fake` feature now depends on `euhedral-hardware-utils` (a lower layer) for the CPU number.

**Why.** Code that loads, holds and gives up device memory could not be tested against the fake: it kept no count of bytes, could not run out of memory, could not have a module load fail, and did not say which worker made a call.

**Migration.** None for callers. `FakeGpu::alloc` is `try_alloc` that panics, so it now panics when a capacity is set and the allocation does not fit, or when a failure is injected; a test that does either allocates through `try_alloc`. `log()` is unchanged, and allocations are in `memory_log()`, not in it.

**Semantics.**
- `try_alloc` fails with `Err(Call)` named `OUT_OF_MEMORY` (code 2; the name and code differ from the driver's, so match on the code) when the bytes held plus the request pass the capacity, or when an injected failure is due; a failed call holds and records nothing.
- The capacity belongs to the `FakeContext`, as the card's memory does, so a re-open keeps it. Bytes held and peak, and the injections, belong to one open: a re-open starts with none.
- `fail_allocs(skip, count)` lets `skip` allocations that would succeed through (a refusal for the capacity does not count), then fails `count`. `fail_module_loads` does the same for `from_source` and `from_image`, which return `Err(Load)`.
- `free_bytes()` is the capacity less the bytes held, counting the bytes asked for; the real `Device::mem_info` reports the whole device, every process included, and falls by the bytes the driver granted, rounded.
- `FakeCaller` is taken when an operation is queued (or an allocation or free is made): the thread, its name, the CPU and the innermost live `CallerLabel` of the thread. Labels are a per-thread stack; a guard removes its own entry, so guards may drop in any order.

**Tests.** `tests/fake_residency.rs`: `bytes_held_follow_allocations_and_frees_and_the_peak_stays`, `an_allocation_past_the_capacity_fails_and_holds_nothing`, `the_capacity_belongs_to_the_device_and_a_re_open_keeps_it`, `injected_allocation_failures_skip_then_fail_then_stop`, `a_refusal_for_the_capacity_does_not_use_up_a_skip`, `injected_module_load_failures_fail_both_routes`, `each_operation_names_its_submitter_and_each_allocation_its_caller`, `a_label_ends_with_its_guard`, `dropping_an_inner_label_shows_the_outer_one_again`, `labels_dropped_out_of_order_leave_no_stale_label`.

## An open file's length without a blocking call (`euhedral-io`) (2026-11-17)

**What.** `AsyncIo::file_len(file, then)` gives the continuation the length of an open file as `io::Result<u64>`.

**Why.** A reader that sizes its buffers or plans its reads from a file's length had to make a blocking `fstat` on the descriptor. Now the call returns at once and the length arrives as a frame, like every other file operation.

**How.** Linux and Android: a `statx` of the descriptor on the ring (`STATX_SIZE`, `AT_EMPTY_PATH`). Windows: `GetFileSizeEx` on the OS thread pool, as open and rename. A bad handle ends with the system's error; a length that does not fit a `usize` ends with an overflow error. The file must stay open until the continuation runs.

**Tests.** `file_len_gives_the_size_of_an_open_file_and_the_kernels_error_for_a_bad_descriptor` (io_uring), `file_len_runs_on_the_pool_and_comes_out_of_the_poll` (simulated Windows engine), `file_len_gives_the_size_of_an_open_file` (live Windows).

## A device reports its multiprocessor count and shared-memory opt-in limit (`euhedral-gpu`) (2026-11-17)

**What.** `Gpu::attributes()` returns a `DeviceAttributes { multiprocessors, max_shared_memory_per_block_optin }` (bytes). `FakeGpu::set_attributes` sets what the fake reports; a new fake reports `fake::DEFAULT_ATTRIBUTES`.

**Why.** A launch planner sizes a grid by the multiprocessor count and a dynamic shared-memory request by the per-block opt-in limit, and the crate had no way to ask the device for either.

**Breaking:** `Gpu::attributes` is a required trait method (a default would invent numbers). An implementor of `Gpu` outside this repository must add it. `CudaGpu` and `FakeGpu` do.

**Migration.** Implement `fn attributes(&self) -> DeviceAttributes` on a `Gpu`; a call site needs nothing.

**Semantics.**
- On CUDA both values are read once when the device opens (`CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT`, `CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN`, attribute 97: a driver of CUDA 9 or later), so the query makes no driver call and cannot fail. A failed read, or a value that is not positive, fails the open with `GpuError::Invalid` naming the attribute.
- The fake's `FakeModule::kernel_with` refuses an opt-in above the device's current opt-in limit as `Invalid`, and accepts one at it. The default limit is `fake::MAX_DYNAMIC_SHARED_BYTES` (227 KiB), so a fake kernel opts in as before until a test sets a lower limit.

**Tests.** `tests/fake_device_attributes.rs` (the defaults; set values are reported; a kernel opt-in above a set limit is refused and one at it succeeds); device: `tests/cuda_device_attributes.rs`. The refusal of a non-positive value on CUDA is reachable only through a mock driver, which the crate has none of, so it is not tested.

## A reply can be streamed piece by piece (`euhedral-net`) (2026-11-16)

**What.** `Responder::stream(head, then)` answers a request with a reply whose body is sent piece by piece. `then` gets a `ReplyStream` once the head is written; `ReplyStream::send(piece, then)` writes a piece and gives back a `PieceSent { stream, piece }` (the stream, and the piece's `Vec` emptied with its capacity kept); `ReplyStream::end()` ends the body; `on_cancel` and `cancelled` are the `Responder`'s, for the whole stream. `StreamError` is `Head(WriteError)`, `Closed`, `TimedOut` or `Io(io::Error)`. `ServerConfig::piece_limit` (default 30 s) and `Counters::streams` and `streams_cut` are new. The writer gains `write_chunked_head`, `write_chunk` and `write_last_chunk`.

**Why.** A producer that has the body a part at a time (generated text, a long export) could only send it whole, after it was complete. The first bytes now reach the peer when they exist.

**Breaking:** for callers that build `ServerConfig` or `Counters` as an exhaustive literal (`..ServerConfig::default()` is unaffected): the new fields `piece_limit`, `streams` and `streams_cut`. New items otherwise; whole replies behave as before.

**How to use it.** `reply.stream(Response::with_status(200).header("Content-Type", "text/plain"), Box::new(|started| ...))`; in `then`, take the `ReplyStream` from the `Ok`, give it a piece (`stream.send(bytes, Box::new(|sent| ...))`), and from the `PieceSent` that comes back send the next, or call `end()`. Each `then` runs inside the connection's own frame and must return quickly; the frame it returns is offered to the sink.

**Semantics.**
- One piece in flight: `send` consumes the stream and it comes back only in `PieceSent`, so the compiler refuses a second send (a `compile_fail` doctest). The server keeps no queue of pieces; the producer's pace is the stream's. An empty piece writes nothing and does not end the body.
- Framing by the peer's version: HTTP/1.1 is chunked (`Transfer-Encoding: chunked`, the last chunk at `end`); HTTP/1.0 has no length and `Connection: close`, and the close is the end of the body (a 1.0 peer cannot see a truncation); HEAD gets the head alone, with neither `Content-Length` nor `Transfer-Encoding`, and its pieces are dropped and reported written. A non-empty body in `head` goes out as the first piece in the same write as the head.
- A head the writer refuses, or a 1xx, 204 or 304, is answered `500`, and `then` gets `Err(StreamError::Head(_))`. A stream whose connection ended, or whose request's peer left before the head, gets `Err(Closed)` (the head is counted in `discarded`).
- `piece_limit` bounds each write of a stream (head, piece, last chunk). A write that passes it ends the stream with `TimedOut` and closes the connection. The gap between two pieces has no limit.
- The watch `recv` stays pending through the stream. A half-close sets the cancel flag and the stream goes on; the connection closes after it. A broken peer sets the flag, closes the connection and ends the piece in flight, and every later piece, with `Closed`. Once pipelined bytes are held no `recv` watches the peer; a departure then shows on a send.
- A `ReplyStream` dropped without `end` cuts the stream: the connection closes with no last chunk, and `streams_cut` counts it (also a failed or late write, and a peer that left). A `then` that panics drops what it holds and so cuts the stream; the panic ends in the connection's frame.
- After `end` the connection serves its next request, unless the request said `Connection: close`, the peer half-closed, or the server is stopping. A request pipelined behind a stream is answered after its end.
- Stop: a stream runs to its end, then its connection closes. The stop is not reported while a `ReplyStream` is held or a piece is in flight; it does not set the cancel flag.
- Cost per piece: the caller's continuation box and its frame, plus the send's continuation box and the no-work frame the crate already allocates for each operation. The bytes are copied once into the stream's send buffer, which is kept for the whole stream.
- Not in this change: the client still refuses `Transfer-Encoding`, so it cannot read a streamed reply; chunked request bodies are still answered `411`.

**Tests.** Writer, in `src/tests.rs`: `a_chunked_head_carries_transfer_encoding_and_no_length`, `a_chunk_is_its_hex_length_bytes_and_crlf_and_an_empty_piece_writes_nothing`. Connection, in `tests/server.rs`, on the wire bytes over loopback: `a_streamed_reply_goes_out_piece_by_piece_and_the_connection_is_kept`, `an_empty_piece_writes_nothing_and_does_not_end_the_stream`, `a_head_with_a_body_sends_it_as_the_first_piece`, `a_dropped_stream_closes_the_connection_without_the_last_chunk`, `a_stream_to_http_1_0_is_ended_by_the_close`, `a_stream_to_head_sends_the_head_only_and_keeps_the_connection`, `a_connection_close_request_gets_its_stream_and_then_closes`, `a_stream_head_that_cannot_be_written_answers_500_and_reports_it`, `a_peer_that_stops_reading_passes_the_piece_limit_and_the_piece_reports_it`, `a_peer_that_leaves_mid_stream_runs_the_cancel_frame_and_the_next_piece_reports_closed`, `a_half_closed_peer_gets_the_whole_stream_and_then_the_connection_closes`, `stop_lets_a_stream_end_and_is_not_reported_while_the_stream_is_held`, `a_pipelined_request_behind_a_stream_is_answered_after_its_end`, `a_stream_head_given_after_the_peer_left_reports_closed_and_is_discarded`, `a_continuation_that_panics_drops_the_stream_and_closes_the_connection`. Every wait is bounded. None can pass before this change (the API does not exist).

## A device can be released completely and opened again (2026-11-14)

**What.** A tested promise, documented in the `euhedral-gpu` README: after every holder of a device is dropped in the documented order the driver's primary context is gone and a later open works as the first did, repeatably. New: `Driver::primary_context_active(ordinal)` in `euhedral-memory` (the driver's `cuDevicePrimaryCtxGetState`, added to the entry-point table), and in the fake backend `FakeContext` (`new`, `open`, `hold`, `retained`, `released`, `active`), `FakeGpu::context`, `FakeGpu::free` and `FakeGpu::live_allocations`. `FakeGpu::new()` is unchanged: it opens a context of its own.

**Why.** A program that unloads a device to give the card to another program, and loads it again later, needs to know that release is complete and repeatable. Nothing tested it.

**Breaking:** none. New items only. The driver's entry-point table gains `cuDevicePrimaryCtxGetState` (present in every driver that has the primary-context calls the table already needs).

**How to use it.** Tear down in the order of the README section "Releasing and re-opening a device"; `Driver::shared()?.primary_context_active(0)` says whether the context is gone. On the fake, `let ctx = FakeContext::new(); let gpu = ctx.open();` and `ctx.active()` after the drops.

**Semantics.**
- The context is released by the drop of the last `Arc<Device>`. Holders: `CudaGpu` and everything over it (streams, lanes, modules, kernels, graphs and their caches), `LanePool` and `SharedLanes`, lane sources and intakes, `Mover`, completion tokens in flight, `DeviceMemory`, `StreamPool`, `Vmm`, `PinnedHost`, `StreamCopier`, texture objects, queued deferred calls. `Completions`, blocks and markers hold nothing.
- Nothing is keyed by a context: the loaded driver and NVRTC are process-wide and hold no context; no thread-local state refers to one. A second open after a full release retains a new context.
- A holder kept past the others keeps the context until it drops; nothing crashes. Two cases in these crates never release it: a stream dropped after a sticky fault with retirements outstanding leaks its shared side, and a leaked `Completions` registration whose frame owns a holder of the device (a stream through `retire_into`, a `SharedLanes` typed pool, a module, a backend). No change to the code that releases was needed.

**Tests.** `euhedral-gpu/tests/fake_reopen.rs`: ten rounds of open, lanes, module, allocations, a completions source with a marker that is reached, release in the documented order, context counted released with nothing outstanding; a reopened device starts empty; a module, the lane pool, or a `FakeContext::hold` kept past the drop holds the context until it goes. `euhedral-gpu/tests/cuda_reopen.rs` (a real card): the same ten rounds with a kernel checked bit for bit against the CPU, a pinned loan copied, and `primary_context_active` false after each release; the free memory after each open is printed; one out-of-order round keeps a pinned backend past the gpu and checks the context stays active until it drops. They pass on the old code (the promise already held); the fake's accounting and the driver query are new, so the tests could not be written before.

## A `Completions` no longer keeps its lane pool alive (2026-11-14)

**What.** `Completions` holds its lane pool weakly. `Completions::new(lanes: &Arc<LanePool>) -> Arc<Completions>` takes the pool by reference (it was `Arc<LanePool>` by value) and the source keeps only a `Weak`.

**Why.** The owner of a device decides where its lanes, and then its context, are destroyed. The lattice lets go of a completed source on whichever worker releases the last claim on it, so a source that held the pool made the last reference to the lanes, and with it their driver-side teardown (a stream synchronise and destroy, event destroys, and the device's context release when it was the last holder), run there instead of at the owner's drop.

**Breaking:** yes, for callers. `Completions::new` takes `&Arc<LanePool>`; a caller that handed its only `Arc` to the source (and relied on the source to keep the lanes) must now keep the pool itself, or every marker it registers is leaked.

**How to use it.** `let completions = Completions::new(&lanes);` and keep `lanes` for as long as markers of it are registered. To tear down: wait until `completions.pending() == 0`, `LatticeSource::complete(&*completions)`, drop `lanes`, then release the device.

**Semantics.**
- The owner's drop of the last strong reference to the pool destroys the lanes on that thread, whether a source on it is alive, attached or completed and whatever else holds the source, **provided no marker registration is pending and no poll is reading a marker at that moment**. The order is required: let the marker registrations be emitted (`pending() == 0`), then complete the source (afterwards only a `reap` and `pull` by hand poll it, and nothing cancels a registration from outside), drop the pool, release the device. A poll upgrades the pool at its first marker and holds it to the end of its scan (a scan with no marker never does): an owner that drops inside that window has the poll's worker run the teardown, a residual race inherent to a weak reference. Frames a source holds may own the pool strongly (a stage graph's continuation does), so a source with pending registrations can keep the pool alive through them, and the last drop happens where the last such frame ends.
- The pool given to `new` must live as long as the lanes it views: `SharedLanes::queues` and `as_queues()` are views of a typed pool and must be held as long as it, or markers are leaked while the lanes live.
- A completed source gets no poll frame, so after the pool is gone `pending()` can stay above zero until the source drops. `leaked_unreached` counts every marker registration ended because the pool is gone, reached or not (the counter keeps its name).
- A poll (`reap`) upgrades the pool once for all its markers (no lock). While the pool lives, markers are read exactly as before.
- Once the pool is gone no marker can be observed, and none is treated as reached, whatever it was before: a pending marker registration is removed at the next poll (or at the source's drop), its frame is leaked (`mem::forget`) and counted in `leaked_unreached`, and it leaves `pending`. A marker registered afterwards ends the same way at the next poll. This is the refusal of a marker not reached, because the lane's work may still be using what the frame holds and nothing says it stopped. `at`, `register`, `after`, `after_wake` and `after_retired` do not name a lane and are unaffected.
- Nothing else changed: the lattice's let-go, the downstream slot, deadline order, lateness accounting and reap pacing.

**Tests.** In `euhedral-graph/src/completions.rs`: `the_owner_dropping_the_pool_destroys_the_lanes_there_while_a_source_is_alive`, `a_completed_source_still_held_elsewhere_does_not_keep_the_lanes`, `markers_pending_when_the_pool_goes_are_leaked_and_counted_never_emitted`, `markers_pending_at_the_source_drop_after_the_pool_went_are_leaked_and_counted`, `timers_and_pending_operations_keep_working_after_the_pool_is_gone`, `the_lanes_are_destroyed_on_the_owners_thread_not_the_one_that_drops_the_source`, `a_scan_with_no_marker_never_holds_the_pool_across_application_code`. They replace the test that pinned the source holding its lanes for its life.

## An HTTP/1.1 client (`euhedral-net`) (2026-11-14)

**What.** `euhedral-net` gains `request(io, sink, to, &request, config, then)`, `ClientConfig { limits, time_limit, read_chunk }`, `NetError`, `CallStage` and `MAX_INTERIM_RESPONSES`. Linux, Android and Windows. It uses `AsyncIo::socket_for` (see the entry for `euhedral-io` below).

**Why.** A program needs to make one HTTP request to an address and get the response, or a precise error, with no thread parked and one time limit for the whole call.

**Breaking:** none. New items only; the parser, the writer and the server are unchanged.

**How to use it.** `request(&io, &sink, addr, &request, config, Box::new(|outcome| frame))`: `then` gets `Result<Response, NetError>` once and returns the frame that continues the work, which is offered to the sink. Keep the `AsyncIo` alive while calls are in flight.

**Semantics.**
- A call is a chain of step frames, not a source: its state is passed by ownership from the continuation of one operation to the frame it returns and on into the next operation, so only one place owns it at a time and nothing is shared (no cell, queue, lock or atomic). One operation is in flight at any moment, so there are no events to order that a source's inbox would be needed for.
- One connection per call: connect, send the request with `Connection: close`, read one response, close. The socket is closed before `then` runs. `then` runs exactly once on every path: success, any error, an operation the engine refuses to start (or drops with the operation in flight, or a frame the lattice discards: `Abandoned`).
- `time_limit` is one deadline from the call of `request`; each operation is issued with what is left of it, and a stage that has no time left is not started. `TimedOut(stage)` names where it passed. No timer of the crate's own.
- Errors: `Connect(io::Error)`, `TimedOut(CallStage)`, `Io { stage, error }`, `PeerClosed(stage)`, `Malformed`, `Unsupported` (no `Content-Length` where a body needs one, or `Transfer-Encoding`: read-to-close and chunked bodies are refused as the parser refuses them), `OverLimit` (the `Limits`), `UnexpectedInterim(status)`, `Write(WriteError)` and `Abandoned(stage)`. The parser's and the writer's errors are kept, not turned into text.
- HEAD reads no body. 1xx responses are skipped, up to 8; a `101` or a ninth is refused. Bytes after the final response are ignored.
- A cancel of a call in flight is not offered: it would need the operation's id shared between the call and the canceller. The time limit ends a call.
- Cost per call: one boxed state, one socket, the serialised request, a read buffer of `read_chunk` bytes (16 KiB by default), the response, and a continuation plus a step frame per operation. No source, no attach or detach of the lattice.

**Tests.** `tests/client.rs`, on a real lattice and `AsyncIo` over loopback, against the crate's own server and raw sockets: a response with a body, an empty body, HEAD; the request as sent (method, body, `Connection: close`); a refused connection (the io error kind kept); a request the writer refuses (no connection made); a server that never answers and one that stalls in the body (the limit error naming the stage, not before the limit); a limit already passed; a peer closing in the head and in the body; a head and a body over the limits; malformed and unsupported responses; interim responses skipped, `101` and a ninth refused; a head read a byte at a time; eight calls in flight answered in reverse order, each getting its own response; a refused operation reported as `Abandoned`. Every test ends with `then` having run once per call and no operation pending. None can pass before this change (the API does not exist).

## A new socket for `connect` (`euhedral-io`) (2026-11-14)

**What.** `AsyncIo::socket_for(to: SocketAddr) -> io::Result<OwnedSock>`: a new unconnected stream socket of `to`'s family, to hand to `connect` or `connect_with`.

**Why.** `connect` takes a socket the caller made, and neither the standard library (its connect blocks) nor safe code can make an unconnected one, so a client had to use `unsafe` and a platform crate.

**Breaking:** none. A new method; the engines' behaviour is unchanged.

**How to use it.** `let socket = io.socket_for(addr)?; io.connect_with(socket.as_raw_fd(), addr, options, then)?;` keep `socket` until the connection ends; dropping it closes it.

**Semantics.**
- IPv4 for an IPv4 address, IPv6 for an IPv6 one. The result owns the socket: dropped unconnected, nothing stays open.
- Linux and Android: `socket(2)` with `SOCK_STREAM | SOCK_CLOEXEC`, blocking (the engine waits for the handshake either way). Windows: `WSASocketW` with `WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT`, through the engine's own system layer; the engine binds the socket and joins it to its port when it connects, as for any socket it is given.
- No operation is started: `pending` is unchanged. An error is the operating system's.

**Tests.** `tests/socket_for.rs` (Linux, real engine): IPv4 and IPv6 sockets connect to a loopback listener and carry data both ways; one dropped unconnected leaves no descriptor open. `win::tests` (the simulated Windows engine): the socket is made for the address's family, is the caller's (not closed by the engine) and connects. The helper in `tests/socket_limits.rs` that called `socket(2)` is replaced by it. The Windows call itself is compile-checked only (`x86_64-pc-windows-gnu` clippy); it has not been run.

## An HTTP/1.1 server on `AsyncIo` (`euhedral-net`) (2026-11-14)

**What.** `euhedral-net` gains `serve(lattice, io, sink, listener, config, handler, timers) -> io::Result<ServerHandle>`, `ServerConfig`, the `Handler` trait (a closure works), `Responder` (with `cancelled` and `on_cancel`), `ServerHandle { counters, stop }`, `Counters` and `no_work`. Linux, Android and Windows. The crate now depends on `euhedral-core`, `euhedral-data-structures`, `euhedral-graph` and `euhedral-io` (layer 4 over layers 1 to 3).

**Why.** A program needs to answer HTTP requests with no thread parked, no timer of its own and a reply that may come from any later frame, with time limits and a way for work in progress to learn the peer left.

**Breaking:** none. New items only; the parser and writer are unchanged.

**How to use it.** Attach an `AsyncIo`, a `QueueIngestSink`'s delegate and a `Completions` to a lattice, bind a `TcpListener`, `serve(...)`. The handler gets a `Request` and a `Responder` and returns a frame (`no_work()` for none) which the server offers to the sink. `reply.send(response)` from that frame or any later one. `server.stop(frame)` to stop.

**Semantics.**
- The listener and every connection are each a source of the lattice (`ControlPlaneLattice::add_upstream`), with an inbox and one key frame. A connection is attached when it is accepted and completed when it ends. Producers (an I/O continuation, a `Responder`, the stop) push an event into the inbox and return; the source's `request` pushes the key frame while the inbox holds something and the key is home; the key drains the inbox and runs the events one at a time, so the source's state is plain data and different connections run in parallel. Events can arrive in any order, so each is handled in whatever phase the connection is in. Nothing is claimed and offered again. The listener's own state (the accept in flight, the registry of connections, the stop frames) is plain data of the listener's key frame; a connection enters the registry when the listener accepts it and leaves by an event it sends when it ends. What stays shared: the counters, the cancel flag of a request, and one atomic that says a stop was asked for (read by the connections' frames, which run in parallel with the listener).
- Costs: each `recv` or `send` completion returns a frame that does nothing (the engine wants one) after pushing its event; an event waits for the next visit of a worker to its source; a source per connection is one allocation for the source and its state plus the locks and atomics of attaching and detaching it, which matters only for very short-lived connections at a very high rate (the design targets long-lived ones).
- Exactly one reply per request. A `Responder` dropped unsent answers 500, and so does a handler that panics (the panic ends there). A response the writer refuses, or a status below 200, becomes a 500. A HEAD request gets the head with the length of the body the handler gave. The server chooses `Connection`: `close` when the request, HTTP/1.0 without keep-alive, a parse error, a half-close or a stop says so; keep-alive otherwise.
- `Expect: 100-continue` is answered by the server alone, once the head is accepted; the handler is not consulted and cannot refuse. A body over `max_body_bytes` is 413 at the head, before it is read.
- `Responder::on_cancel(frame)` offers `frame` to the sink once if the request is cancelled; it is dropped without running if the reply comes first (the two race: after a half-close the reply is still sent, so the frame may run too).
- While a request is handled one `recv` stays pending. An error or reset on it sets the request's cancel flag (`Responder::cancelled`), counts `cancelled`, and ends the connection; the late reply is discarded and counted in `discarded`. End of stream (a half-close) sets the flag as a hint, but the reply is still sent, with `Connection: close`, and the connection then closes. Bytes that arrive meanwhile are kept; no further `recv` is issued until the reply is sent.
- Pipelined requests are answered in order, one at a time.
- Limits: `read_limit` for a request from its first byte (the remaining time is given to each `recv`), `idle_limit` for the wait for its first byte, `write_limit` for each reply. A passed read limit after the first byte answers 408 and closes; any other passed limit closes without a reply. A `send` that was cut short closes the connection.
- A final reply that closes the connection is followed by a linger: the write side is shut and input is discarded (at most `max_header_bytes + max_body_bytes`) until the peer closes, the budget is spent, or one deadline from the start of the linger passes: `linger_limit` (5 s by default), or `stop_linger_limit` (1 s) if shorter while the server is stopping. The deadline holds with `write_limit` `None` and against a peer that keeps sending.
- Accept: one accept at a time, re-armed after each accepted connection and after each close below the cap. An accept error is counted (`accept_errors`) and the accept is tried again after `accept_backoff` (100 ms by default) through the `timers` argument, a `Completions`: no hot loop, and the server is not left without an accept.
- Stop: the accept is cancelled; connections waiting for a request or lingering are closed (also one in the phase after `100 Continue`); a request in flight is answered with `Connection: close` (the stop is recorded before `stop` returns, so a reply given after it is closed) and closed after (after its linger). A request that completes after the stop is known is not handed to the handler, and no `100 Continue` is sent after it. The stop frame is offered, as the last thing the server does, once every connection is gone and its source has ended, no accept or retry is pending and every `Responder` has been used or dropped and its reply counted or discarded, and after the server let go of the listener socket, the handler, the `AsyncIo`, the timers and the lattice; a stop on a stopped server is offered at once. A handler that never answers keeps the server from finishing. The sink is the one thing kept, to report a stop, until the last `ServerHandle` is dropped, and the listener's source stays attached until then so that a stop asked for at any time is heard (the stop is an event of the listener, so it cannot be lost); the sink must live that long. What can still run after the notification is the server's own bookkeeping (a source's key frame going home), which touches nothing of the caller's. The lattice and the `AsyncIo` are held weakly, and the registry holds its connections weakly, so a server abandoned without a stop leaks through no reference cycle (stop it before dropping either); a lattice that is gone or closed refuses a connection and ends the server as a stop does. A cancel frame asked for after the peer broke the connection runs at once as long as the reply is owed.
- The counters are grouped on cache lines by who writes them (per request, per connection, rare).
- Allocated per connection: its record, a parser, an input buffer bounded by the limits and one read buffer of `read_chunk` bytes kept between reads; per request: the `Request`, the `Responder`, the response and its serialised bytes.
- No Miri shard: the server tests use sockets, which Miri cannot run; the shard list is unchanged.

**Tests.** `euhedral-net/tests/server.rs`, on a real lattice and `AsyncIo` over loopback, ordered by what the peer does and by channels and parked `Responder`s (the failing accept's counter is the one thing waited for by looking): the request and reply, keep-alive, pipelining, HTTP/1.0, `Connection: close`, a reply from a hopping frame, a dropped `Responder`, an unwritable response, `100 Continue`, HEAD, a large reply, the parse errors, the body limit, the cap, the three limits and the slow-drip read limit (408), a handler that panics, `a_peer_that_breaks_mid_request_sets_the_cancel_flag_and_the_late_reply_is_discarded`, `a_half_closed_peer_still_gets_its_reply_and_then_the_connection_closes`, the cancel frame (runs on a peer's departure and on a half-close, also when asked for late; dropped without running when the reply comes first), the stop tests (idle, in flight with `Connection: close`, owed `Responder`, after the `100 Continue` with the body arriving after the stop, a peer that never closes), the linger deadline against a dripping peer, and a failing accept. Each ends with no operation pending and no connection counted.

## HTTP/1.1 messages, a strict incremental parser and a writer (`euhedral-net`) (2026-11-14)

**What.** A new crate, `euhedral-net`, the message layer of an HTTP/1.1 server and client, with no I/O, no frame, no timer and no dependency. Types: `Request`, `Response`, `Headers` (ordered, repeats kept, names found without regard to case), `Method` (named variants and `Other`; a named token held in `Other` is still that method), `Version`, `TargetForm`, `ConnectionMode`. Parsers: `RequestParser` and `ResponseParser`, pure and incremental, with `Limits`, `Progress`, `State` and `PendingHead` (the head of a request whose body is still arriving, with `authority`, `keep_alive` and `expects_continue`). Writers: `write_response`, `write_response_head` (the head of a response to HEAD, with the length the body would have), `write_request` and `write_continue`. Errors: `ParseError` (`status()` is the status a server answers, or `None` for an error that has none) and `WriteError`. `reason_phrase` gives the usual phrase of a status.

**Why.** A server and a client built on `AsyncIo` need to read and write messages without a thread and without a buffer that grows with the peer's input. The parsers are separate from the I/O so that every rule can be tested on bytes alone, at every split, and the writer refuses whatever the parser would refuse, so what it writes parses back.

**Breaking:** none. A new crate in layer 4, with no dependency on another crate of the workspace yet.

**How to use it.** `let (used, progress) = parser.feed(bytes)?; bytes = &bytes[used..];` and act on `Progress::{NeedMore, HeadComplete { expect_continue, content_length }, Complete(message)}`. While a body is pending, `parser.pending_head()` shows the head. A server routes on `request.authority()`, not on the raw `Host` header. `write_response(&response, ConnectionMode::Close, &mut out)?`.

**Semantics.**
- `feed` consumes the bytes of the message being read and returns the count, stopping at a message's end: the caller keeps the rest (pipelining) and the parser never holds more than one message within its limits. Any split of the input, down to one byte per call, gives the same events and the same error. An empty feed changes nothing. After an error the parser stays failed, returns the same error (also for an empty feed) and holds nothing. `buffered()` is the number of bytes of the current message held so far.
- Limits (`Limits`): the start line with its CRLF (414), all header bytes with their CRLFs and the closing empty line (431), the header count (431) and the body (413, from the `Content-Length` once the headers are read). Each is checked on the chunk about to be copied, so the byte past a limit is never buffered. Empty lines before a request line (RFC 9112 section 2.2) are skipped, at most four.
- Refused, by the smuggling risk of leniency (RFC 9112 sections 2.2, 3, 5.1, 5.2, 6.1 and 6.3; RFC 9110 section 8.6), each with its own error: a bare LF or a stray CR (400; the RFC lets a recipient accept a bare LF, this crate does not), obsolete line folding, whitespace between a name and its colon, a name that is not a token, a value with a control character or a byte above 0x7e, a request line that is not three parts with single spaces, a lowercase or malformed version (all 400), a version other than 1.0 and 1.1 (505, HTTP/1.2 included), a `Content-Length` that is not digits fitting in 64 bits, signed or empty, `Content-Length` values that differ in several lines or in a list (identical ones are accepted), `Transfer-Encoding` together with `Content-Length` (all 400).
- Host and target: more than one `Host` line on any version, no `Host` on HTTP/1.1, or a `Host` that is not a host with an optional port is 400 (an empty value is allowed). The host is a registered name of letters, digits and `-._~` (stricter than RFC 3986: no percent-encoding and no sub-delimiters, which hide bytes from one reader and show them to another), an IPv4 address, or a bracketed IPv6 address checked as one (the IPvFuture form is refused); the port is at most five digits and at most 65535. A target must fit its method (RFC 9112 section 3.2): origin-form starts with `/`, asterisk-form is `*` for OPTIONS only, authority-form is `host:port` for CONNECT only, absolute-form has a scheme and an authority; otherwise 400. `Request::authority` is the authority of an absolute-form or authority-form target, which wins over `Host`, else the `Host` value.
- `Transfer-Encoding` on a request: empty list elements are ignored (RFC 9110 section 5.6.1); when the last non-empty coding is `chunked` the request is well formed but this crate does not decode a chunked request body (411); any other last coding, or no coding, is 400 (section 6.3); any `Transfer-Encoding` on an HTTP/1.0 request is 400 (section 6.1).
- Keep-alive (`Request::keep_alive`, `Response::keep_alive`, `PendingHead::keep_alive`): HTTP/1.1 stays open unless `Connection` holds `close`; HTTP/1.0 closes unless it holds `keep-alive` (and not `close`). `expect_continue` and `expects_continue` are true only for `Expect: 100-continue` on HTTP/1.1 with a body pending; an `Expect` of another kind is ignored.
- The response parser reads a status line (`HTTP/1.x`, three digits 100 to 599, a space, a reason that may be empty; a missing space before a missing reason is refused), headers and a `Content-Length` body. A response to HEAD (`set_response_to_head`, which applies to the next final response only) and a 1xx, 204 or 304 have no body; any other without `Content-Length` is `MissingContentLength`, and `Transfer-Encoding` is an error: the client is minimal and does not read to the end of the connection or decode chunks.
- The writers write HTTP/1.1 only. `ConnectionMode` (`Close`, `KeepAlive`, `Unspecified`) sets the `Connection` line; it is ignored for a 1xx response, which never carries one. `Content-Length` is set from the body (not on 1xx, 204 and 304, which must have no body; on a request, with a body or for POST, PUT and PATCH). `write_response_head` takes the length explicitly (refused on a 1xx or 204, allowed on a 304). `write_request` needs exactly one valid `Host` and a target that fits the method (a method is compared by its token, so `Other("CONNECT")` is CONNECT). Everything else that could carry a CR or LF, a status outside 100 to 599, and a caller's `Content-Length`, `Transfer-Encoding` or `Connection`, is refused with the output unchanged.
- A header value is ASCII (visible characters, space and tab); the obsolete 0x80 to 0xff text is refused, so values are `String`s.

**Tests.** In `euhedral-net/src/tests.rs`: tables of good and bad requests and responses, each run at every split and byte by byte (`good_requests_parse_to_the_expected_message_at_every_split`, `bad_requests_fail_with_the_exact_error_and_status_at_every_split`, the response equivalents, `hosts_and_target_forms_that_are_valid_parse`); pipelining and consumption (`a_pipelined_pair_comes_out_as_two_requests_at_every_split`, `the_parser_consumes_only_the_current_request`, `pipelined_good_requests_are_all_yielded_at_random_splits`); the pending head and the expectation (`a_head_with_a_body_pending_is_observable_with_the_expectation`, `the_pending_head_is_visible_while_the_body_is_pending`, `the_pending_head_answers_keep_alive_and_the_expectation`, `the_authority_is_the_targets_when_it_has_one_and_the_host_otherwise`); `buffered_is_every_byte_held_until_the_message_completes`, `an_empty_feed_does_nothing_in_every_state_but_failed`, `a_failed_parser_stays_failed_and_holds_nothing`; the limits at the limit and one byte over; `the_head_flag_applies_to_one_final_response_only`; the writers (`a_written_response_parses_back_to_the_same_message`, `a_head_only_response_carries_the_explicit_length_and_no_body`, `the_request_writer_needs_exactly_one_valid_host_and_a_target_for_the_method`, `a_named_method_written_as_other_behaves_as_the_named_method`, `an_interim_response_never_carries_a_connection_line`, `the_reason_table_holds_the_common_statuses`, `the_writer_refuses_what_could_split_a_message`, `the_writer_output_is_exact`); and fixed-seed random feeds (`whatever_a_writer_accepts_this_parser_reads_back`, which also compares methods and headers, `a_bad_row_followed_by_anything_still_fails_the_same_way`, `arbitrary_and_mutated_bytes_never_panic_and_never_pass_the_strict_tables`). The README examples are doctests. A Miri shard runs the unit tests (every fifth split point under Miri, byte by byte always, and a smaller random feed).

## A socket operation can have a time limit and can be cancelled (2026-11-14)

**What.** `AsyncIo::send_with`, `recv_with`, `accept_with` and `connect_with` take an `OpOptions { limit: Option<Duration> }` and return `io::Result<OpId>`; `AsyncIo::cancel(id: OpId)` asks a pending operation to end. A cancel ends the operation with an error of kind `Other` carrying `Cancelled`, a passed limit with kind `TimedOut` carrying `LimitPassed`; `Cancelled::is`, `LimitPassed::is` and `moved_of` test them and read the bytes moved.

**Why.** A caller could not bound a socket operation in time or give up on one: a receive on a silent peer, an accept with no client or a connect to an address that does not answer stayed pending for as long as the peer chose, and could not be undone short of closing the socket.

**Breaking:** none. `send`, `recv`, `accept`, `connect` and every other call keep their signatures and behaviour. The `Engine` trait that gained the limit and `cancel` is crate-private.

**How to use it.** `let id = io.recv_with(socket, buf, OpOptions { limit: Some(Duration::from_secs(1)) }, then)?;` and, from any worker, `io.cancel(id)`. In the continuation, `LimitPassed::is(&error)` is the limit and `Cancelled::is(&error)` is the cancel.

**Semantics.**
- The continuation runs exactly once, with the buffer (or owned value) back, however the operation ends; the socket is usable afterwards.
- Three results are told apart on both platforms. A cancel is kind `Other` with a `Cancelled` payload, not `Interrupted` (which means "retry": a retry loop would reissue a cancelled operation). A passed limit is kind `TimedOut` with a `LimitPassed` payload and no OS code; an `ETIMEDOUT` of the system has a code and no payload. An operation Windows aborted (`ERROR_OPERATION_ABORTED`, which `std` also reads as `TimedOut`) keeps its code and carries neither payload. On Linux an `EINTR` of an operation that was cancelled, or whose limit passed, is reported as that cancel or limit.
- The limit counts from the call and bounds the whole operation: no piece of a send starts after it passed (Linux checks before resubmitting a piece, Windows before it goes in again).
- A send that ended early may have sent part of its bytes: both errors carry the count (`moved_of`), and a stream on which a send ended early is no longer at a position the caller knows. A receive, accept or connect moves none that it reports; a connect that ended early leaves its socket mid-handshake: close it.
- `cancel` never blocks and may be called from any worker or from inside a continuation. An `OpId` names the `AsyncIo`, the slot and the slot's generation: a cancel for an operation that already ended, also after its slot was reused, or with the id of another `AsyncIo`, does nothing. A cancel that loses a race with the completion leaves the real result; the one that wins ends the operation with `Cancelled`. A second cancel does nothing. A cancel made between two pieces of a send is queued behind the next piece (both are offered under the lock the reaping holds), so it cannot be lost.
- Linux and Android: a linked timeout (absolute, monotonic clock) and an async cancel by the operation's user data; no timer thread, no scan; a kernel with linked timeouts and absolute timeouts (5.6) is needed for a limit. A limited operation allocates a `Box<[Entry; 2]>` for each piece it submits (the operation and its timeout go in together), and the queue's `Item` is as large as that pair's box and an entry. A ring keeps an eighth of its completion queue for cancels: operations stop at seven eighths, so a cancel finds room as soon as the cancels before it completed (they need no peer to speak). An operation whose next piece still waits for room in the queues is ended where it waits, by its cancel or when its limit passes (the flush notices both, the poll concludes it with `Cancelled` or `LimitPassed` and the bytes moved so far), so neither depends on another operation completing; the flush reads the clock while a limited piece waits, and walks the backlog for limits only once the earliest may have passed, and for cancels only while one is left in it.
- Windows: `CancelIoEx` on the operation's `OVERLAPPED`, under the table's lock so that a reused record cannot be hit; the crate has no timer, so a limit is a deadline in the engine's table, and the operation ends at the first poll after it expires. The soonest deadline is an atomic: a poll before it takes no lock. Limits and cancel apply to socket operations on the completion port. Not compiled or run on a real Windows in this change: the real `Sys` calls (`CancelIoEx`, the clock) are untested, the simulated engine is tested.
- The lock-site counts of `hot_fix_ratchet` rise from 5 to 7 for `uring.rs` and from 31 to 33 for `win/mod.rs`: the cancel path takes the ring list and the ring's operations (Linux), and `request_end` and `expire_limits` take the table's lock (Windows, the latter only once a deadline passed). None is taken per completion.

**Tests.** `tests/socket_limits.rs` (Linux, over loopback): `a_receive_with_a_limit_on_a_silent_peer_times_out_and_the_socket_receives_afterwards`, `a_limited_operation_that_finishes_in_time_ends_once_and_leaves_no_trace`, `a_cancelled_receive_ends_once_with_the_cancelled_error_and_the_socket_receives_afterwards`, `a_cancelled_send_to_a_peer_with_full_buffers_ends_once_and_a_limited_one_times_out`, `a_cancel_that_comes_after_the_completion_delivers_the_real_result_once`, `cancelling_an_operation_that_ended_does_nothing_even_after_its_slot_was_reused`, `a_limited_accept_with_no_peer_times_out_and_the_listener_accepts_afterwards`, `a_limited_connect_to_a_peer_that_does_not_answer_times_out`, `a_cancel_from_another_worker_ends_the_operation_once`, `cancelling_a_limited_operation_ends_it_with_the_cancel_and_no_timeout_follows`, `the_id_of_another_asyncio_cancels_nothing`; in `uring.rs`: `a_cancel_between_two_pieces_queues_behind_the_next_piece_and_ends_the_send`, `a_cancel_does_not_wait_for_room_in_a_full_completion_queue`, `a_cancel_ends_an_operation_that_waits_in_the_backlog`, `a_limit_ends_an_operation_that_waits_in_the_backlog`, `no_piece_of_a_send_starts_after_its_limit`; and in `win/tests.rs` on the simulated engine: the receive, in-time, cancel, send, race, slot-reuse, between-pieces, accept and connect cases, `an_operation_the_os_aborted_is_none_of_cancel_and_limit`, `the_id_of_another_engine_cancels_nothing`, `a_cancelled_limited_operation_leaves_the_limit_set_and_ends_once` and `a_send_ended_between_pieces_says_how_many_bytes_went`. The README example is built as a doctest.

## A completion source can be built without device lanes (2026-11-14)

**What.** `Completions::without_lanes() -> Arc<Completions>`: a source with no lane pool.

**Why.** A program with no device open, or between closing one and opening the next, still needs frames at deadlines and its own pending work polled; `Completions::new` required a pool.

**How to use it.** `let completions = Completions::without_lanes();` then `at`, `after`, `register` and `after_retired` as usual, driven by the poll frame in a lattice or by `reap` and `pull` by hand.

**Semantics.**
- `at`, `after`, `register`, `after_retired`, `pending`, `reap`, the lateness figures and the poll frame's wake-ups (the deadline, the bell, the blind back-off) behave as on a source with lanes; nothing reads a lane.
- `after_marker` has no lane to read and is refused as a registration after `complete` is: the frame is leaked and counted in `leaked_unreached` (the lane the marker names may still be using what it holds, so it is not finished), `pending` does not count it, and debug builds panic.
- A timer is never emitted before its deadline and goes out in the first reap at or after it; timers due in one reap go out in registration order, not sorted by deadline (unchanged from a source with lanes).
- A source built by `new` is unchanged, including holding its lanes for its life.

**Tests.** In `completions.rs`: `due_timers_without_lanes_are_emitted_in_registration_order_and_none_before_its_deadline`, `a_pending_operation_registered_without_lanes_is_polled_and_completes`, `a_ready_token_registered_without_lanes_completes`, `a_marker_without_lanes_is_refused_and_its_frame_is_leaked_and_counted`, `a_retirement_cell_registered_without_lanes_completes_when_it_arrives`, `pending_and_reap_report_without_lanes` (none can compile on the old code).

## A lane can copy a tile between pitched device buffers (2026-11-13)

**What.** `LaneEnqueue::copy_pitched_on_device(dst, dst_pitch, src, src_pitch, row_bytes, rows)` (an `unsafe fn`, on every submitter: a stream's, a shared lane's, a recording's, on the CUDA and fake backends) copies `rows` rows of `row_bytes` bytes from `src` (rows `src_pitch` bytes apart) to `dst` (rows `dst_pitch` bytes apart), device to device, as one operation. `ShapeHasher::copy_pitched` records it in a shape.

**Why.** A caller moving a tile between two pitched buffers had to enqueue one `copy_on_device` per row.

**Breaking:** none for callers. `LaneEnqueue` gains a required method, so **Migration:** an implementation of the trait outside this repository adds it (nothing here is affected).

**How to use it.** `unsafe { e.copy_pitched_on_device(dst, dst_pitch, src, src_pitch, row_bytes, rows) }` in a submission, with both pitches at least `row_bytes`.

**Semantics.**
- Row `i` is read at `src + i * src_pitch` and written at `dst + i * dst_pitch`. Nothing else is read or written: the gaps between rows, and the bytes after the last row, are untouched (each range ends at `pitch * (rows - 1) + row_bytes`). The source and destination rows must not overlap.
- A pitch shorter than `row_bytes`, or a range that overflows `usize`, is `GpuError::Invalid`, and nothing is enqueued. The check runs first, so it applies when `rows` or `row_bytes` is zero too (the overflow check does not: with nothing to copy there is no range).
- Zero `rows` or zero `row_bytes` enqueues nothing on the device. The operation is still part of a recorded shape, `rows` and `row_bytes` included: an empty tile is another shape than a non-empty one. The fake backend logs nothing for it either.
- The CUDA backend enqueues one `cuMemcpy2DAsync` on the lane's stream; a copy whose rows are contiguous on both sides (one row, or both pitches equal to `row_bytes`) is one `cuMemcpyDtoDAsync`, so it takes the same path as `copy_on_device`.
- Recorded into a graph it replays as recorded, like any copy: copies are not updated in place, so an update pass accepts only a sequence whose pitched copies have the same addresses, pitches, `row_bytes` and `rows` (the shape holds them all, and a pitched copy is another shape than a plain copy of the same bytes and than the same copy with the pitches swapped).
- The driver refuses a pitch above its device's maximum (`CU_DEVICE_ATTRIBUTE_MAX_PITCH`, usually 2^31 - 1) as a call error; the fake backend has no such limit.
- The fake backend runs it in the order of its lane like any copy, logging one `FakeOp::Copy`, and faults when either range is outside an allocation.

**Tests.** `tests/fake_pitched_copy.rs` (destination and source pitches different, packed rows, the last row's gap, one row, the plain case, zero counts, each refusal, the shape by every field, the shape against a plain copy, record, replay and update on the fake backend) and, on a card, `tests/cuda_pitched_copy.rs::a_pitched_copy_moves_the_rows_and_leaves_the_gaps_alone_directly_and_replayed` (every byte of the destination, gaps included, after a direct copy, a recording's run and a replay).

## A custom stage can be tested without a graph (2026-11-13)

**What.** `testing::StageHarness` (feature `testing`) calls a `Stage`'s hooks directly. `StageCx` and `GateRef` still cannot be built outside the crate; the harness builds them.
- `StageHarness::new(lanes)`, with `with_stage_id`, `on_lane` and `waiting_for` to state what the stage sees (`StageCx::stage`, `lane`, `waits`, and the pool).
- `run(&stage, &quantum) -> HarnessRun` (the stage's answer and whether it took its gate), `pass_gate(..) -> PassGate`, and `abandoned(.., home)` (the lane id of the pool, whose queue the hook is given).
- `HarnessRun::contract_breach()` and `PassGate::contract_breach()` (both `Option<&StageError>`, computed once when the call returns, so no clone on the common path): the `Fatal` a graph would fail the quantum with where the stage broke the contract (`Held` with no gate taken, a gate taken and `Ok` or `Retry` answered, a marker that is no lane of the pool, `pass_gate` returning `false` without a gate). The graph and the harness share the conditions' messages and the pool test.
- `gate_events() -> Vec<GateEvent>`: how each gate the stage took was spent (`Released`, or `Failed(error)`, a drop unspent arriving as `Fatal`).

**Why.** A user's test of a custom stage had to build a one-stage graph on a running lattice and smuggle its results out with a `'static` transmute and a raw pointer.

**How to use it.** Nothing to change. Enable `testing` in a dev-dependency; the pool can be a `FakeDevice::pool`, and what the stage enqueued is read from the fake device.

**Semantics.**
- A call runs the hook on the calling thread, inside a hot scope (a lifecycle lock in `run` or `pass_gate` is a violation), and returns; nothing is scheduled and a panic of the stage propagates (a graph fails the quantum with it).
- `run` is hot in a graph; `pass_gate` is hot there except for a root stage with no pending edges, which is asked at admission. The harness keeps it hot for every stage (the strict side), because a stage's author does not control the topology.
- `waiting_for` merges the markers as the graph does (the latest per lane) and drops those of the stage's own lane. A second `StageCx::hold` in one run panics as in a graph.
- A released gate does not run the stage again (the test calls `run` again, as the graph would), and a failed gate fails no quantum: both are recorded.
- The real path is untouched: the harness constructors are `pub(crate)` and exist only with the feature, and `StageCx`'s fields and the graph's construction of it are as before.

**Tests.** `testing::stage::tests`: `run_shows_the_context_it_was_given_and_what_it_submitted`, `a_failing_stage_is_seen_as_failed`, `a_held_run_shows_its_gate_and_how_it_is_spent`, `a_gate_dropped_unspent_arrives_as_fatal_and_held_given_to_fail_too`, `pass_gate_shows_whether_it_held`, `a_second_hold_in_a_run_panics_as_in_a_graph`, `the_abandoned_hook_is_called_with_the_queue_of_the_lane_given`, `the_abandoned_hook_gets_the_lane_it_is_given_not_another`, `the_stage_sees_the_id_it_was_given`, `a_gate_is_spent_for_the_stage_id_of_the_harness`, `waits_are_normalised_as_the_graph_does`, `the_run_says_what_a_graph_makes_of_the_answer`, `pass_gate_says_what_a_graph_makes_of_the_answer`, and (debug builds) `hot::a_lifecycle_lock_in_run_is_a_violation_as_in_a_graph`, `hot::a_lifecycle_lock_in_pass_gate_is_a_violation_as_in_a_graph`; and the doctest on `StageHarness`.

## A kernel can take a tensor map by value (2026-11-13)

**What.** `TensorMap` (exactly 128 bytes, `#[repr(C, align(64))]`, a `KernelArg`), `TiledMap` (the description), the enums `MapDataType`, `Interleave`, `Swizzle`, `L2Promotion`, `OobFill`, and `MAX_RANK` (5), at the crate root. `TensorMap::tiled(&CudaGpu, &TiledMap)` (feature `cuda`) encodes one with `cuTensorMapEncodeTiled`; `TiledMap::check` refuses an invalid description first; `TensorMap::fake(&TiledMap)` (feature `fake`) makes a stand-in. `MAX_ALIGN` (64) is the largest alignment `Args` takes. `GpuFns` gains `tensor_map_encode_tiled`, an `Option`.

**Why.** A kernel that moves tiles with the Tensor Memory Accelerator (compute capability 9.0 and newer) needs a driver-encoded descriptor of the global tensor as a by-value argument: the call was not bound, and `Args` refused an argument aligned above 16 bytes, which the descriptor is.

**Breaking:** none for callers. `Args` used to panic on an argument aligned above 16 bytes and now takes up to 64 (placed at an offset of its alignment); only a type that was refused before is affected. `GpuFns` is a public struct with a new field, so **Migration:** code that builds one by a struct literal adds `tensor_map_encode_tiled` (nothing in this repository does).

**How to use it.** In a prepare, `TensorMap::tiled(&gpu, &TiledMap { address, data_type, rank, dims, strides, box_dims, element_strides, interleave, swizzle, l2_promotion, oob_fill })` with the tensor's device address, then `Args::new()...arg(map)` for a parameter declared `const __grid_constant__ CUtensorMap map`, in a lane, eager, recorded or updated. Keep the memory allocated until the last kernel that reads it retired. The map is a copy of bytes: no drop, and no driver call to pass it again.

**Semantics.**
- `Args` storage is unchanged (16-byte aligned) and an argument is placed at an offset that is a multiple of its alignment, as before, so the offsets, layout hash and bytes of every argument list of alignment 16 or less are the same as they were; a 64-aligned argument is placed at a 64-aligned offset. The driver reads each argument through the pointer the launch gives it, for the size of the kernel's parameter (`cuLaunchKernel` takes an array of pointers and lays the parameter buffer out from the kernel's own offsets), so the host address is no condition of the launch. An argument aligned above 64 bytes is still refused with a panic.
- The shape fingerprint and an argument's layout hash see a tensor map as 128 bytes at alignment 64, like any value: another map is the same shape, so a recorded launch updates in place with it.
- `tiled` makes the context current for the call (the driver wants one) and is a host-side computation. `check` covers the general limits only; the driver still refuses the rest (a 32-byte address and strides for 32-byte interleave and the 16-byte-aligned packed types, the packed types' extent multiples and `box_dims[0] == 128`, a `box_dims[0]` times the element size that is not a multiple of 16 bytes or is wider than the swizzle span, interleave and swizzle combinations) as a call error naming `cuTensorMapEncodeTiled`. `check` refuses a rank outside 1 to 5, an address off 16 bytes, a zero or over-2^32 extent, a box over 256, a traversal stride outside 1 to 8, a byte stride that is zero, off 16 or over 2^40, interleave below rank 3, and the NaN fill for a non-floating-point type, as `GpuError::Invalid` naming the field. A driver without the call (older than CUDA 12.0) gives an `Invalid` saying libcuda has no `cuTensorMapEncodeTiled`.
- The value types are in every backend's build; the fake map is a deterministic function of its description and no descriptor a device could use, so a fake-backed test can record, replay and update a launch that takes one.
- The alignment is 64, as the driver's documentation requires of the map's address; the CUDA 13 header declares `alignas(128)`, which nothing on the host depends on.

**Tests.** Unit: size, alignment and `KernelArg`; each refusal of `check`; `Args` offsets, layout hash and bytes of small-alignment lists are as they were (literal expected values), a 64-aligned argument sits at a 64-aligned offset, `Args` holds a map after other arguments and gives its bytes back, `set` and `assign` move it whole, an argument aligned to 128 is still refused; the fake map follows its description. `tests/fake_tensor_map.rs`: a kernel with a map is recorded, fingerprinted, updated and replayed. Device: `tests/cuda_tensor_map.rs` `a_tile_copied_through_a_tensor_map_equals_its_source` (a kernel copies one tile through `cp.async.bulk.tensor` into shared memory and out; the result equals the source tile eagerly, from a recording, its replay and the replay after an update, and a map one row down reads the tile one row down, so a wrong or shifted descriptor fails it; skips below compute capability 9.0 or without the call). `tests/cuda_tensor_map_untiled.rs` `a_map_that_was_never_encoded_fails_the_launch_fast` (a kernel given an all-zero map faults or traps and its launch retires as a failure within a bounded time instead of hanging; its own process, since a fault poisons the context).

## The CUDA backend builds and runs on Windows (2026-11-13)

**What.** Feature `cuda` of `euhedral-memory` and `euhedral-gpu` now builds for Windows and drives the card through `nvcuda.dll`.
- `euhedral_memory::cuda::loader::Library` is the one dynamic-loader wrapper: `open(name)`, `symbol(name)`, `require(name)` and `file_of(address)`. `dlopen`, `dlsym` and `dladdr` on Unix; `LoadLibraryExW`, `GetProcAddress` and `GetModuleHandleExW` with `GetModuleFileNameW` on Windows. `loader::DRIVER_LIBRARY` is `libcuda.so.1` or `nvcuda.dll`.
- `cuda::ShareableHandle` is `std::os::fd::OwnedFd` on Unix and `std::os::windows::io::OwnedHandle` on Windows. `Vmm::export_fd` returns it and `Device::import_fd` takes it (the names are unchanged).
- NVRTC is found on Windows through its own search order (below).
- `StreamCallback` is `unsafe extern "system" fn`, the declaration of `CUDA_CB`.
- CI runs the CUDA clippy and test steps of both crates on the Windows runner as well.
- The `alloc_sweep` and `copy_rate` examples (POSIX fds, `mmap`) are Unix programs; on Windows they print a note and exit. `libc` is a dependency on Unix only; `euhedral-gpu` no longer depends on it.

**Why.** The backend was Linux only: it called `dlopen("libcuda.so.1")` and `dlsym` directly, exported allocations as `OwnedFd`, and found NVRTC with `dladdr` and `.so` names. A program on Windows could not drive an NVIDIA card through `euhedral-gpu`.

**How to use it.** On Linux nothing changes (`ShareableHandle` is `OwnedFd`). On Windows build with `--features cuda`; with no driver `Driver::load()` is `Err("nvcuda.dll not found")` and the device tests skip. Code that passed an `OwnedFd` between `Vmm::export_fd` and `Device::import_fd` names `ShareableHandle` to be portable.

**Semantics.**
- Library names: `Library::open` is `unsafe` (loading runs the library's initialisers). On Unix a name goes to the dynamic linker. On Windows a bare name is looked for in the system directory only (`LOAD_LIBRARY_SEARCH_SYSTEM32`: never the working directory or `PATH`), an absolute path is loaded with `LOAD_WITH_ALTERED_SEARCH_PATH` so the libraries it depends on (NVRTC's builtins) are looked for beside it, and a relative path is an error. A failed open is `"<name>: <loader's reason>"`; a missing symbol is `"no <symbol>"` (`"libcuda: no <symbol>"` from the driver tables, `"nvrtc: no <symbol>"` from NVRTC, as before). A library is never closed.
- NVRTC on Windows, in order: the explicit `CompileOptions::compiler` (only it, when given); `EUHEDRAL_NVRTC`; the files `nvrtc64_130_0.dll` and `nvrtc64_120_0.dll` found by walking the absolute entries of `PATH` (the loader's own search is not used: it would try the working directory); then `bin\x64` and `bin` of `CUDA_HOME` and `CUDA_PATH`, each directory's `nvrtc64_<N>_0.dll` files newest first. The `nvrtc-builtins64_*.dll` files beside a chosen file are loaded first. The Linux order is unchanged.
- Windows export: an allocation made exportable is created with handle type `CU_MEM_HANDLE_TYPE_WIN32` and an `OBJECT_ATTRIBUTES` as `win32HandleMetaData` (the type `cuda.h` documents: only its length set, so the default descriptor and no name); `export_fd` returns an NT handle that the caller owns and closes by dropping it.
- Windows import: `CU_EXTERNAL_MEMORY_HANDLE_TYPE_OPAQUE_WIN32`. CUDA does not take ownership of an NT handle, so `import_fd` closes the handle it was given when it returns (the import holds its own reference). On Unix CUDA takes the fd on success and `import_fd` closes it on failure, as before.
- Type widths: no binding uses `long` or `unsigned long`; sizes are `usize` (`size_t`), addresses `u64` (`unsigned long long`), so LLP64 changes nothing.
- Not verified on a Windows machine with a card: see the tests.

**Tests.** No device needed, on both platforms: `cuda::loader::tests` (`a_missing_library_is_an_error_naming_it`, `a_name_with_a_nul_is_an_error` (asserts the message), `the_driver_library_is_found_or_reported_by_name`, `a_missing_symbol_is_named`, `a_symbol_is_found_and_its_file_is_the_library`, `an_address_outside_any_library_has_no_file`); `cuda::nvrtc::tests::the_windows_search_order_is_explicit_env_names_then_toolkit_bins` and `the_builtins_library_is_recognised_by_platform_name` (the Windows order is a pure function, tested on every host). The existing device tests (`tests/cuda.rs`, `tests/cuda_*.rs`) compile for Windows and skip when `Driver::load()` fails. With a card on Windows: `cargo test -p euhedral-memory --features cuda` and `cargo test -p euhedral-gpu --features cuda`, in particular `vmm_exports_a_shareable_handle`.

## A kernel can be opted in to more dynamic shared memory (2026-11-13)

**What.** `Module::kernel_with(name, KernelOptions { max_dynamic_shared_bytes })`, beside `Module::kernel`, which is unchanged and equal to `kernel_with(name, KernelOptions::default())`. `KernelOptions` is `Default` (0 leaves the driver's default). `CudaKernel::max_dynamic_shared_bytes()` (an `Option`: `None` when the driver would not report its default and the kernel was not opted in) and `FakeKernel::max_dynamic_shared_bytes()` report the limit.

**Why.** A launch that asks for more dynamic shared memory than the driver's default fails in the driver, which wants the kernel opted in with `cuFuncSetAttribute` first; nothing in the crate could do that, and the driver's error does not say which kernel or how many bytes.

**Migration.** Nothing breaks: `Module::kernel_with` is a provided method that forwards default options to `kernel` and refuses any other as `Invalid`; the CUDA and fake backends override it. An implementor of `Module` outside this repository compiles unchanged.

**How to use it.** `module.kernel_with("name", KernelOptions { max_dynamic_shared_bytes: 64 * 1024 })`, then `Launch { shared_bytes: 64 * 1024, ..Launch::linear(n, block) }`.

**Semantics.**
- On CUDA a value above the kernel's current limit is set once, at the lookup, with `cuFuncSetAttribute(CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES)`; the launch path makes no driver call for it. A value the device refuses is an error at the lookup that names the kernel and the value.
- The limit belongs to the kernel of the module, as the driver's attribute does: every handle of it shares one limit. A second lookup with a larger value raises it for all handles; a lookup with a smaller value or none never lowers it. The limit is the largest value any lookup asked for.
- A launch (lane, eager, recorded or probed: the check is first, in every mode, one load and a compare) whose `shared_bytes` exceed the limit is `GpuError::Invalid` from the crate, naming the kernel, the bytes asked and the limit, and nothing is enqueued; it comes before the argument-size check. If the driver will not report the default (or reports a value that is no size), the limit is unknown: every opt-in with a value above the largest one set is made, and a launch is left to the driver until one has. Without an opt-in the limit is the driver's own value for the kernel, read at its first lookup with `cuFuncGetAttribute`, not a constant of the crate. `shared_bytes` is in the shape fingerprint, and an update reuses the recorded launch and kernel and changes only arguments, so a recorded launch cannot exceed its limit later.
- The fake backend records the option and fails a launch above the limit the same way; its limit without an opt-in is `fake::DEFAULT_DYNAMIC_SHARED_BYTES` (48 KiB) and a value above `fake::MAX_DYNAMIC_SHARED_BYTES` (227 KiB) is refused at the lookup; both are what the fake models, no fact about a device.

**Tests.** `tests/fake_kernel_options.rs` (the option is recorded, a default lookup equals default options, a launch above the limit is the named error, in a lane, a recording and a probe, and enqueues and runs nothing; an opted-in launch up to the limit; repeated lookups; a value above the device's maximum refused); device: `tests/cuda_dynamic_shared.rs` `a_launch_with_64_kib_of_dynamic_shared_memory_runs_after_opt_in`.

## A launch can be a programmatic dependent launch (2026-11-13)

**What.** `Launch` gains `programmatic: bool` (false from `Launch::linear`) and the builder-style `Launch::programmatic(bool)`. On CUDA a programmatic launch goes through `cuLaunchKernelEx` with `CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION` set to 1; any other launch still goes through `cuLaunchKernel`, unchanged. The flag is part of the shape fingerprint. `FakeOp::Launch` gains `programmatic`.

**Why.** A kernel that reads what the previous kernel on its stream wrote can overlap its own start-up with the previous kernel's tail, and wait for the data itself, but only if it is launched with the attribute; a lane had no way to ask for it, eagerly or in a graph.

**How to use it.** `Launch::linear(n, block).programmatic(true)`, and the kernel calls `asm volatile("griddepcontrol.wait;");` before it reads the previous kernel's output (without the wait the kernel races). Needs compute capability 9.0 or newer. A struct literal of `Launch` needs the new field; a match on `FakeOp::Launch` needs `..`.

**Semantics.**
- A recording captures the launch with the attribute, so the captured graph holds a programmatic edge (the device test reads the edge type through the `test-hooks` method `CudaGraph::edge_types_into`, and sees a plain edge without the flag). An update pass only changes node parameters, never the edges; the executable's edges are not queryable, so the test pins the results after an update, not the edge.
- The flag is in the fingerprint: a body with the flag never matches a graph recorded without it (`ShapeChanged` on an update, a re-record in a graph cache), nor the reverse.
- If the loaded driver has no `cuLaunchKernelEx`, a programmatic launch is `GpuError::Invalid` at the launch call; launches without the flag work as before.
- The fake backend carries the flag and reports it in `FakeOp::Launch`.

**Tests.** `tests/fake_graph.rs`: `the_programmatic_flag_changes_the_fingerprint_and_a_body_with_it_does_not_hit_a_recording_without`, `the_fake_reports_whether_a_launch_was_programmatic`; the shape tests in `shape.rs`; device: `tests/cuda_programmatic.rs` `a_programmatic_chain_gives_the_same_result_eagerly_and_from_a_recorded_updated_graph`.

## A hit can replay the recording as it is (2026-11-13)

**What.** `SharedGraphCache::set_replay_as_recorded(bool)`, off by default. With it on, a hit launches the recorded graph without running the body. `Gpu` gains `unchanged`, an update pass that only compares; its default answers `Ok(None)` ("cannot tell"), and the debug check then falls back to the update pass, which catches a changed shape only.

**Why.** Every hit ran the body as an update pass: the whole body on the host, a hash of its shape and a comparison of every launch's arguments. For a recurring unit whose key already fixes every buffer and size, that pass is pure cost.

**How to use it.** Call `set_replay_as_recorded(true)` on the shared cache. **The caller promises that the key covers every argument of the body**: every address, size and value of every launch, and the shape. Two units under one key must be the same launches with the same arguments. Also, **the body does nothing outside its enqueues**: no writes to host buffers, no errors that matter; a release build never runs it on a hit, and a debug build runs it only through the comparing pass, so a violation of this is not caught. A key that forgets a field replays the instance's current arguments (the recording's, or those of the last update made while the option was off) silently, in a release build.

**Semantics.**
- The option is an atomic of the shared cache: it may change while threads run, and a run reads it once, at its start. Off, nothing changes.
- A miss records as before, and a recording is the same either way.
- Release builds run no pass on a hit. Builds with `debug_assertions` still run one, with `Gpu::unchanged`, which applies nothing, and panic if it finds a changed argument or another shape, or a body that now asks for a library stream; the message says that the key does not cover them.
- A hit that replays this way counts in `replays`, as any replay.

**Tests.** `graph_cache::shared_tests`: `a_hit_replayed_as_recorded_runs_no_pass_of_the_body` (asserts no call of the body in a release build, one per hit in a debug build), `a_hit_replayed_as_recorded_panics_when_the_key_hides_a_changed_argument`, `a_hit_replayed_as_recorded_panics_when_the_key_hides_a_changed_shape`, `a_hit_replayed_as_recorded_panics_when_the_body_now_asks_for_a_library_stream`, `a_backend_that_cannot_compare_falls_back_to_the_update_pass` (debug builds), `with_the_option_off_a_hit_runs_the_pass_and_applies_new_arguments`; device: `hits_replayed_as_recorded_give_the_results_of_the_eager_run` in `tests/cuda_lane_graphs.rs`.

## A kernel module can compile for the architecture-specific target (2026-11-13)

**What.** `CompileOptions::arch_specific: bool` (default `false`). When set, `from_source` compiles `sm_XYa` machine code for the device's exact architecture (for example `sm_120a`), so kernels that use instructions of one architecture variant compile, and `__CUDA_ARCH_SPECIFIC__` is defined. `cuda::Target` gains `CubinSpecific(u32)`, with `name()` and `extension()`; `Nvrtc::arch_specific_target_for` picks it.

**Why.** The target came from the device alone, as `sm_XY` or PTX, so no kernel could use an instruction that only an architecture-specific target accepts.

**How to use it.** Set `arch_specific: true` in the `CompileOptions` of the module. The module loads on that architecture only. Nothing changes for a caller that leaves it `false`, except that a `CompileOptions` struct literal without `..Default::default()` no longer compiles.

**Semantics.**
- The target is the device's exact architecture with an `a`. If NVRTC does not list that architecture, the compile is a `GpuError::Load` that names it (`sm_XYa`). There is no fallback to the generic target, an older architecture or PTX. There is no `a` variant below sm_90, so such a device gets the same error.
- The target string is part of the module cache key, so `sm_XY` and `sm_XYa` never share an entry.
- The fake backend accepts the option and `FakeModule::arch_specific()` returns it.

**Tests.** `cuda::nvrtc::tests::the_arch_specific_target_is_the_exact_architecture_or_nothing`, `an_architecture_nvrtc_does_not_list_is_an_error_naming_it`, `module_cache::tests::the_arch_specific_target_has_its_own_key`, `fake_streams::the_fake_module_records_the_arch_specific_option`; on a device `an_arch_specific_module_compiles_with_the_arch_specific_macro_defined` (a kernel reports whether the macro is defined, with and without the option).

## A failed recording is not a failed unit of work (2026-11-10)

**What.** Three changes to `SharedGraphCache` and the CUDA capture.
- A re-record whose capture fails (`GpuError::Capture`) after the body ran returns `Ok(Ran::Direct)` instead of the error; with the body not run, the unit runs directly. Any other error is still an error.
- A capture that fails to end returns an error that carries the first refused shadow call, then the end-of-capture error.
- A key whose first recording failed is recorded again at its next sighting, and is marked unrecordable after `MAX_FAILED_RECORDINGS` (3) consecutive failed recordings or re-records. `GraphStats` gains `failed_rerecords`, `failed_records` and `unrecordable_keys`.

**Why.** A recording runs the real launches on the lane first and captures on a shadow stream, so a capture that the driver invalidates (another thread's work in the same context can do it) comes after the work ran. The first-recording path already returned `Ran::Direct` for it; the re-record path sent the error to the caller with `?`, who then saw a failure for a unit of work that was done. The end-of-capture error ("the capture was invalidated") hid the call the driver had refused, which is the one that names the cause. And one such failure marked the key unrecordable for the life of the cache, with no count to read.

**How to use it.** Nothing to change. A caller that reads `GraphStats` sees the new fields (a struct literal of `GraphStats` needs `..Default::default()`). `failed_records`, `failed_rerecords` and `unrecordable_keys` are a shared cache's; the owned `GraphCache` leaves them at 0.

**Semantics.**
- A failed re-record replaces nothing: the instance keeps its old recording and goes back to the pool, so the key's next run finds the shape changed again and tries again.
- `Ran::Direct` after a failed recording or re-record means the body ran exactly once, as direct launches. A failure to instantiate the recorded graph (out of memory included) after the work ran is a failed recording too. An error of the body itself is returned as it is, never absorbed; so is any error that is not a `Capture`.
- A key has one count of *consecutive* failed recordings and re-records, saturated at 3 and cleared by a successful recording or re-record (never on the replay path). At `MAX_FAILED_RECORDINGS` the key is marked unrecordable; a failed re-record at the bound also drops the instance. After that no unit of the key pays a capture: a free instance whose shape changed is dropped and the unit runs directly, and a unit with no free instance runs directly. A free instance whose shape still matches keeps replaying.
- A failed first recording leaves no instance; the next sighting records (the key was seen).
- The counts live in a fixed table (a third sightings table, in the two spare bits of the tag's word): no lock, no allocation and no wider entry on the run path. A key whose probe of eight slots is taken by other keys' words is counted at the bound at once, so an overflow marks the key rather than letting keys erase each other's counts.
- A body that asks for the library stream is unrecordable at once (a property, not a failure); it counts in `unrecordable_keys`, not in `failed_records`.
- `failed_rerecords`, `failed_records` and `unrecordable_keys` are the shared cache's only.
- A capture that fails to end returns the first refused shadow call, then the end-of-capture error; an earlier error of another kind (a failed join of the real streams) is returned as it is.

**Tests.** `graph_cache::shared_tests`: `a_rerecord_that_fails_after_the_body_ran_is_a_direct_unit_and_the_next_run_records_again`, `a_rerecord_that_fails_before_the_body_ran_runs_the_unit_directly`, `a_capture_that_fails_once_runs_the_work_and_the_key_records_at_a_later_sighting`, `a_key_whose_recordings_keep_failing_becomes_unrecordable`, `a_capture_that_fails_before_the_body_ran_still_runs_the_unit_once`, `failed_recordings_are_counted_per_key`, `rerecords_that_keep_failing_mark_the_key_and_drop_its_instance`, `a_marked_keys_instance_replays_while_its_shape_matches_and_goes_when_it_changes`, `a_full_probe_counts_a_key_at_the_bound`, `a_recording_that_succeeds_clears_the_keys_count`, `failures_apart_do_not_add_up`, `threads_failing_one_key_together_lose_no_update`, `a_bodys_own_capture_error_is_returned_not_absorbed`; `cuda::graph::tests`: `a_failed_end_of_capture_names_the_first_refused_call`, `a_failed_end_of_capture_alone_is_reported_as_it_is`, `an_earlier_error_of_another_kind_is_returned_as_it_is`. The device stress tests in `tests/cuda_lane_graphs.rs` assert that no recording failed.

## A request that issues no frame shows its handle empty (2026-11-06)

**What.** A worker's view of an upstream handle after a request is productive only if the request issued frames: a push through the handle was routed, or the thread's satisfied-request counter moved across the request. A request that issued none marks the view unproductive, as a pull that finds nothing does. Before, a request kept the view the worker already had.

**Why.** Whether frames were issued is the evidence of productivity, for a request as for a pull (Java's worker checks whether its satisfied-request counter changed after the request). Keeping the prior view meant that a view could turn productive and never turn back for a worker that only requests, as one on the Staged path does: a handle whose polling key had once been pushed read productive for good, `should_idle` kept the worker in, and it yielded in a loop it never left. A lattice that had run work (a body-cost history, a body estimate of a few hundred nanoseconds from the polls) lost its workers to that loop one at a time, until every core was at 100 % running a few thousand cheap frames a second.

**How to use it.** Nothing to change. A source that issues frames only on some requests (a polled key at its pacing) makes its handle productive for the requests that issue them, and a worker that finds only such sources parks between them.

**Semantics.**
- A request that issued a frame (a routed push through the handle, or a moved satisfied-request counter) shows the handle productive; one that issued none shows it unproductive, whatever the view was.
- A pull is as before: frames found show productive, none shows unproductive, a pull that stopped at a frame or could not be made changes nothing.
- A handle never serviced by a worker is still productive in that worker's view.

**Tests.** `a_request_that_issues_no_frame_shows_an_empty_source`, `a_worker_on_the_staged_path_stops_entering_a_source_that_issues_nothing` (a worker with a body-cost history on the Staged path over a source that issues one key and then nothing: it entered the handle at every cycle before); the acquisition, last-push and push-only-source tests state the rule.

## A pull serves no request: `LaneSource` and the ingest queue (2026-11-05)

**What.** Two more sources pushed from the tail of a `pull`. Neither does now.
- `LaneSource::pull` ended by serving the requests that arrived while it held the source's claim (`drain_requests`). Serving drains the lane's retirements, runs its waiting items and admits new ones (the lane's work), and pushes the ready frames within the banked demand. A frame the pulling worker runs inline can request the lane, and so can another thread, while the pull holds the claim.
- The ingest queue (`QueueSource`, behind `QueueIngestSink`) ended every pull with `after_release`: the waiting `clear` and the owner's hook, then `drain_requests`, which pushes the queued frames to the receiver within the banked demand. It was reached when a request raced a pull outside the lattice's serialization, or came from the pull's own consumer.

**Why.** A worker that has entered from a pull must not push: only `request` and a push keep the order of frames, and a worker stops its pull before an ordered frame. The lane's serving is also long work (items run there), and nothing long may go out through a `pull`.

**How to use it.** Nothing to change for a lattice. A caller that drives these sources by hand and relied on a pull to serve a request it made from inside a consumer (or from another thread while the pull held the source) finds it served by its next `request` of the source. `request` returns nothing, so a caller cannot tell that one was refused; `LatticeSource::request` documents this.

**Semantics.**
- The tail of a `LaneSource` pull does nothing more than record its metric. The tail of a queue pull is the lifecycle work only: the waiting `clear` and the owner's drain hook (`drain_finished`). Both leave the wakeup set and the demand banked.
- **No request is lost, and it waits for the lattice's next request of the source.** A refused `request` banks its demand first and then sets the wakeup, and the wakeup is cleared only by the swap in `drain_requests`, which a `request` runs. So it stays set until the next `request` of that source, which then serves everything banked, whatever its own size. That next request comes from the lattice when a worker's whole cycle processed nothing, its cache included (the Direct path requests only then); the upstream queue holds back only the last empty handle of a pull for the request that follows. A visit after a pull that found frames is usually a pull of the next handle, not a request, so under steady load a refused request can wait for as long as the workers keep finding frames to pull; the frames the source already holds are handed out by those pulls meanwhile. No push was added to a pull to shorten that wait.
- `clear` (a producer-side call, not a worker's pull) still serves the requests refused while it held the queue. The discard of the queue (`discard_queued`, run by a kill and, through the owner's `drain_finished`, from the tail of a pull while a kill is under way) serves none: it pushed from the pull's tail in that window, and Java's `discardQueued` never served requests. The kill completes the downstream right after, so a request left pending by it is not lost.

**Work from outside.** Only the lattice's workers call `request` and `pull`. Work that comes from outside (a submitter, a completion poller, another runtime) is offered into a queue the source owns and the outside thread returns; it never calls `request` or `pull` to get its work admitted, since a call made while a worker's `pull` holds the source banks its demand and waits for the lattice's next `request` of that source. The queues already exist: a lane's intake (`LaneIntakes::deliver`, an MPSC per lane and an MPMC per group), the ingest queue (`QueueIngestSink::offer`), the registrations of `Completions`, the submissions of `AsyncIo`, the moves of `Moves`. Nothing was added to them and no wakeup, retry or pending-request machinery was added. `LatticeSource` states the rule, and the lane source and its intake say how the lane takes outside work (a worker admits it at its next `request`; a pull hands out what is ready and serves nothing). The calls from outside that the audit found in this repository are all tests, benchmarks and by-hand drivers standing in for a worker: none in a production path. Tests: `an_outside_delivery_while_a_pull_holds_the_lane_is_run_by_a_workers_next_request` (an outside thread delivers while a pull holds the lane; a thousand pulls never admit it; the next worker `request` runs it; nobody outside banked demand) and, on a real lattice, `work_offered_from_outside_runs_while_two_or_more_workers_are_busy_with_nothing_requesting_it`.

**Java correspondence.** Java's `QueueIngestSink.Delegate.hookOnPull` called `drainRequests()` in its `finally`, the same place. It no longer does, in a small Java change stacked on the Java counterpart of the upstream queue change. Java has no `LaneSource`.

**Tests (each failed on the code before, and passes now).** `euhedral-graph/tests/lane_source.rs`: `a_request_made_by_the_consumer_of_a_pull_is_served_by_the_next_request_and_the_pull_pushes_nothing` (a frame the pulling worker runs requests the lane: before, the receiver got item 3's frame before the pull returned and the item ran in the pull; now neither, and the next `request` runs the item and pushes the frame). `euhedral-core/src/ingest/queue/tests.rs`: `a_request_inside_a_pull_consumer_is_delivered_by_the_next_request_and_the_pull_pushes_nothing` and `a_request_while_a_pull_holds_the_queue_is_delivered_by_the_next_request_not_by_the_pull` (the same with a request from another thread) and `a_discard_from_the_tail_of_a_pull_during_a_kill_serves_no_request` (the kill window). Each asserts the receiver saw nothing when the pull returned, then that the next request delivers.

## A pull that finds nothing holds the handle for the request that follows (2026-11-05)

**What.** `UpstreamQueue::pull` holds back a handle whose pull found no frames (and did not stop at one), so the next `request` services that same handle first. Until now only a handle whose pull stopped at a frame was held back.

**Why.** A demand under `pull_bucket_target` (2048) is one bucket, so a pull and a request each service one handle. A Direct worker that finds nothing runs one pull and then one request, so the rotation moved two handles per cycle. With an even number of handles the pulls always landed on one half of them and the requests on the other: the half that was only ever requested never read as empty, so its productivity stayed at its initial value for ever and `productive_handle_count()` never reached 0; and the half that was only ever pulled was never requested, so a source that does its work in `request` was never reached. An idle lattice with an even number of idle sources kept its first-ranked worker out of the unproductive park: one CPU with 6 handles and nothing to do, against 0.32 with 5.

**How to use it.** Nothing to change. It is how the queue now reads its own rotation: every handle gets both a pull and a request, one handle per cycle, whatever the number of handles.

**Semantics.**
- A pull that ends having found 0 frames and without a stop holds its handle in `pending_request`; the request that follows takes it first, and returns it to the queue behind the others. The rotation therefore advances by one handle per pull-and-request cycle. The same holds when the pull could not be made at all (a closed or draining handle): its request does nothing either.
- A handle that found nothing never displaces one that stopped at a frame: the frame still gets its request first.
- A handle held for finding nothing goes back to the queue when the next pull comes before any request, so pulls reach it again; a complete one is dropped then. A handle held for a stop stays held until a request, as before.
- A pull that found frames holds nothing; a lattice with work behaves as before. Productivity is unchanged: a pull that found nothing marks the handle unproductive, and the request after it is no evidence to the contrary.
- Java's `UpstreamQueue` has the same rotation and gets the same change. Java leaves the held handle in the queue as a hint and clears the hint at the start of a pull that is not holding a stop; here the entry itself is released at that point, so the request services the same handles in both.

**Sources whose key frame leaves only by `request`.** The sources of the change below this one (`Completions`, `AsyncIo`, `Moves`, the lake's idle watch) push their key frame from `request` alone: a `pull` pushes nothing. Before this change an idle or loaded lattice reached only half of an even number of handles with a `request`, so such a key was not pushed for as long as the load lasted: `offers_racing_an_idle_detach_land_in_exactly_one_set` (the lake's idle watch) timed out waiting for the set to detach, and a timer was not seen (`timer_latency`, run by hand). With this change every handle gets a request, and that test is no longer ignored.

**Tests.** `flow_control::upstream_queue::tests`: five fail on the code before: `every_idle_handle_is_pulled_and_requested_whatever_their_number`, `idle_handles_are_serviced_evenly_by_pulls_and_requests`, `a_lattice_of_idle_handles_reads_as_unproductive_whatever_their_number` (1000 cycles, or 600 for the even split, of `pull(64)` then `request(64)` over 1, 2, 3, 4, 5, 6 and 8 idle handles: each is pulled and requested, and the productive count reaches 0), `a_pull_that_found_nothing_holds_the_handle_for_the_request_that_follows` and `control_plane::fragment::tests::a_worker_over_idle_handles_reaches_the_unproductive_park_whatever_their_number` (a worker's real cycles over 1 to 8 idle handles reach a productive count of 0 within twice as many cycles as handles). The others are guards that pass before and after: `a_pull_that_found_frames_does_not_hold_the_handle`, `a_handle_that_found_nothing_is_pulled_again_when_no_request_comes`, `a_handle_that_found_nothing_does_not_displace_one_that_stopped`, `a_hint_to_an_empty_handle_is_gone_when_a_later_pull_finds_frames` (a pull of A finds nothing, a pull of B finds frames, the request goes to the queue's front as in Java).

## `request` and `pull` do no heavy or high-frequency work (2026-11-05)

**What.** Five places did heavy or high-frequency work inside a source's `request` or `pull`. Four of them no longer do:
- `Completions` queried every registered operation on each call (a `Ready`'s `is_ready`, a `Pending`'s `poll`, markers, retirement cells, timers) and called the continuations that build frames.
- `AsyncIo` asked the engine for finished operations (reading the rings' completion queues, flushing the kernel's backlog with a system call, resubmitting short pieces) and called each operation's continuation.
- `Moves` (`euhedral-memory`) called `Mover::pump` on every `pull`: it asked every in-flight copy whether it retired, started second hops, freed slots and scanned every resident for one to bring home.
- `IdleWatch` (the lake's idle watch) detached the set of sinks (the attach lock, completing each sink) from the poll that found the lake idle.

The fifth, `GiveBacks`, stays as it is: it pops one order and builds its frame, and the handler already runs as a frame.

Now the work is a frame's. Each of these sources owns one reusable **key frame** and pushes it from `request` when work is due: `Completions` while operations wait, `AsyncIo` while operations are in flight, `Moves` when `Mover::pump_due`, `IdleWatch` once the lake has been idle for the idle time. A worker executes the frame (so its cost is measured as any frame's is), and the frame's `recycle` sends it home. `request` and `pull` hand out what is ready: they pass on the continuations the key frame found, within the demand, and ask nothing of the operations. (`pull` no longer finds anything on its own for the same reason: a poll at every pull is the high-frequency work the rule keeps out of it.)

**The rule.** `request` and `pull` run at every visit of a worker, so they do no heavy or high-frequency work. A small continuation may run there: O(1) bookkeeping, handing out a result that is ready. What moved, and why, in those terms:
- `Completions`: a query of every registered operation, with the application's code, at every visit: high-frequency.
- `AsyncIo`: a system call (`io_uring_enter`), a lock and the application's continuations at every visit: heavy and high-frequency.
- `Moves`: a device query per copy in flight, a scan of every resident and copy submissions at every pull: heavy.
- `IdleWatch`: the look (two atomic loads) stays; the detach is a lock plus completing every sink: heavy.
- `GiveBacks` stays: a pop and a frame, O(1).

**Why.** The workers can only measure how long work takes if the frame comes back through their executor; that is how they learn the shape of the workload, size their batches, and decide to idle or to take part. Heavy work, or work that recurs at the rate of the visits, done in a source's `request` or `pull` is invisible to them.

**Java correspondence.** Java's `GpuCompletions`, `AsyncReads` and `InferenceLake`'s idle watch do their work in the delegate's `hookOnPull` and `hookOnRequest`. This is a deliberate departure from them: the rule above supersedes. `Moves` and `GiveBacks` have no Java original.

**How to use it.**
- New in `euhedral-core`: `generics::KeySlot<K>`, the key's home. One atomic reference: `take` (a swap with `Acquire` alone: null means the key is away; there is no flag to read first), `home` (a swap with `AcqRel`; a second key homed by a bug displaces the one found there, which is dropped, and a debug build fails) and `home_replacement` (one compare-exchange from null, for the replacement of a key dropped unrun: a refused replacement is made inert and dropped, so a chain of replacements ends at once). A source that needs a key frame holds one `KeySlot<K>`.
- A caller that drives a source by hand (tests, or any code outside a lattice) calls `Completions::reap` or `AsyncIo::reap` before it pulls. They do what the key frame does. **Breaking:** `Completions::pull` and `AsyncIo::pull` find nothing on their own; they hand out what a reap queued. `Mover::pump` is unchanged (public, any thread).
- `Mover::pump_due()`: whether a move is in flight, or a slot freed in any pool since the last pump.

**Semantics.**
- **At most one key frame per source is out.** The source pushes it only while it is home. A `request` that finds it away does nothing more than the swap that finds the slot empty. The frame is unordered and routed by a new hash for each push, so it may run on any worker.
- **No `push` is reachable from `pull`, and a key never leaves through a pull.** A worker that has entered from a pull must not push: a `request` pushes a key, and a `pull` neither pushes anything nor hands the key to its `consumer`. A frame handed to a pull's `consumer` is run by the pulling worker through its executor while the source's handle is held, so nothing else could take ready work from that source until the frame is done, and the work behind each of the four keys is long, taken at its worst case: the `Completions` poll (every registration, and the application's `Pending::poll` code), the `AsyncIo` reap (a system call, the operation table's lock, the application's continuations), the `Moves` pump (a device query per copy, second-hop submissions, a scan of every resident) and the `IdleWatch` detach (the attach lock, completing every sink). So the four go out through `request`'s push alone, are unordered (the work can run on any core, so no order is needed) and are routed by a new hash for each push. That includes what a pull leaves behind: when a reap runs on one worker while another is in a pull, the requests banked meanwhile are served by the next `request`, or handed out by the next `pull`, and not by the pull that held the hand-out when it lets go (`Completions` and `AsyncIo` used to push from there). A key out is never out twice: the slot's take is a swap.
- **A key that leaves only through `request` needs a `request` to reach every handle.** An idle lattice can phase-lock so that a `request` never reaches half of an even number of handles (each `UpstreamQueue` pull and request services one handle, and an idle Direct cycle is one empty pull and then one request); the key of such a handle is then not pushed for as long as the load lasts (the lake's idle set never detaches, a timer is not seen). The fix is in the upstream queue, in the last change of this stack; until it lands the lake test `offers_racing_an_idle_detach_land_in_exactly_one_set` is ignored, and the `timer_latency` probe (ignored, run by hand) shows the stall under load.
- **A key that polls is paced, by what it waits for.** A key pushed at every visit while nothing ends reads as a productive handle and counts as work the worker ran, so the worker never parks (a `Completions` with one registration that never completes used a whole core). So a visit pushes the key only when there is something to look at:
  - **Something new:** a registration, a submission, a move started, or a bell that rang. The source keeps a counter of these; the key records it before it polls, and a poll that found nothing backs off only if the counter did not move meanwhile, so a registration that races a poll is never lost to the back-off.
  - **A deadline:** a `Completions::at` timer is not polled before its deadline. The poll records the earliest deadline of the timers waiting (a registration lowers it); a visit is due when the clock has reached it. One clock read per visit while a timer waits.
  - **A bell:** `Completions::after_retired` claims the `RetireCell` for the source, and the lane's callback adds one to the source's event counter after it fills the cell (`RetireCell::arrive`: one atomic exchange of the status, then one atomic add if the cell was claimed). The claim installs the bell and then does one read-modify-write on the status, and `arrive` is a read-modify-write too: the two are totally ordered on the status, so either the callback sees the bell and rings it or the claim sees the status, and the registration that follows the claim makes the key look. (A store followed by a load of the bell lets both sides read the old value, and the wake-up is lost; a loom model, `lanes::loom_tests`, pins it.). A wait with a bell is not polled at all until it rings. A cell another source claimed first is polled blind.
  - **A blind poll** (a marker, a `Ready`, a `Wake`, a `Pending`, `AsyncIo`'s ring, a copy in flight): after an empty poll the next is not due for a window of **time**, 16 us doubling to 100 us (`KeyPacing`), so the added latency is bounded by 100 us whatever the load. (A count of visits, which an earlier version used, made a wait late by up to its own duration: a visit's interval varies by two orders of magnitude.) A find ends the window.
  - `Moves`: a freed slot is a signal and is never backed off; a move's copy is polled blind.
- **A query or continuation that panics loses its entry, not the source.** The key's `execute` catches it: a `Completions` entry is finished without running (or dropped), an `AsyncIo` operation is lost; both are counted (`Completions::panicked`, `AsyncIo::panicked`) and the entries behind go on. For `AsyncIo` the panic is caught where the operation has already left the engine (`conclude`), and its frame is one that does nothing, so nothing unwinds through the engine.
- **A resident that could not be brought home is retried.** `Mover::pump` leaves a pump due (paced) when a spilled resident's home has room but the resident was busy (inside `Mover::with`) or its move could not start.
- **Pushed only when there is work.** The check is an O(1) counter (`Completions`: registrations not yet found completed; `AsyncIo`: operations submitted and not yet reaped; `Mover::pump_due`; the lake's idle test, two atomic loads). A source with nothing to look at pushes nothing, so an idle source costs a worker no frame.
- **Order and demand are unchanged.** The frames a reap finds go into one single-producer, single-consumer queue in the order found and out through `request`/`pull` with `stop` and the banked demand as before (a `Completions` holds back the first frame a pull's `stop` matches, as before). The worker that ran the key frame hands out within the demand already banked when it has found something.
- **A completed `Completions` pushes no key frame, and its `request` and `pull` cancel nothing.** What was registered behind `complete`'s marker is cancelled by a registration's own sweep, by `reap`, or by the last drop, as before; none of them is `request` or `pull`.
- **A key frame dropped without having run** (a frame the lattice discarded) is replaced by a new one, at home, so the work cannot be stranded. A frame that finds its source gone does nothing.
- **A detach frame that finds the lake busy again** leaves the set alone and goes home; the watch pushes it again at the next idle time.
- **Allocation:** none added per frame. The key and the queues' chunks are made once (the chunks are pooled).

**Tests.** A test per moved site detects work in `request`/`pull` without timing, with a receiver that keeps what the source pushes (the test runs it as a worker would) and a counter of the queries made, or a mark that the work itself reads to see whether it runs inside a frame: `euhedral-memory/tests/tiers.rs` (`a_request_or_pull_of_the_moves_source_drives_no_move_and_a_frame_does`, `a_source_with_nothing_in_flight_pushes_no_pump_frame`, `a_freed_slot_asks_for_one_pump_to_bring_a_spilled_resident_home`), `euhedral-io/tests/key_frame.rs`, `euhedral-graph/tests/lake.rs` (`an_idle_watch_detaches_in_a_frame_and_not_in_a_request`, `a_detach_frame_that_finds_the_lake_busy_again_keeps_the_set_and_goes_home`), `completions::tests` (names start `request_and_pull_query_nothing`, `the_poll_frame`), and `euhedral-memory/tests/planner.rs` (`a_give_back_order_runs_its_handler_only_when_its_frame_executes`) for the site that stayed. `KeySlot` has its own tests (`generics::key_slot::tests`), including eight threads racing for the key. A pull pushes nothing and hands no key out, a request pushes it, and a key out is never out twice, in each source: `the_poll_frame_is_pushed_by_a_request_never_by_a_pull_and_a_key_out_is_never_out_twice` (`Completions`), `a_pull_pushes_and_hands_out_no_key_a_request_pushes_it_and_a_key_out_is_never_out_twice` (`AsyncIo` in `key_frame.rs`, `Moves` in `tiers.rs`) and the first idle-watch test of `euhedral-graph/tests/lake.rs`. A reap that runs while a pull holds the hand-out leaves the pushing to a request: `a_poll_frame_that_runs_while_a_pull_holds_the_hand_out_leaves_the_pushing_to_a_request` (`Completions`) and `a_reap_that_runs_while_a_pull_holds_the_hand_out_leaves_the_pushing_to_a_request` (`AsyncIo`). A replacement of a dropped key never starts a chain: `a_stray_key_that_is_dropped_does_not_start_a_chain_of_replacements`.

## The benchmark times one push in 64, not one frame in 64 (2026-11-05)

**What.** The benchmark's latency sampling is decided by the source, per push: each source counts its pushes and stamps the 1st, 65th, 129th and so on. It was decided by the frame: one frame in 64 was made as a sampled frame and stamped every time it was pushed.

**Why.** A pooled source pushes the frames that came back last, not the ones it made first, so which frames run is up to the pools and the scheduling, and a frame's identity says nothing of how often it runs. With a few workers a pool can hold the sampled frame at the bottom of its stack while the others circulate, or a source can make fewer than 65 frames in a run, and an iteration then times nothing: its quantiles are `None`, and `a_fork_with_pooled_frames_completes_and_records_latency` failed on that (once in CI; and once in five runs with the workers limited to 2 CPUs, which timed none in 39 invocations). Counting pushes makes the rate the same whichever frames run, and makes an iteration that completes `tasks` frames time about `tasks / 64` of them.

**Semantics.** Unchanged for the reports: one frame in 64 handed out is stamped and timed from the hand-out to a worker starting it. A push that is not timed clears its frame's stamp, so a frame that never ran (a killed one) leaves nothing for its next push. Frames of both kinds of source now hold the recorders, as the sampled ones alone did.

**Tests.** `no_op::tests` (`a_pooled_source_times_one_push_in_64_whichever_frames_circulate`, `a_returning_source_times_one_push_in_64`, `a_source_without_recorders_times_nothing`): a source whose two frames both finish and then run one frame at a time times exactly pushes 0, 64, 128, ... (the pooled source timed 1 of 11 before). The smoke test of pooled frames asserts that the measured iteration timed some.

## A quantum that touched no lane concludes only in its own last frame (2026-11-05)

**What.** The conclude rule for a quantum that touched no lane (the entry below) names where it concludes: in its own last frame, or in one pooled frame.
- **In its own last frame**: the call that drops the quantum's last live count is the end of one of its frames (a stage, a host completion, an external edge's marker, a retry, or the frame that abandons its stages) and nothing else holds the quantum. The `retired` hooks, `retire` and the return of the run to the pool happen there.
- **In one pooled `Retire` frame**: the last hold goes anywhere else. That is a dropped `QuantumRef`, a later quantum's stage releasing its pin, a gate failed from outside the quantum, the arrival of an external edge, or a drop inside another quantum's `retire`. The frame is offered at that drop and `retire` runs on the thread that takes it.
- **A home lane that cannot arm a retirement** (`DeviceQueue::control()` is `None`): a quantum whose only unsubmitted hooks are of stages that name a lane touched no lane either, since a hook given such a lane has nothing to enqueue. It follows the same rule and costs the frames of its stages.
- A quantum that touched a lane keeps its boundary, and so does one whose lane-naming hooks ran on a home lane that arms retirements (a refused arming still falls back to the pooled frame).

**Java correspondence.** Java concludes every quantum through the retirement frame, which is a frame whoever dropped the last hold. The pooled frame for a foreign last drop is that structure; only the quantum's own last frame skips it, because there the frame already exists.

**Why.** The entry below concluded on whichever thread dropped the last hold. A `retire` that panicked there unwound through the dropping thread: when that was a later quantum's stage releasing its pin, the later quantum never finished (its live count was never dropped), and it was stranded. A quantum whose state holds the `QuantumRef` of an earlier quantum, in a chain, concluded one nested call per link, so the stack grew with the length of the chain. Both are gone: `retire` never runs inside the call that drops a hold.

**Contract** (module documentation, `StageGraph`, `StageGraph::new`, `Stage::retired`, `QuantumRef`, README and GLOSSARY; pinned by tests with no tolerance):
- `retire` and the `retired` hooks of a quantum that touched no lane run in the quantum's own last frame, or in the one pooled frame offered by the drop of its last hold. They do not run inside a `QuantumRef` drop, a pin release, a gate failure or an edge's arrival.
- `retire` never runs inside the call that drops a hold, except where the sink refuses the pooled frame (it is closing, or full): the frame then ends in place on the offering thread, and a panic of `retire` there is contained (the quantum has concluded; the payload is dropped). The same holds for a stage's own frame that a refusing sink hands back (an offer, a gate released into a refusing sink). Java's `conclude` catches a throwing `retire` and records it on the quantum; here the outcome is `retire`'s argument, so a panic is rethrown to the executor from a frame of the quantum, and contained where a refused frame ends in place. A frame that a `Completions` source cancels ends in place only after the source completed (shutdown).
- Retirements armed by such a quantum: 0. Frames: one per stage frame run, plus one per host completion, plus one pooled frame when the last hold goes elsewhere.
- Frames are pooled; the pooled frame allocates nothing after warm-up.

**Tests.** `stage_graph::tests` (names start `a_quantum_that_used_no_lane` and `a_killed_quantum_that_used_no_lane`, which the Miri shard selects): a quantum whose `retire` panics after a later quantum's stage released its pin concludes in a pooled frame and the later quantum retires (before: the later quantum was stranded); a chain of 100000 quanta, each holding the reference of the one before in its state, retires one pooled frame per quantum on a thread with a 256 KiB stack (before: stack overflow); a dropped last reference and a gate failed from outside each conclude in exactly one pooled frame; a killed quantum whose unsubmitted stages name a lane, on a query-only home lane, costs exactly the frame of its root (before: two). The panic scenario again with a sink that refuses the pooled frame: `retire` runs in place inside the later quantum's frame, the panic is contained, and the later quantum retires (before: stranded, `live() == 1`); a gate released into a refusing sink, for an ordered and an unordered stage, returns to the releaser with `retire` having panicked (before: the panic unwound into the releaser). The chain test asserts the order: the last quantum started retires first.

## A quantum that touched no lane concludes in its last frame (2026-11-05)

**What.** A quantum whose stages name no device lane runs to its end in the frames of its stages. The conclude rule, per quantum:
- A quantum **touches a lane** when one of its stages submitted a marker, a marker was recorded for it (an external edge brought one, or a later quantum's stage that used it submitted one), or the `Stage::abandoned` hook of a stage that names a lane (`StageSpec::lanes` not empty) ran.
- A quantum that touches a lane keeps its boundary exactly as before: the lanes it used join its home lane and one retirement is armed there (or one completion per lane on a query-only pool), and it concludes in the frame that retirement or completion emits.
- A quantum that touches none arms no retirement. It concludes (runs the `retired` hooks, calls `retire`, returns its run to the pool) in the call that drops its last live count: the frame that ends its last stage, the frame of its last host completion, or the frame that abandons its stages (a kill, a failed stage). When a `QuantumRef` or a later quantum's stage still holds it, it concludes in the call that drops the last hold, on that thread. The frames of such a quantum are its stages' and its completions' frames.

**Java correspondence.** Java arms `home.notifyRetired` for every quantum (its `usedLanes` starts with the home lane) and concludes through the retirement frame. Java's `StageFrame.host()` names a stage that submits nothing to a lane and records no marker; `StageSpec::lanes` empty is that declaration here, and a quantum of such stages alone has no device work to retire. A quantum that touches a lane follows Java as before.

**Why.** `abandon_unsubmitted` counted every stage that did not submit as a hook that ran, even the default no-op `abandoned`, so `arm_boundary` armed a retirement on the home lane (a host callback on the lane, a registration and two frames) for each killed or failed quantum of host-only stages, and every quantum of such a graph ended in a separate retirement frame. A graph of host stages needed a query-only home pool to avoid it.

**Contract** (stated on `Stage::abandoned`, `StageSpec::lanes`, `StageGraph` and in the module documentation; pinned by tests with no tolerance):
- The hook of a stage that names no lane runs at the same place with the same arguments as before (once, in stage order, with the home lane). A retirement covers the hooks of stages that name a lane.
- Retirements armed by a quantum that touched no lane: 0, for a run, a kill and an abandon, on a lane that arms retirements and on a query-only lane. Frames: one per stage frame run, plus one per host completion.
- `retire` and the `retired` hooks of such a quantum run on the thread that drops its last count or hold. (The entry above refines this: a last hold that goes outside the quantum's own frames takes one pooled frame.)

**Migration.** A stage that names no lane and enqueues work on the home lane from `abandoned` names that lane in `StageSpec::lanes`.

**Tests.** `stage_graph::tests` (names start `a_quantum_that_used_no_lane`, `a_killed_quantum_that_used_no_lane`, which the Miri shard selects): a chain of host stages concludes in its last stage's frame (3 stages, 3 frames); a host completion's frame concludes it; a kill and a failed stage conclude in the abandoning frame (1 frame, hooks in stage order, no arming attempted even with the lane set to refuse one); 30 quanta of run, kill and abandon each cost the frames of their stages and arm 0 retirements; the last dropped reference concludes it at the drop; a quantum covered by a later quantum's marker keeps its retirement; a quantum with a stage that names a lane keeps its retirement. Each on a lane that arms retirements and on a query-only lane. `tests/stage_graph_lane_less_alloc.rs`: 3000 quanta of run, kill and abandon allocate 0 after warm-up and cost exactly their stages' frames.

## A stage holds itself at its gate from inside `run` (2026-11-04)

**What.** A stage that finds, while it runs, that the state it needs is not ready takes its gate with `StageCx::hold()` and answers `Err(StageError::Held)`. Whoever makes the state ready releases the `Gate`; the stage then runs again, once, with nothing retried and nothing allocated. Until now only `Stage::pass_gate` (Java `StageFrame.passGate`), consulted before the first run, could hold a stage, so a wait found only by running could be answered by `StageError::Retry` alone, which re-places the stage and registers a wake-up for every attempt.
- `StageCx::hold(&self) -> Gate`: takes the stage's gate in `run`. Once per run (a second call panics, which fails the quantum).
- `StageError::Held` (**breaking** for an exhaustive `match` on `StageError`): the answer that goes with a gate taken in `run`. It is not a failure.

**Java correspondence.** Java has the gate only before the stage runs (`passGate` / `releaseGate`, `publishGated` / `releaseGated`) and no retry at all: a stage there cannot hold from inside `submit`. The release, the live count the gate holds, `publishOrRun` for a sink that no longer takes frames and the failure of a gate that throws or is dropped are the existing gate's, and a gate taken in `run` is the same object: `Gate::release`, `Gate::fail` and its drop. The one addition is what the end of a run does when the gate was taken inside it, which Java's gate has no counterpart for.

**Contract** (stated on `Stage::run`; each point is pinned by a test with no tolerance):
- **Who may release.** The holder of the `Gate`, once, from any thread that may publish frames, the thread running the stage included.
- **Exactly once after a release.** Each release publishes the stage once and `run` is called once more, on a new frame, with a new `StageCx`; `pass_gate` is not asked again; the second run may hold again. The answer `Held` submits nothing, satisfies no edge and keeps the stage's live count, so the quantum cannot retire while a gate is out.
- **A release before `run` returns** (the releaser races the end of the run, or is the running thread itself) does not publish the stage beside its running `run`: the stage is published when `run` returns, and the next run starts after it ended and sees everything the releaser wrote before releasing. Of the end of the run and the release, the second to arrive acts: one exchange on the stage's gate state (`GATE_RUNNING` to `GATE_HELD` by the run's end, to `GATE_RELEASED` or `GATE_FAILED` by the spender), release on the way in and acquire on the way out, with no loop and no lock.
- **Kill and stop.** A killed or failed quantum stays live until the gate is spent. A release then publishes the stage, which ends without running (the frame carries the kill switch); the stage is abandoned exactly once, at the quantum's boundary, and its `retired` hook runs with `committed` false. A holder that learns of the kill may release, fail or drop the gate: all three are harmless, and with the kill switch set each ends the quantum as `Killed`, unless the quantum had failed already (the first cause stands; `fail_gate` notes the kill before the failure, so a `fail` or a drop after a kill no longer reports `Failed`; this holds for a gate taken in `pass_gate` too).
- **`Gate::fail` and a dropped gate** fail the quantum with the given error (`Fatal` for a drop) and drop the stage's count once, whether before `run` returns (then at its return) or after; the stage does not run again. `Retry` and `Held` are no failures, so `Gate::fail` given either fails the quantum with `Fatal`.
- **A stage that breaks the contract** (`Held` with no gate taken; a gate taken and `Ok` or `Retry` answered, or a panic in `run` after it; a second `hold` in a run) fails the quantum with `Fatal` (a stage's own error stands as the cause), is not run again, and the gate it took stays valid: it keeps the count until its holder spends it, which is harmless. A stage that answered `Ok` after taking a gate did submit: its marker joins the quantum's boundary and its host completion keeps the quantum live until it is ready, as for any stage whose quantum stopped meanwhile.
- **Retry untouched.** `Held` registers nothing with the completions, and `RetryCounts` do not move.

**Why.** A dependent finds, in `run`, that a result it needs is not stored yet; that wait is host-side readiness, not device progress, so it should be a gate (no polling, nothing registered) and not a retry, which the marker ring's full-ring case alone should answer.

**Migration.** A `match` on `StageError` without a wildcard adds `Held`. `StageCx` gained private fields (nothing outside the crate builds one).

**Tests.** `stage_graph::tests` (the names start `a_gate_taken_in_run`, which the Miri shard of the gate tests selects): a held stage is released from another thread, runs exactly once more and answers no retry (`RetryCounts` zero, nothing registered with the completions); a release before `run` returns, on the running thread and on a thread it joins (the sink holds nothing until `run` returns); a hold taken again by the run a release gave; fail and drop, before the return and after; a kill while held; the stage that kills its own quantum and holds; a drop after a kill; every way to break the contract; a panic after the gate was released; a sink that refuses the released stage (an unordered stage runs where it was found, an ordered one fails the quantum); four holders released from four threads at once; a release racing the end of the run on a thread of its own, 300 rounds. Loom models of the exchange (`loom_the_second_of_a_runs_end_and_its_gates_release_publishes_the_stage_and_sees_both_writes`, `..._failure_drops_the_count_once_and_sees_the_cause` (the failer writes the cause before it spends the gate), `loom_a_gate_stored_in_run_and_handed_to_another_thread_is_spent_by_exactly_one_party` (the Relaxed store, then a hand-over), `loom_a_gate_spent_twice_while_its_run_ends_acts_once`). A gate is spent with one `swap`. `tests/stage_graph_hold_alloc.rs` counts every allocation of the process over 500 quanta that each hold a stage once, released by the driver, by the stage before it returns, and by a thread of its own: 0 allocations, two runs per quantum, `RetryCounts` zero.

## A retried stage allocates nothing when it runs again (2026-11-04)

**What.** A stage that answers `StageError::Retry` no longer allocates when it runs again. Its wake-up (the lanes' completed counts at the retry and the backstop's deadline) used to be made anew by every retry: a `Vec` and a `Box`. It is now one record per stage of a run, made with the run, prepared again by each retry, and registered with `Completions` as a clone of its `Arc` (the crate-internal `Completions::after_wake`, as `after_retired` registers a clone of a `RetireCell`). The pooled run grows to its peak in warm-up, as before, and nothing after it.

**Semantics unchanged.** A retried stage runs again when any lane of the pool completed more work than at the retry, or after `GraphRuntime::retry_backstop`. `RetryCounts` count the same: `retries` once per `Retry` answered, and each wake-up once, in `progress` or in `backstops` (progress first, when both hold). A kill or a stop while the stage waits ends it as before.

**Why.** Retry is what a stage answers when the marker ring is full; a dependent saw about a thousand retries a minute on one ordered lane, each allocating twice.

**Tests.** `tests/stage_graph_retry_alloc.rs` counts every allocation of the process over 500 quanta of 3 retries each, once with every wake-up by a lane's progress and once with every wake-up by the backstop, and asserts 0 allocations and exact `RetryCounts` (it failed first with 2 allocations per retry). `completions::tests::a_kept_wake_is_emitted_when_it_holds_and_can_be_registered_again`.

## Stage gates, abandoned behind the join, and the lane's raw stream (2026-11-04)

**What.** Three more of Java's `StageFrame`/`GpuStream` behaviours, each drift from Java fixed.
- **Stage gates** (`StageFrame.passGate` / `releaseGate`, `StageGraph.publishGated` / `releaseGated`). `Stage::pass_gate(&self, &Q, GateRef) -> bool` (default `true`) is called when a stage's last incoming edge arrives (a root's too), before it is published. `false` holds the stage, with its live count kept; the stage takes a `Gate` with `GateRef::hold(self)` (which consumes the `GateRef`, so a stage cannot take two gates: the type enforces "released at most once"), and something later calls `Gate::release()` once, from any thread that may publish frames (a frame's `do_finally`, a `Completions` continuation). That publishes the stage; a lake that no longer takes frames has an unordered stage run right there (Java `publishOrRun`), so the held count is always dropped. An *ordered* stage cannot run beside its sink (its frames must run in published order, one at a time on their lane, which only the sink enforces), so a refused ordered stage ends in place and fails the quantum. A held stage keeps the quantum live. `Gate::fail(error)` fails the quantum and drops the count; a panicking `pass_gate` fails it (and drops the count unless a gate was taken, whose holder owns it); a stage that answers `false` without taking a gate, or drops the gate it took, fails the quantum instead of hanging it. This is how a stage waits for host-side readiness without polling: the work that makes it ready releases the gate, so no stream ever waits for the host and nothing retries.
- **`abandoned` runs where Java runs it** (`abandonUnsubmitted(home)` at `quiesce`, before `home.mark(joined)` and `sweepExternals()`). `Stage::abandoned(&self, &Q, home: &L)` runs at the quantum's quiesce, after its lanes joined the home lane (with lanes that have control) and *before* later quanta waiting on its stages are released, so a later stage that gates on what a hook releases finds it released. The home lane is passed in, and the retirement is armed on it after the hooks (also for a quantum that used no lane but ran a hook), so what a hook submits to home is covered before `retired` and `retire` drop anything. The boundary joins again only the markers later quanta added while they pinned the quantum. It used to run before the device boundary, with no lane, and once the later quanta's pins were gone. Each stage that never submitted gets exactly one call, in stage order; a panicking hook fails the quantum and the others still run. A quantum that used no lane and ran no hook arms no retirement (nothing on a lane for it to cover; Java always arms one).
- **Library calls on a shared lane's stream** (Java `GpuStream.submit(Runnable)`: the work runs with the stream selected). `LaneStream::raw_stream()` on the enqueue handle (`Enqueue` extends `LaneStream`, so it is on the handle of `Lane::submit`, `submit_marked`, `submit_held`, an owned stream's `submit`, and in a recurring sequence's body) lends the driver stream as a `RawStream<'_, R>` (CUDA `CuStream`; the fake device's `FakeRawStream`): it borrows the handle and is `!Send`, so the borrow checker keeps it inside the closure and on the calling thread (compile-fail tests), for library calls that enqueue on a stream (any library that enqueues on a stream). **On a shared CUDA lane it is a private stream forked from the lane, never the lane's own**: a library may call `cuGraphLaunch` internally, and a graph launch on a stream several threads submit to can overtake the wait its own thread issued before it (the #52 driver race); the fork is made on the first request (an event recorded on the lane and awaited by the private stream, so it is ordered after everything enqueued so far), the closure's later operations go to it too, and when the closure ends the lane waits for it, and the marker is recorded after that. In a pass of a recurring sequence (record, update, probe) there is no stream to lend: `raw_stream` is `None` and the pass notes the request (`Sequence::library_stream_requested`), so a body that does library work is never replayed with the call silently skipped: `SharedGraphCache` probes the body (no device) before it records and checks the update pass of a hit, marks the key unrecordable, and runs the unit directly, every time, with the call made (a recording pass that still sees a request fails with an error rather than skipping the call). What the library does with the stream is the caller's contract (documented on `LaneStream`): enqueue only work that completes on its own, do not synchronize, destroy or capture the stream, keep what the work reads valid until it retires. The marker claim still precedes the closure, so a refused marker means no library call, and the marker is recorded behind the library work.

**Migration.** `Stage::abandoned` gains the `home: &L` parameter (`&dyn DeviceQueue` for the default lane type); implementors add it. `Stage::pass_gate` is new with a default. `Enqueue` extends `LaneStream` and `Lane::Enqueue` / `Lane::Held` implement it (an implementor outside this repository adds it).

**`StageError::Retry` after gates.** Java has no retry. Here it is still used by one thing: a stage whose `Lane::submit_marked` answers `Busy` because the marker ring is full or an awaiter holds a slot. A gate cannot replace that: what the stage waits for is device progress, not host readiness. Recommendation: keep `Retry` for now; remove it when a lane's markers cannot be refused (pooled or unbounded events, as Java's `openMarker` allows), and move the host-readiness waits that polled before to gates.

**Tests.** `stage_graph::tests`: a held stage runs when its gate is released from another thread and not before (the quantum stays live), four gates released from four threads at once publish each stage and the join once, a failing gate fails the quantum and abandons the stage and what is behind it, a panicking gate, a `pass_gate` that panics after taking a gate fails the quantum, a stage held with no gate to release (or a dropped gate) fails the quantum, a gate released after a kill ends the stage without running it, a stage released into a refusing sink runs in place (an ordered one fails), the `GateRef` compile-fail doctest (a second `hold` does not compile); a stage is abandoned after the lanes joined home and before the retirement is armed, a refused retirement for the hooks of a quantum with no lane still retires it, a killed quantum that used no lane arms a retirement after its hooks (and one with no hook arms none), a later quantum on an abandoned stage runs after the hook, every stage that never submitted is abandoned once in stage order; loom model `loom_a_held_stage_is_published_once_and_the_releaser_sees_what_the_gating_thread_wrote` (weakening the held flag's store to relaxed fails it); `tests/fake_shared_lane.rs` and `tests/fake_lane_graphs.rs` (the raw stream is lent inside `submit_marked` and `submit_held`, and not behind a refused marker; library work runs for every unit through the cache; a recorded key whose body starts to do library work runs directly from then on), `RawStream` compile-fail doctests (it cannot be kept past the closure or sent to a thread); `tests/cuda_shared_lane.rs` (the lent stream is not the lane's own, the closure's work before and after the request and the library work are ordered, and a later submission follows it; a driver memset on the raw stream inside `submit_marked` is ordered before the closure's following copy and covered by the marker).

## Recorded graphs run through a shared lane (2026-11-04)

**What.** A stage on a shared lane can record, update and replay a CUDA graph (or the fake device's recording) through `&self` of the lane, and a cache of recorded graphs serves any number of workers at once without a lock.
- `euhedral-gpu`: `Gpu::record_on` and `Gpu::rerecord_on` (record over shared lanes), `Graph::replay_on` (replay on a lane), `Lane::submit_held` (a body written against `Enqueue` on a lane); `GraphHold`, the values a run adds for its caller to hold; `SharedGraphCache` (`run`, `warm`, `retain`, `stats`, `contains`), the cache of instances by key; `Enqueue::keep_with`.
- `Enqueue` now extends `LaneEnqueue`: the operations (`launch`, the copies, `memset`) are `LaneEnqueue`'s, and `Enqueue` adds `keep` and `keep_with`. One kernel body written against `LaneEnqueue` serves a shared lane's `submit` and `submit_marked`, an owned stream's `submit`, and every pass of a recurring sequence (record, update, direct, replay), so no body is written twice.

**Why.** `Graph::replay(&mut self, &mut Stream)`, `Gpu::record` and `GraphCache::run` took the owned stream, so a stage on a shared lane could launch and copy but not record or replay. Replay also handed the graph's kept values to the stream, and a shared lane keeps none.

**Design.**
- **Instances by key.** A recorded graph is used by one thread at a time (its executable takes new arguments and launches), so a key that several workers run at once has several *instances* of its graph, in a fixed table of slots (`InstancePool`). A worker takes a free instance of its key by one compare-and-set on the slot's word; a worker that finds none does not wait or spin: it reserves a slot, records an instance of its own (the recording runs the work for real), and pools it for the next. The instances of a key settle at the peak number of workers that ran it at once; after warm-up nothing allocates. The slot's word is `(tag << 2) | state` (empty, free, busy; the tag is a hash of the key, confirmed against the key once taken), and a slot's contents move in and out of it under a release store and an acquire compare-and-set.
- **Capacity counts instances**, not keys. A full table evicts the free instance used least recently, approximately (each slot keeps the tick of its last take, read from a coarse clock that advances only when an instance is filled, so a take is a read and a store and nothing shared is read-modify-written per run; Java's `MAX_CAPTURES` map is least recently used too, and a wrong pick only records an instance again). With every instance in use or being recorded, the unit runs directly (`submit_held`): nothing is recorded to be thrown away. Dropping an instance is safe whatever its launches are doing (the driver frees an executable once they end). A key still being recorded does not count as present.
- **A replay never launches on the lane (a driver race).** With several threads submitting to one stream, a `cuGraphLaunch` can overtake the `cuStreamWaitEvent` its own thread issued just before it: seen with driver 615.71.09 on CUDA 13.4, where a graph's work ran before what it waited for. A stress test of 256 quanta of two replaying stages on two lanes with at most 16 or 32 in flight lost the ordering in a large share of runs, and a plain C driver-API reproduction without RustEE did too (the second stage reading the first's word before it was written); plain launches, one submitter per stream, and a wait and launch locked together did not, and neither did reusing an executable whose launch is pending (a single thread updating and relaunching it). So each worker replays on a private stream forked from the lane: an event recorded on the lane and awaited by the private stream, the cross-lane marker waits and the `cuGraphLaunch` on the private stream, then an event recorded on the private stream and awaited by the lane; the stage's marker is recorded on the lane after that join. The private streams are stocked per lane in a lock-free table of handles (taken by a swap to empty, given back by a store into an empty slot), made once and reused. The table counts the handles that exist and those stocked or landing, so a take misses only when none is stocked (it retries across a peer's few-instruction step instead of missing) and a give never fails while the handles fit the slots (it loops until it lands); a stream beyond the slots goes to an overflow list and is destroyed with the lane, never synchronized on the thread that gave it back. So nothing is created or destroyed after warm-up, however the workers contend; the same streams are the shadow streams a recording captures on (one per lane, not one per recording). The marker waits are therefore an argument of the run (`SharedGraphCache::run_after(.., waits, ..)`, a stage's `cx.waits`), not something the stage enqueues on the lane before it.
- **The instance goes back once its replay is enqueued.** A launch's parameters are fixed when it is issued (an update applies to the next launch) and the driver orders the launches of one executable behind each other, whichever stream they are on; the overlapping-quanta stress test, which returns instances at once, passes (150 runs each at 16 and 32 in flight). What the replay reads that the instance does not own are the recording's host buffers, which stay in the caller's `GraphHold` until `retired`. So the table does not grow with the replays in flight: the instances of a key settle at the peak number of workers running it at once.
- **Java parity.** The first sighting of a key runs directly and the second records (`Capture.sightings`; `warm` records at once). A capture that fails marks the key unrecordable, and it runs directly from then on (`Capture.unrecordable`): if the body had run (for real, unaffected by the failed capture) the unit is done, and if the capture failed before the body ran the unit runs directly at once, so a unit is never counted as run when it did not run. The sightings and the unrecordable marks are separate fixed tables of atomic words, so a crowd of ordinary sightings never forgets a mark.
- **Kept values go to the caller.** A shared lane keeps no values. A recording, a replay and a direct run add what their work reads to the caller's `GraphHold`: a recording or a replay a handle to the graph's frozen values (an `Arc` clone: no allocation), a direct run the values its body kept. The stage keeps the hold in its quantum and drops it in `Stage::retired`, after the quantum's device work ended; the instance, the cache and the lane may be gone by then without the work losing its buffers. Holding the values of one run allocates nothing; a second run into the same hold, or a direct run that keeps values, allocates a list (give each run its own hold to avoid it).
- **Markers.** Run the cache inside `Lane::submit_marked`: the marker is claimed before the run, so any `Busy` comes before any recording or replay (the closure's enqueue argument is not needed; the run reaches the lane through the `lane` argument).
- **Recording on a lane.** The recording runs the sequence for real on the lane and captures the same work on a shadow stream, one per lane taken from the lane's stock of private streams (the owned stream keeps one for its life). Other lanes of the sequence fork from the first at the start and join it at the end, as before.
- **The owned API is unchanged.** `GraphCache` (`&mut self`, one owner, no atomics) and `Graph::replay(&mut Stream)` keep working for `LaneSource` users; the shared cache is a separate type because its state really is shared.
- **`keep_with`.** A body runs in every pass but only a recording (and a direct run) keeps its values: `Enqueue::keep_with(|| value)` makes the value only when it is kept, so a replay allocates nothing.

**Java correspondence.** Java captures at the stage graph level (`StageGraph` Capture/Replay: each stage submits as usual and again to the lane's shadow, `endCapture`, `launchGraph` on the home stream); RustEE's cache is the stage-level form, keyed by the caller. The shadow-and-real submission, the end of the capture on the pass's own shadow, and the launch on the lane are the same.

**Migration.** `Enqueue` extends `LaneEnqueue`: code that called `launch`, `copy_*` or `memset` on a concrete enqueue type (a `CudaEnqueue`, a `FakeEnqueue`) with only `Enqueue` imported also imports `LaneEnqueue` (generic code bounded by `Enqueue` is unchanged). `Gpu` gains `record_on` and `rerecord_on`, `Graph` gains `replay_on(lane, waits, hold)` and `Lane` gains `Held` and `submit_held` (an implementor outside this repository adds them).

**Tests.** `instances.rs` (unit tests: least recently used eviction, a key still being recorded is not present, a panicking `retain` leaves its slot free; an 8-thread test that no instance is ever used by two threads and no thread waits; loom models `loom_one_instance_is_taken_by_one_thread`, `loom_a_given_back_instance_hands_over_its_contents` and `loom_a_thread_that_finds_the_instance_in_use_records_another`); `handles.rs` (the stock of private streams: unit tests, an overflow list, an 8-thread test, a 7-thread test of 3 million take/give rounds over 8 handles in 8 slots that a take never misses and a give is never refused, loom model `loom_one_handle_is_used_by_one_thread_and_its_contents_are_ordered`); `hold.rs`; `graph_cache.rs` (`shared_tests`: first sighting direct, second records, then replays; shapes, warm-up, retain; capacity counts instances and evicts the least recently used; a failed capture runs the work and marks the key unrecordable, one that failed before the body ran still runs the unit once, a crowd of sightings does not forget an unrecordable key; caching off holds what the body keeps; what a recording keeps is held until the callers' holds drop; a replayed instance goes back once its replay is enqueued; four workers inside the passes at once each get an instance; a busy marker ring refuses the run before it records; a replay orders itself behind its waits before its work); `tests/fake_lane_graphs.rs` (one body for every way to submit and every pass; a stage replays a cached graph in a quantum and the successor awaits its marker; nothing released while the work is queued, the hooks release after); `tests/cuda_lane_graphs.rs` (256 quanta of two replaying stages on two lanes with 16 and with 32 in flight, the second ordered behind the first, most stage runs real replays: each fails in a large share of runs when a replay launches on the lane, and passes 150 of 150 with the private streams; six workers inside the passes at once each get an instance and every replay runs, the holds kept until the work ended; six workers replaying under contention make no private stream after warm-up); `tests/cuda_lane_graph_alloc.rs` (2200 quanta of two stages that replay, mark, hold and release, one at a time and eight in flight: 0 allocations after warm-up).

## A stage submits to its lane directly, as in Java (2026-11-03)

**What.** A stage of a `StageGraph` can submit device work to the lane it runs on, from whichever worker runs it, and return the marker of that work synchronously; the graph retires a quantum the way Java does (`quiesce`), and a stage releases what it held in a retirement hook.
- `euhedral-graph`: `LanePool`, `GraphRuntime`, `StageCx`, `Stage` and `StageGraph` take a lane type `L` (default `dyn DeviceQueue`, the query side, so existing code is unchanged). `StageCx::lane_handle()` is the lane the stage was given. `LanePool::typed`, `LanePool::as_queues` (the query view for `Completions`), `LanePool::next_home`, `LanePool::with_reserved_lanes`, `Placement`. `LaneControl` (`await_marker`, `notify_retired`, `confirm_retired`), reached through `DeviceQueue::control()` (default `None`); `RetireCell`; `ControlError`; `Completions::after_retired`; `Stage::retired(quantum, committed)`.
- `euhedral-gpu`: the `Lane` trait, the shared submit side of a lane (`CudaQueue`, `FakeQueue`): `submit`, `submit_marked` and `mark` through `&self`; it is a `LaneControl`. `LaneEnqueue` is what a shared submission enqueues. `Stream::shared()` is the handle; `open_shared_lanes` opens a device's lanes as a typed pool (`SharedLanes`).
- `euhedral-data-structures`: `atomics::thread_random` is public (`next_u64`, the per-thread generator).

**Why.** Java's `GpuStream.submit` runs on the calling thread, from any worker, and the driver serializes the launches on one stream; RustEE's streams took `&mut self`, owned by a lane source, so a stage could not launch on its lane and return `Submitted::marker`. The user chose Java's model: a shared stream that any worker submits to, not routing by lane hash.

**Java correspondence.**
- `GpuStream.submit(Runnable, overlap)` on the calling thread: `Lane::submit(&self, f)`.
- A stage's marker, opened before the stage submits (`openMarker`): `Lane::submit_marked`, which claims the marker number first, runs the work, then records the marker. Any `Busy` is the claim's and comes before any work, so a retried stage has submitted nothing. RustEE keeps a ring of events and numbers instead of Java's reusable event per marker, so that `DeviceQueue::completed` stays a monotonic count that `Completions` polls. `Lane::mark` (a marker with no work of its own) is the same claim and record.
- `GpuStream.await(marker)`: `LaneControl::await_marker`, with the pin handshake that keeps a slot from being re-recorded under an awaiter.
- `GpuStream.notifyRetired(listener)` / `confirmRetired`: `LaneControl::notify_retired(cell)` / `confirm_retired`. Each arm names its sink, a `RetireCell`; the driver callback stores the status there and does nothing else; a frame settles it, never a source's `request` or `pull`.
- `StageGraph.quiesce`: when the lanes have control, every other lane a quantum used joins the home lane on the device (the home lane awaits that lane's latest marker of the quantum), one retirement is armed on the home lane with the quantum's own cell, and the retirement frame settles it, runs each attempted stage's `retired` hook in stage order (`StageFrame.retired(committed)`) and the quantum's terminal work, then recycles. A device failure of that retirement ends the quantum with the new `QuantumOutcome::DeviceFailed { cause }`, which names no stage (Java's `retire(ticket)` calls `retiring.fail(deviceFailure)` without one).
- `RetiredEdge`: a completion edge arms a retirement on the lane of the stage's marker with the stage's own cell, and its successors arrive when it does; a device failure fails the quantum and releases no successor.
- `LanePool.choose` (`fixed` placement) and `nextHome` (compute lanes only; `with_reserved_lanes` is the reserved transfer lane): see Drift.

**Semantics.**
- The marker ring is lock-free for any number of submitters (`MarkerRing`): a claim checks the slot's previous marker completed and its pin, then takes the number by compare-and-set (acquire-release; only the pin handshake with an awaiter is sequentially consistent); `recorded[slot]` is stored after the record call; `done` is advanced by scans that stop at a number whose record is not stored. A claim dropped unrecorded (the work failed, or the driver refused the record) is a skipped number, a hole that completes without an event. `issued()` is the highest number claimed. The owned `CudaStream` uses the same ring; an owner and a shared handle can both mark.
- A shared lane has no retirement channel, no claim and no kept values. A retirement cell is refcounted (the callback holds a clone), so it outlives a lane that is dropped first. What a stage's work reads is held by the stage (in its quantum) and released in `Stage::retired`, so no other party's retirement can release it early, and nothing piles up: the hooks run once per attempted stage per quantum.
- The driver stream belongs to `CudaQueue` and is destroyed, after its work, with the last handle. `CudaStream`'s drop still waits for its work and callbacks.
- Over a query-only lane (`DeviceQueue` without `control`) the boundary stays one `Completions` marker edge per lane and a completion edge waits on its stage's marker; the `retired` hooks run there too.
- A stage returns the marker of the work it submitted; the join awaits the quantum's latest marker of each lane.

**Drift from Java fixed.**
- `LanePool::choose` took the allowed lanes in turn from one counter shared by every worker. Java picks a random compute lane from `ThreadLocalRandom`, so that independent frames spread over many device orderings and the workers that submit them rarely share one, and nothing contends. The default is now random (`Placement::Random`, a per-thread generator); `Placement::Fixed(f)` is Java's `fixed` placement (a stage maps to its lane by a function, `allowed[f(stage) % allowed.len()]`, before the continued-lane rule, as Java does: deterministic under any number of workers, which tests use).
- A root took a lane in turn. In Java a root continues its graph's home lane (`continuedLane`: no submitted predecessors), taken in turn per graph (`nextHome`, over the compute lanes), so each graph's critical chain keeps one lane in every quantum. A run now has a home lane taken in turn over the pool's non-reserved lanes when the run is made, and a root continues it when it is allowed there.
- The boundary joined nothing and armed one completion per lane; it is now `quiesce` when the lanes allow it.
- Kept as RustEE extensions: a stage's allowed lanes (Java: compute lanes plus an optional reserved transfer lane, and no continuing of a transfer chain; RustEE: any set of lanes per stage, and a continued lane must be among them).

**Migration.** `QuantumOutcome` gains the variant `DeviceFailed { cause: String }`: a `match` on it must handle it (typically as `Failed`, with no stage to name; the stage-less failure of a quantum's device work used to be unreportable). Otherwise nothing breaks for existing users: the new type parameters default to `dyn DeviceQueue`, `LanePool::new` is unchanged, `Stream` gains the associated type `Lane` and the method `shared` (an implementor outside this repository must add them), and `LaneSource` consumes the owned stream as before. `Placement::Random` is the new default for stages that continue no lane: code that relied on the old turns passes `.with_placement(Placement::Fixed(..))`, which now overrides the continued lane too (a test that wants the continuation rule keeps the default placement and restricts the allowed lanes of the stages it wants apart). A `Stage` may implement `retired` (default: nothing). A stage that wants the allocation-free path keeps an `Args` it rewrites in place (a thread-local or its quantum's).

**Tests.** `euhedral-gpu/src/ring.rs` (unit tests, among them a pinned slot refused before a number is claimed, a claim recorded after the claims behind it and nothing vouched for early, a dropped claim as a hole, `Busy` only from the claim; a stress test with 8 threads; loom models `loom_two_markers_get_distinct_numbers_and_both_complete` and `loom_a_scan_never_vouches_for_a_marker_still_being_recorded`); `euhedral-graph/src/lanes.rs` (loom models of the retirement cell: `loom_a_reader_that_sees_the_status_sees_what_was_written_before_it`, `loom_a_rearmed_cell_shows_only_the_arrival_that_follows_the_arming`; `Fixed` placement determinism under 4 threads; reserved lanes are never a home); `stage_graph::tests` (the join and one retirement on the home lane, a device failure on the retirement (`DeviceFailed`), `Fixed` overriding a continued lane, hooks for each attempted stage and no other, a refused arming falling back to per-lane markers, a completion edge waiting for a retirement and failing the quantum on a device failure); `tests/fake_shared_lane.rs` (a full ring refuses a submission before its work, a failed submission gives its slot back, parties arming on one lane each read their own cell, held values released by the hook after the work and never by another party's retirement, 50 quanta release 50 holds, a retried stage does not run its work twice, a device fault fails the quantum and the hooks still run, the quantum does not retire before every lane's work ran); `tests/cuda_shared_lane.rs` (16 workers on one lane: 3200 launches and markers, distinct, contiguous, rising per worker; 16 parties arming 800 retirements on one lane; a retirement cell settled in a frame; a two-lane graph run by 4 workers over 64 quanta with holds released by the hooks); `tests/cuda_stage_alloc.rs` (2200 quanta of two stages that launch, wait, mark, hold a value and release it in their hook: 0 allocations after warm-up, every hold released once).

## A stage graph's quantum takes no lock of its own and allocates nothing after warm-up (2026-11-03)

**What.** `StageGraph`'s per-quantum path no longer takes a lock of its own (the `HOT-FIX` ids G10 to G15 are gone) and no longer allocates once
warmed up. The pools of runs and frames are bounded multi-consumer queues, whose consumer side is a try-claim; a take retries it instead of waiting. A quantum is a pooled run, taken by `start` and given back by `retire`; the graph's frames are one pooled type. `start` takes
its external edges as any `IntoIterator<Item = ExternalEdge>` (a `Vec` still works; an array or an `Option` needs none). `QuantumRef` is
unchanged to use.

**Why.** A quantum cost about 12 lock acquisitions and about 14 allocations, and quanta are about to be small and frequent. Euhedral-Inference's
`StageGraph` keeps a quantum's state without locks (volatile and atomic counts, single-writer fields, reused graph and frame objects); this
brings the port to it. The Java graph is rebound to each quantum; here the rebound object is a pooled run, as frames are recycled through
a `FrameManager`-style pool (a bounded multi-consumer queue: `FrameManager::get` takes `&mut self`).

**What replaced each lock** (Java counterpart in brackets):
- G10 `quantum: RwLock<Option<Q>>` becomes a plain cell set by `start` before any frame is published, read while `holds > 0`, taken by the
  retirement (`StageGraph.quantum`, a plain field).
- G11 `cause: Mutex` becomes one compare-and-swap that claims the first cause, whose winner writes it (`AbstractQuantum.failure.compareAndSet`).
- G12 per-stage `inputs: Mutex<Vec<Marker>>` goes: a stage keeps its output markers (`StageFrame.marker`, `lane`), and a stage merges its inputs
  from its predecessors' outputs when it runs, after its final arrival (the arrival count orders the reads).
- G13 `externals: Mutex` becomes a closable stack per stage, sealed `Submitted` when the stage submitted and `Swept` when its quantum quiesced
  without it (`StageFrame.externals`, `SUBMITTED`, `SWEPT`). New: `take_all::TakeAllStack`, intrusive over the later quantum's pooled edge
  records, so a push allocates nothing.
- G14 `boundary: Mutex<BoundarySet>` becomes the used-lane mask and the latest marker value per lane (`StageGraph.usedLanes`); the boundary is
  armed as one `Completions` edge per lane, and the last one retires the quantum. A host completion holds a live count until
  it is ready (`deferral`), so the boundary needs no host list.
- G15 `pins: Mutex<Vec<(StageId, QuantumRef)>>` becomes the pin in each external-edge record, taken by the stage that used it or by the quiesce
  (`externalIn`, `firstSlot`: fixed slots, each holding a live count).

**Semantics.**
- Quanta, frames, markers and edge records are pooled. A full pool drops what comes back. A take polls the queue again for as long as it holds
  anything (up to 65536 polls), so a lost race for the consumer claim, or a head that is claimed and not yet published, costs a retry and not a new
  object; a new one is made when the pool is empty. The pool therefore grows to the number of objects in flight at once and no further (with 8
  workers a single poll made a new frame for about one take in eight). A stage that returns a host completion allocates it; a retried stage,
  and a completion that waits for both a marker and a host completion, allocate their wake-ups.
- The boundary is armed as one edge per used lane, not one edge over all of them: a retirement frame no longer travels through the stage
  sink when the quantum used a lane (the last lane's arrival retires it in place); a quantum that used none still offers its retirement frame to
  the sink.
- A host completion holds the quantum live (as in Java's deferral), whether or not a completion edge consumes it, and also when the quantum
  halted (killed or failed) or the stage failed on a foreign marker. The quantum quiesces, and abandons its stages that did not submit, after it.
  Before, a host completion only delayed the retirement, and one that fed a completion edge was dropped when the quantum had halted.
- **`Stage::abandoned` is for every stage that did not submit** (Java `!submitted`): also one that ran and failed or panicked, and not only
  those that never ran. Before, a stage that ran and failed was never abandoned.
- **Completions that wait on a marker are `Completions::after_marker` registrations**: the quantum's boundary (one per used lane), a stage's
  completion edge whose work has a marker and no host completion, and an external completion edge (one per marker). A `Completions` that is
  dropped while the lane has not reached such a marker leaks the registration, as it does for any marker registration, and the quantum it
  belongs to never retires: its `retire` does not run and `live()` does not return to zero. That is reachable at shutdown, or when the
  completions source is dropped while quanta are in flight, and is safer than concluding the quantum while the device may still use what it
  holds. (A completion that waits for a host completion, or for both, is a `Completions::after` registration as before, and is finished
  when the source is dropped.)
- A stage whose marker names a queue that is no lane of the pool fails the quantum (`StageError::Fatal`); the boundary could never reach it.
  A later quantum of another graph on a pool with other lanes, which pins an earlier quantum, adds its markers to the earlier quantum's
  boundary only if they are lanes of the earlier pool.
- **Drift from Java fixed.** The quantum's boundary takes over the markers of all its external edges, whatever became of their stages (Java
  `awaitExternals` joins every slot to the home lane): a quantum released onto one whose stage was killed, failed or ran on the CPU still
  follows the quanta before it. Before, a later quantum named through a killed quantum lost the order of the one before.

**Tests.** `stage_graph::tests`: `the_first_failure_wins_among_8_failing_stages`, `a_kill_after_a_failure_keeps_the_failure_and_a_failure_after_a_kill_keeps_the_kill`,
`a_diamond_on_8_workers_runs_the_join_with_every_input`, `subscriptions_before_during_and_after_publication_each_arrive_once`,
`external_pins_are_released_once_whether_the_stage_runs_or_is_swept`, `a_cancelled_quantum_between_two_others_passes_the_earlier_ones_order_on`
(port of `CrossGraphEdgesTest.aCancelledGraphBetweenTwoOthersPassesTheEarlierOnesOrderOn`), `a_failed_quantum_still_waits_for_a_host_completion_and_publishes_nothing_past_it`
(`StageGraphHostStageTest.aFailedQuantumStillWaitsForADeferredStageAndNeverPublishesPastIt`),
`repeated_quanta_reuse_the_pooled_run_and_frames_and_reset_readiness` (`StageGraphTest.repeatedQuantaReuseTheSameGraphFramesAndResetReadiness`),
`a_rebound_run_starts_with_clean_stacks_and_markers`, `quanta_started_on_four_threads_retire_once_each_while_the_pool_serves_them`
(`StageGraphReuseTest.concurrentFinishersRecycleGraphsForLaterQuanta`), `a_quantum_may_start_the_next_from_its_retire_callback`;
`a_failed_middle_stage_passes_the_earlier_order_on`, `a_cpu_middle_stage_passes_the_earlier_order_on`, `a_halted_quantum_keeps_a_host_completion_that_feeds_a_completion_edge`,
`a_stage_that_fails_on_a_foreign_marker_keeps_its_host_completion`, `a_later_quantum_on_another_lane_pool_is_left_out_of_the_boundary`,
`a_stage_that_ran_and_failed_is_abandoned_with_the_stages_behind_it`;
`take_all` (pushes racing a seal, and the loom model `loom_two_pushes_and_a_seal_account_for_every_node_once`);
`euhedral-graph/tests/stage_graph_alloc.rs` (3000 quanta of 4 stages over two lanes, each with an external edge, allocate 0 times after warm-up);
`euhedral-graph/tests/stage_graph_alloc_threads.rs` (12800 quanta run by 8 workers: at most the frames in flight at once are made after warm-up; 0 to 15 allocations observed, against about 78000 when a take polled the queue once);
`euhedral-core/tests/hot_fix_ratchet.rs` (the six ids are removed from `HOT_FIX_TAGS`, and `the_stage_graph_path_names_no_lock_and_carries_no_hot_fix_tag`).

## A worker that sits out still enters a handle every probe interval (2026-11-03)

**What.** A worker on the Idle path now takes a Direct cycle once per `IdlePolicy::probe_interval` (1 ms by default): it pulls one handle,
and requests the next if the pull ran nothing, as any Direct cycle does. `IdlePolicy::with_probe_interval` changes it; zero never sits out and
`Duration::MAX` sits out for good, as before.

**Why.** Handles are served only when a worker enters them. The first-ranked worker never sits out; every other worker sits out when none of
its handles looks productive to it (or as the participation model says), and a worker on the Idle path enters no handle, so its view of the
handles, which is what keeps it out, changes only if it enters one. After a quiet spell every worker but the first-ranked one was out for good.
While that one ran a frame that waited (or ran long), no worker entered any handle: a lane source with items in its intake went unserved for
as long as the frame lasted, with every other worker idle. Euhedral-Execution's worker loop has the same rule and the same hole.

**Semantics.** The clock is the worker's own: `Cycle` keeps the time of the last cycle that chose a path other than Idle. Nothing is shared,
so the probe adds no atomic. A probe is an ordinary Direct cycle, so what it finds (frames pulled, frames pushed by the request) updates the worker's view
and can end the sitting out. Between probes the worker sits out exactly as before.

**Tests.** `fragment::tests::a_worker_that_sits_out_still_enters_a_handle` (a rank-2 worker whose policy says Idle, with the rank-1 worker held:
never entered the handle before), `a_worker_sits_out_between_probes`, `a_worker_that_sits_out_probes_once_per_interval`;
`euhedral-graph/tests/lane_source_liveness.rs` (lane sources on a real lattice with the first-ranked worker held in a frame: 10 items in the intake
unserved for 10 s before, served at once after).

## `DeferredCalls::run_through` waits for a place claimed and not yet published (2026-11-02)

**What.** `run_through(ticket)` returned `true` before the ticket's call had been made when another producer had claimed an earlier
place in the queue and not yet published its call. It now makes as many calls as the queue had claimed when the caller got in, and
leaves the cell between tries.

**Why.** The queue's consumer sees up to the first place that is claimed and not yet published. A drain entered by `run_through`
therefore stopped at that place and found the queue "empty" although the caller's own, later, call was already published behind it.
`reclaim` goes through `run_through` and had the same hole. `run_through_under_contention_never_returns_early` failed in most runs.

**Semantics.** `defer` counts its call (`queued`) before it claims a place in the queue. `run_through` reads `queued` once, when it is
called, and returns once that many calls have been made (`completed`, published with release), by itself or by another drain. Every place
claimed before that read was counted before it, so the ticket's call is among them; nothing walks or counts the queue, and a call counted
and not yet published is made as soon as its thread, which is running, publishes it. `pending` (`queued - completed`) now includes calls
on their way into the queue, so it is never below the calls that wait; before, it could read 0 while one waited behind a stalled
producer. Tickets are unchanged: they are the count at the call's own increment, so ticket order is not queue order and the target is the
count at the wait, not the ticket.

**Tests.** `deferred::tests::run_through_under_contention_never_returns_early` (12 of 20 runs failed before; 0 of 80 after) and
`run_through_never_returns_before_the_tickets_call_was_made` (a producer parked between its count and its offer: `run_through` waits for it, `pending` counts it).

## A worker's view of a handle changes by one service of it, and a push counts only through the handle (2026-11-02)

**What.** `UpstreamQueue` marks a handle productive or unproductive, per worker, by what one service of it showed. Pushes are
attributed to the handle they are pushed through: `note_routed_push(owner, routed)` takes the handle's claim owner and whether the
frame was routed, and counts only for the service of that handle in progress on the thread; the last push of a service decides
(a frame that finds no downstream leaves the handle unproductive for it). A pull that finds nothing but routed a frame through its
handle shows it productive. Before, a request counted any frame routed on the thread during it, and a pull that found nothing was
unproductive whatever was routed.

**Why.** This is the productivity observation of the original (`LatticeVertex.UpstreamInterceptor`, per worker and handle: begin
at acquisition, a push during the service sets it by whether it was routed, a pull that finds frames sets it, an early exit restores it), with the one
rule `UpstreamQueue` adds on top: a request that routes nothing keeps the worker's last view. The marking was already that rule; the
thread-wide push counter was not, since it also counted frames routed through other handles. The productive count steers idling and
the park of a cycle that ran nothing (`should_idle`, the Idle path's park, the unproductive park, `plentiful`).

**Same as the original.** A push counts only inside the service of its own handle, and the last push of a service decides (a frame
that finds no downstream demotes the handle for it). The original used to set the pushing thread's observation for any push,
including one outside a service of that handle on that thread, so the queue's `nonproductiveCount` could end one too high; it was
changed to Rust's scoping in Euhedral-Execution commit `1effc607` (`ProductivityObservation` records a push only between
`begin()` and `releaseLock()`), and the two now agree.

**How to use.** Nothing changes for a source that pushes through its own receiver inside `request` or `pull`.

**Semantics.**
- A new handle is productive. `reset_for_next_trial` makes every live handle productive again.
- Pull: frames found, productive; none found, productive only if the last push through the handle during the call was routed; a pull
  that stopped at a frame with none found, or that could not be made (complete, no demand, the lattice closed or draining, a panic),
  keeps the view.
- Request: frames delivered against the thread's request, or a last push that was routed, productive; otherwise the view is kept.
- The view is plain state in the worker's queue: another worker's pull does not change it, and a push by another thread does not
  mark it. The span of one service is a thread-local owner and flag that the push of that owner sets.
- A handle that a worker only requests, never pulls (a worker on the Staged path), stays productive for that worker, as a request that
  routes nothing shows nothing. This is the original's behaviour and is not changed here.

**Tests.** `an_acquisition_marks_the_handle_by_what_it_showed`, `the_last_push_through_a_handle_wins`,
`a_push_through_another_handle_is_no_evidence_about_this_one`, `each_worker_has_its_own_view_of_a_handle`
(`flow_control::upstream_queue`); `a_source_that_only_pushes_is_productive_when_it_pushes` (`control_plane::decision_tree`: a push-only
source that does not push is counted as a lane source is; one that pushes on every request is the one productive handle where workers
pull, and counts as any handle where they only request). Benchmark: `idle_polls`.

## Blocking frees and unloads wait in a device's `DeferredCalls` until its lanes are idle (2026-11-02)

**What.** `euhedral-memory` gains `DeferredCalls`, a `LatticeSource` of blocking key frames that holds a device's blocking driver
calls, `Deferral` (its producer handle), `Ticket` and `Bounds`. `Device::attach_deferral` gives a device one (once).
`DeviceMemory::free`, `PinnedHost::trim`, dropping an `Imported` mapping and euhedral-gpu's module unload then queue their call, with
the bytes it gives back, instead of making it where the memory is dropped. Without a deferral attached every call runs where it
is made, as before. `DeviceQueue` gains `issued()` (default `completed()`) and `LanePool` gains `idle()`; `CudaQueue::issued` is
the last marker. `Device` carries a weak handle to its own `Arc` (`Device::arc`).

**Why.** On the CUDA driver (615.71, RTX 5070 Ti) `cuModuleLoadDataEx`, `cuMemFree`, `cuMemFreeHost` and `cuMemHostUnregister`
make every other thread's `cuEventRecord` wait for the kernels running at that moment (370 ms for a 400 ms spin, each);
`cuMemHostAlloc` and `cuMemHostRegister` hold the driver for their own length (14.5 and 5.7 ms for 64 MiB); `cuModuleUnload` and
`cuCtxSynchronize` make only their caller wait; the allocation, stream, event, graph, texture and VMM calls do not stall another
stream. `Reaper` queues a free behind the device work that last used the memory, which does not help: the call stalls the other
streams' markers on whatever thread it runs. The call has to be made when no lane has work in flight.

**How to use.** Make a `DeferredCalls`, give it a receiver that feeds a lattice that may block (`add_downstream`) and frames to push (`request`),
`attach_pool(&pool)` the device's `LanePool` (held weakly), `Device::attach_deferral(calls.handle())` (the device holds it weakly: the owner
keeps the `Arc<DeferredCalls>`, so a queued call that owns the device does not keep the source alive), and call `calls.poll()` from a tick the
owner has: a frame leaves when calls are queued and the pool is idle, a bound is passed, or a thread asked with `drain_soon()`. `Bounds` counts device bytes only. A drain forced by a bound stalls every stream's
markers for as long as the kernels running at that moment. `Deferral::pending_bytes(Place)` is memory a planner may count as certain
reclaim; a thread that must not block (a lane's worker) counts it and calls `drain_soon()`, which pushes the drain frame without waiting. At a stop, `stop()` (from then on `defer` makes its call at once) and then `drain()` once the last user of the device has let go.
The drain frame is marked `RoutingPolicy::CacheLocal`, which a placement policy may read to keep blocking work off the workers that
run short work.

**Semantics.** One consumer: the calls are made by one thread at a time, in queue order, each exactly once, inside the source's
`SourceCell`. `drain()` returns 0 at once when another drain is running (the queue is busy, not empty); `run_through(ticket)` makes
every call queued when it is called, which includes the ticket's, on the calling thread: it becomes the consumer as soon as the cell is
free (a thread that offered a call and has not yet taken its ticket cannot make a counter overtake a call that has not run), and
returns `false` only when called from inside a call. An allocation that fails with `CUDA_ERROR_OUT_OF_MEMORY` (`DeviceMemory`, `PinnedHost`, `Vmm::alloc_vmm`,
`StreamPool`) makes the calls queued so far and tries once more; a second failure is returned. A call that panics is counted
(`panicked`) and the rest still run. Dropping the source (when the owner lets go) makes the calls still queued. `can_drain()` says whether a frame can still leave (not stopped, downstream not completed): a thread that waits for memory the queue holds checks it first. `pull` hands out nothing. `free_blocks`
of `DeviceMemory` is `false` once a deferral is attached. `LanePool::idle` sees marked work only: a lane that submitted and has
not marked yet is not seen.

`unsafe DeviceMemory::free_block` and `unsafe PinnedHost::free_host` free at once whatever the deferral, for an owner that queues the free itself to
keep something alive (a planner's claim) until the memory is really free.

**Tests.** `deferred::tests` (order, a drain in progress is busy not empty and the wait ends in order, a panic, drop, a call
cannot wait for itself, reclaim, eight producers, the frame leaves when the pool is idle and not before, the byte and age bounds,
no frame without demand, a dropped frame frees the slot); `lanes::tests::a_pool_is_idle_when_every_lane_reached_what_it_issued`;
`euhedral-gpu/tests/cuda_deferred.rs` (a drop while a kernel spins returns at once, the marker is made in microseconds, the calls
are made when the pool is idle; an out-of-memory allocation makes the deferred free and succeeds).

## A failed retirement reports one value: `Poisoned(cause)`, and the cause does not name the call that saw it (2026-11-02)

**What.** `Stream::confirm_retired` on the CUDA backend returns `Some(Poisoned(cause))` for every retirement that ends because
of a device fault, the faulting work's own included. It used to return `Fault { call: "device work", .. }` for a retirement whose
callback carried the fault status, and `Poisoned(Fault { call: "cuEventQuery", .. })` for one the idle look at the device reported
first. `cause` is exactly `Gpu::poisoned()`. The device's recorded fault is now the same on every route: `Fault { call: "device
work", code, name }` (the CUDA backend), with the driver's code and its name; the call that noticed it is not recorded. The fake
backend does the same with its own label (`"fake kernel"`). Direct calls (a launch, a copy) still return the `Fault` of their own call.

**Why.** The driver's callback thread and the owner's idle look race to see a fault first, so the value depended on timing:
`cuda_lanes_fault::a_poisoned_device_fails_armed_items` saw `Fault` or `Poisoned` from run to run. A retirement that ends in a fault
now has one value however the fault was learned.

**Semantics.** A retirement whose status is a device fault code poisons the device first, if the look has not, and reports
`Poisoned(poison)`. A status that is not a device fault (the work failed, the device is intact) is still `Call`. `Poisoned`
retirements (status `POISONED_STATUS`) and retirements that arrive with status 0 on a poisoned device are unchanged.

**Migrating.** Code that matched `Some(Fault { .. })` on a confirmed retirement matches `Some(Poisoned(cause))` and reads the
fault from `cause`.

**Tests.** `cuda_lanes_fault` and `cuda_lanes_stranded` (the device), `fake_lanes::*fault*`, `fake_streams::a_fault_surfaces_through_
confirm_retired_and_poisons_the_device` and `cuda_fault` assert `Poisoned(cause)` with `cause == gpu.poisoned()` exactly; `cuda::tests`
pins that a fault from two different calls records the same cause. `a_full_marker_ring_is_busy_and_old_markers_need_no_wait` moved to
`tests/cuda_marker_ring.rs`, a process of its own (the file says why).

## A polling stealer takes only the frame its stop looked at: placement is exact in poll mode (2026-10-30)

**What.** `ControlPlaneCache`'s one-frame take (the owner's `poll` and the stealer's `work_steal_polled`) returns nothing when the
partition it looks at is empty. It used to take the front anyway, right after the look.

**Why.** The take looked at the front, let `stop` judge it, and then polled. When the look found the partition empty and a producer
queued a frame before the poll, the poll took a frame `stop` never saw. For a stealer `stop` is what keeps ordered frames and frames
bound to the victim's core where they are, so a stealer on another core could run a frame the placement policy put on the victim's
core (1 in about 3,000 frames in the sink-pull placement test under CI load, always through `work_steal_polled`), or run an ordered
frame off its owner. Greedy takes were never affected: they check and take the same slot in one drain.

**Semantics.** The take holds the partition, so it is the partition's only consumer: the front it looked at is the front it takes,
and a frame published meanwhile queues behind it. A frame that arrives after a look at an empty partition stays for the next look.
Nothing is added to the frame path; an empty partition now costs one look instead of a look and a poll.

**Tests.** `a_polling_thief_never_takes_a_frame_that_arrived_after_its_look` forces the window (a cache-local and an ordered frame
queued between the look and the take; it fails on the old take); `a_placement_policy_also_places_the_frames_a_worker_pulls_from_a_sink`
asserts that no frame runs off its set.

## `one_shot` and `SetOnce` removed; users hold what they hand over (2026-10-30)

**What.** `euhedral-data-structures::sync` loses `one_shot`, `OneShotSender`, `OneShotReceiver`, `RecvError` and `SetOnce<T>`
(**breaking**), with their loom models and the shims only they used. `PipelineRunner::submit`, `submit_seeded` and `submit_on` return
`Arc<OutcomeSlot>` (new, `euhedral_core::ingest`) instead of `OneShotReceiver<Outcome>`.

**Why.** Each was a type around one atomic pointer. A user that hands one value over holds an `AtomicPtr<T>` itself: a boxed value,
published with a release swap, taken with an acquire swap, a leftover freed in `Drop`. `SetOnce` boxed its value behind an atomic
pointer and carried a loom duplicate of its constructor, a `swap_exclusive` helper and a `get_mut` that swapped twice to read.
`one_shot` kept a state byte and a cell, and an abandoned state that a rebuild on a pointer could only keep by counting handles.

**Semantics.**
- `OutcomeSlot::take()` is `None` until the chain ended, then the `Outcome` once; `is_set()` says whether one is waiting. A chain
  that is dropped without ending (a lattice closed under it, a drain that failed) publishes `Outcome::Cancelled`, so a reader never
  infers anything from a missing value; "abandoned" is not a concept any more.
- The frame-hand-off tests (`tests/lake.rs`) and the `graph_replay` example hold a `Handoff` of their own (an `AtomicPtr`).
- `LatticeEdge::downstream` and `UpstreamInterceptor::identity` are an `AtomicPtr` to a leaked `Box`, installed by a
  compare-and-set (sequentially consistent, as Java's `compareAndSet`; the edge's close pairs with it), read with an acquire
  load and freed in `Drop`. `DownstreamSlot` keeps the receiver inline with no atomic of its own: `attached` admits one writer
  and `live` publishes the write, so a read is the `live` load and no pointer hop. The process-wide driver and compiler handles
  use `std::sync::OnceLock`.

**Tests.** The pipeline runner's tests read `OutcomeSlot` (the chain a failing drain dropped now reports `Cancelled`); `tests/lake.rs`
hands a value from a frame to the main thread through a `Handoff`; the edge, interceptor and slot tests are unchanged.

## `high_contention_throughput` defaults to one source per logical CPU (2026-10-30)

**What.** The default source count is the logical CPU count (was the physical cores minus one). `--sources` and
`EUHEDRAL_HCT_SOURCES` still override it.

**Why.** With fewer sources than CPUs some workers have no source of their own to serve: on a 32-CPU machine 23 sources
measured 441.6 +- 3.2 M operations per second (p50 23 ns, p99 70 ns) and 32 measured 626.9 +- 39 M (p50 24 ns, p99 64 ns).

**Tests.** `the_sources_default_to_the_logical_cpus_and_can_be_overridden`.

## `euhedral-gpu`: texture objects over pitched device memory (2026-10-30)

**What.** `cuda::texture`: `View`, `Format`, `Filter`, `Address`, `TexObject`, `alignments` and `check_alignment`. Additive.

**Why.** A kernel that reads 2D memory through the texture units gets the hardware's filtering, clamping and normalised
coordinates for free, and the driver call that makes the object needs the descriptor structures and the device's alignment
rules, which every user would otherwise rewrite.

**How to use it.** Describe the memory and the sampling in a `View`, check it against `alignments(&device)` when the memory is
planned, and `TexObject::create` it in a prepare; pass `handle()` as a 64-bit kernel argument and read it with `tex2D<float>`
(normalised formats) or `tex2D<unsigned>` with `read_as_integer`. Drop the object in a prepare, after its last reader retired.

**Semantics.** The object is a 2D pitched resource (`CU_RESOURCE_TYPE_PITCH2D`) with one address mode on all axes, point or
linear filtering, and normalised or texel coordinates. It does not own the memory. A view whose base or pitch misses the device's
alignment, or whose pitch is less than a row, is an `Err` before the driver is asked.

**Tests.** `tests/cuda_texture.rs` on a real device: misaligned views are refused; point sampling in texels reads exact values
and clamps outside the image; linear normalised reads match the exact bilinear value to within the fixed-point weights' step.
Descriptor sizes and the alignment check are unit tests.

## `euhedral-gpu`: a lane's graph cache (2026-10-30)

**What.** `GraphCache<G, K>`, `GraphBody`, `Ran` and `GraphStats`: a lane's recorded graphs by key `K`, with `run(gpu, stream, key,
body)`, `warm`, `retain` and `free_stale`. Additive.

**Why.** A lane that runs the same short sequence of launches for each unit of work (a stage of several kernels) pays for each
launch separately. Recording the sequence once and replaying it with the unit's arguments costs one update and one launch, and
`euhedral-gpu` already records, fingerprints, updates and re-records; the cache is the bookkeeping that every such lane would
otherwise write: which key has a graph, what a changed shape does, when a stale graph may go.

**How to use it.** Keep a `GraphCache` in the lane's state beside its submitter (a lane context's `parts()` lends both), and put the
sequence in one `GraphBody::enqueue` that serves the direct run, the recording and the update. Warm each key ahead of the first
unit with `warm`. When a key goes stale (a new shape, a released prepare) call `retain`, and `free_stale` from the continuation
of the retirement armed after the lane's last replay.

**Semantics.** A hit runs the body as an update pass (it touches no device) and replays the graph: launch *n* of the pass gives
launch *n* of the graph its arguments. A miss runs the body for real once and records it. A body whose shape no longer matches
the recording is run for real and the graph is recorded again, in place when the driver can. A warm-up records a missing key and
leaves a recorded one alone. The cache holds at most `capacity` graphs: at the bound the oldest goes to the stale list. After the
first record of a key, a hit allocates nothing.

**Tests.** `graph_cache::tests` on the fake backend (hit, miss, shape change, warm-up, stale and bound), and
`tests/cuda_launch_alloc.rs`: 200 warm hits on a real device allocate 0.

## `euhedral-gpu`: timed spans around a lane item, and arguments reused in place (2026-10-30)

**What.** Two additions, no breaking change (`StreamOptions` gains a field: build it with `..Default::default()`).
- `Stream::span_begin` / `span_end` / `span_poll` / `span_cancel` and `Span`: a timed span of one stream's work. A stream keeps
  `StreamOptions::spans` of them (default 16, two timing events each); `span_begin` is `Err(Busy)` when the ring is full of open or
  unread spans, and a stream opened with 0 refuses them.
- `Args::clear`, `push`, `push_device`, `set`, `set_device` and `assign`: an argument list rewritten in place. `Args::layout` and a
  launch list their arguments on the stack (`MAX_ARGS`, 64).

**Why.** An item that launches the same kernels on every run would otherwise allocate a list of arguments per launch, a
vector of pointers per launch and, on a graph update, a clone of every launch's arguments. And a lane source that times its items
needs a duration it can read at its next entry without ever waiting on the device.

**How to use it.** Keep an `Args` for each launch the lane repeats, and refill it (`clear`, then `push`) or change one argument
(`set`). Bracket an item's launches with `span_begin`/`span_end`; at the next entry call `span_poll`: `None` means the end is not
reached yet (nothing was waited for), `Some(duration)` frees the slot. A killed item calls `span_cancel`.

**Semantics.** A span is two events recorded on the stream, one behind the work submitted before `span_begin` and one behind the
work before `span_end`; `span_poll` queries the end event once (`cuEventQuery`) and reads the elapsed time between the two. The
fake backend times a span in its own clock: one microsecond per operation the device ran. A graph's update pass keeps its staged
arguments, hasher and recording in the graph and reuses them, so after the first update it allocates nothing; a recording that
kept no values holds no allocation for them (`Frozen` is an `Option`).

**Tests.** `tests/cuda_launch_alloc.rs` counts every allocation of the process: 200 launches of a reused `Args` and 200 updates
with replays allocate 0, and a span around a 2e9-cycle kernel reads `None` at once, then its duration, and its slot is freed.
`tests/fake_streams.rs` pins the span ring on the fake backend, `src/args.rs` the in-place API.

## `Join` removed: fan-in is a count on the shared object (2026-10-29)

**What.** `euhedral-graph`'s `Join`, `Part`, `Parts` and `Round` are gone (**breaking**), with `tests/join_alloc.rs` and
the `join::loom` CI step.

**Why.** A fan-in needs nothing more than a counter the branches share. Java's `Join` is 49 lines (`pending`, the first
failure, a continuation); the Rust one had grown to 578 lines of value slots, move-only part tokens, rounds and re-arming.
Each of those is already given elsewhere: the frame lifecycle runs `do_finally` exactly once whether the frame finished
or was killed, so it is the arrival and needs no token; results belong in fields of the object the branches share;
re-arming is one store of the count before the branches are published.

**How to use it.** Put `pending: AtomicU32` and the result fields on the shared object (a record, a pair, a lease).
Store the branch count before publishing the branches. Each branch writes its field, then
`if pending.fetch_sub(1, Ordering::AcqRel) == 1 { /* run the next step */ }` where its frame ends. The read-modify-write
chain makes every branch's write visible to the last one, as an `Arc`'s last drop sees every earlier write.

**Tests.** `tests/credit_graph.rs`' pool lease is now such a count (`Lease`: the item's drop is its retirement end, the
staged item's drop its sent-or-dropped end), and the test no longer takes a `Mutex` around the lease's parts.

## Sequencer on Java's terms: any thread offers, the order grows, the entry is the caller's (2026-10-29)

**What.** `Sequencer<E: Entry>` is Java's `Sequencer` again. **Breaking:** `Registrar`, the fixed ring with its capacity
and `register` returning `None` are gone.
- The order is a growing multi-producer queue: `offer(entry)` from any thread, never refused (`MpscQueue`, whose chunks
  are recycled).
- The entry is the caller's own object and carries `Entry::ready`; the sequencer allocates nothing for it. `Progress` is
  the readiness word an entry embeds (pending, ready or abandoned; an abandoned entry is ready and concludes with
  nothing; its owner abandons it when it dies, or the order waits for it, and only a `Slot` does that by itself when it
  is dropped). A caller that pools its entries allocates nothing
  on the whole path (`tests/sequencer_alloc.rs`: 0 allocations over 20 000 rounds after warm-up).
- `drain()` is unchanged: the work-in-progress count, the `missed` loop, and a panic in the conclusion is the entry's own
  (the entries behind it still conclude; the first panic resumes on the draining thread once the drain ended). The
  conclusion takes `&E` and the entry is polled after it, as Java's `finally`.
- For callers without an entry type: `Ticket<T>` (an entry that carries a value), `Slot<T>` (its holder's handle: complete
  it, abandon it, or drop it), `Sequencer::ordered(emit)` and `register()`, which allocates the ticket.

**Why.** The ring needed one registering thread (a `Registrar` that is not `Clone`), so a consumer that admits from more
than one thread put a lock around it (`tests/credit_graph.rs`), and a full ring refused. Java's order is a queue any
thread offers to, and its entry is the caller's.

**Tests.** The reference ports, growth to 100 000 entries, offers from four threads, the caller's own entry type, loom
models of an offer racing a drain, two completions racing, and a dropped slot racing a completion (each fails if the
`missed` loop is removed; the order queue is not modelled).

## Placement policy (2026-10-29)

**What.**
- `ControlPlaneLattice::set_placement_policy(policy)`: one callback (not a registry) that runs first on every frame the
  lattice routes, before the shard and the core are chosen. It sees the frame and `&CpuSet`, the CPUs the lattice routes
  with now, and says where the frame goes by setting its origin and a cache-local routing policy; the routing that
  follows honours them. **The policy returns a `bool`: `true` when it placed the frame.** A lattice always has a policy:
  until one is set, it is a function that places nothing and returns `false`. It can be set only before the lattice
  starts (`LatticeError::Running` once started, `LatticeError::Closed` once closed, since a close returns while frames it
  admitted may still be winding down); a later call before the start replaces the earlier one. The policy is a plain
  field of the controller vertex, written before any source is ingested, so a frame reads it with no atomic and no view;
  the start, which every ingest follows, is what makes the write visible to the threads that read it.
- **The pull path.** A worker's pull from a source takes frames without the lattice's routing, so the interceptor's pull
  wraps the consumer the fragment passes in: each frame the source hands over is run through the policy. A frame the
  policy placed (it returned `true`) on a core other than the puller's, and kept there (a cache-local or socket-local frame whose origin the
  puller does not match), goes through the interceptor's push, the routing, which honours the origin; every other frame
  reaches the fragment's consumer on the core it is already on. The pull runs inside one read of the routing view
  (`Placement::within`), so a worker reads the CPUs once per pull, with no read-modify-write on anything
  shared. Where the puller runs is the (core, socket) its fragment recorded when it registered
  (`UpstreamRegistry::set_worker_location`); a thread that did not say routes every frame the policy placed. The wrapper
  is a stack closure. Ordered frames stop the fragment's pull before they reach its consumer, as before.
- **Concurrency.** The policy is `Fn + Send + Sync + 'static`, never `FnMut`: it runs on the frame path, from every
  thread that routes frames, at the same time. It must be re-entrant, take no lock, not allocate and not block; what it
  reads is the caller's to make safe to read from many threads.
- **The CPU set** is passed by reference, from the lattice's current routing snapshot, not by value: `CpuSet` is
  vector-backed, so a clone per frame would allocate on the frame path. The snapshot is a cell of the registry, republished
  when the effective topology changes, and the policy reads it from the thread's view with no lock.
- `PlacementPicker` implements the common policy (it returns `true` when it set an origin): a predicate on the frame chooses CPU set A or B; the chosen set is
  intersected with the lattice's; the nth CPU of the intersection is picked by `unsigned_multiply_high(routing_hash,
  count)`, and the frame's origin becomes that CPU, cache-local. No lock, no allocation (`CpuSet::intersection_len` and
  `nth_of_intersection` work word by word). A frame whose chosen set shares no CPU with the lattice's keeps its origin.
- `TopologyMapper::effective_cpus()`: the effective CPU set, public.
- `LatticeVertex::with_placement` / `flow_control::Placement`: the hook a vertex runs before its routing function.
  `set_policy` and `LatticeVertex::set_placement_policy` are `unsafe`: the caller guarantees nothing reads while they run.

**Limit.** The routing honours the origin only while the origin's core is active; during a rebalance, or after a clone failed to
start, a frame placed on an inactive core falls back to a hash, which can leave the chosen set. The policy chooses among the
CPUs the lattice reports as effective, not among those of cores that run a clone (publishing the latter would need the
shards to tell the lattice when a core starts or stops, which is not small and is left out).

**Cost.** Every lattice has a policy (the default places nothing), but the vertex keeps a plain `custom` flag, written with
the policy before the start: while it is false a push and a pull skip everything placement-related (no policy call, no read of
the view, no wrapper around the pull's consumer), and cost that one load. With a policy of its own set, a light reader (an
unregistered producer thread) pays one reference-count pair more per push, for the CPU set, and one per pull; a worker pays no
read-modify-write on anything shared. Measured with the high-contention benchmark (23 sources, 31 workers, `system-run
--system`, interleaved): before the flag, with the default policy always run, the head below this change gave 437, 434, 436
million ops/s and the default policy 394, 412, 410 (about 6% lower). After the flag, one interleaved round gave 420 for the head
below, 443 with no policy set and 418 with a policy that returns `false` (`--trivial-placement`); the remaining rounds were not
run, so the no-policy difference from the head below is still to be measured with three runs each.

**Java.** None of this exists in Java (frames are routed by hash and routing policy only); there is nothing to mirror.

**Tests.** The policy is settable only before the start (and refused after a close); it runs first and sees the unrouted frame and the effective CPUs;
frames land on the picked core; long calls land in set A and ordered lanes never do while every core is active; eight threads route at once;
placing allocates nothing (`tests/placement_alloc.rs`: the picker, and the policy read from a registered and from a light
reader).

## Lane source gaps from the first consumer (2026-10-29)

**What.**
- Teardown order. `LaneSubmit::quiesce` (default empty; the CUDA stream synchronizes) and `LaneState::close(&mut self,
  raw: &dyn Any)` (default empty) run when a lane source drops: quiesce the submitter, close the state against the
  submitter's raw handle (`LaneSubmit::Raw` is now `Copy + 'static`), drop the state, then drop the submitter. A state
  that holds device resources releases them while the stream still exists.
- `LaneSource::request` no longer allocates: `LaneSource::with_bound` sizes the waiting, armed, ready and scratch queues
  for a bound (`new` uses `DEFAULT_BOUND`, 1024).
- `euhedral_memory::cuda::StreamCopier::on_stream` (unsafe) queues its copies on a stream the caller made, so they order
  with the caller's other work on it; the copier never synchronizes or destroys that stream.
- Pitched copies: `Copier::start_pitched(from, to, PitchedCopy { src, src_pitch, dst, dst_pitch, row_bytes, rows })`
  copies rows between layouts with their own row pitches (padded 2D buffers). The default refuses; `HostCopier` copies
  row by row; `StreamCopier` issues one `cuMemcpy2DAsync`.

**Why.** The first consumer of lane sources dropped a state that owned device memory after its stream was gone, grew
the source's queues on the request path, and had to copy padded 2D buffers row by row.

**Semantics.** A pitch shorter than the row is refused before any copy starts.

## Queue fidelity, step 1: the audit and the first weakening (2026-10-29)

**What.** `mp_reserve` reads the producer's tail chunk with a relaxed load (Java reads it plain); the acquire load of the
tail that precedes it already orders it after the resizing producer's store. The field-by-field audit of the queues
against Java is in the pull request; the remaining rows are not changed here.
- `ChunkPool` is a wait-free single-producer single-consumer ring of chunk pointers (Java's `ChunkAllocator`), where it was
  a try-lock stack: the queue's consumer retires chunks into it, the growing producer takes them out, and neither waits.
- `StopWatch` counts its skipped pairs down instead of dividing a running count by the interval: the common start is a
  compare and a decrement.
- Benchmark: `--pooled` frames come from, and return to, the pool of the thread that runs them, the nearest Rust has to
  Java's sink re-pushing one array (a frame crosses no core between two uses).
- Other repos' names are gone from doc comments and READMEs; the behaviour is described instead.
- Benchmark: `--poll-spins N` sets how many spins the harness thread makes between two sums of the completion counter
  (default 32, upstream's). Each sum reads every worker's counter line (`perf c2c`: the harness thread is the loader of
  the hottest shared lines, 95 to 97% of their loads); at 1024 spins or more throughput is 5% higher (447, 443, 449 M
  against 424, 422, 424 M at 32, interleaved, same session).
- A loom model of the `ChunkPool` ring: one freeing side and one allocating side lose and duplicate no chunk, and the freeing
  side's writes are visible to the taker (weakening the tail store to `Relaxed` makes it fail).

## High-contention throughput benchmark (2026-10-29)

**What.** A new workspace member, `euhedral-benchmarks`, with the binary `high_contention_throughput`: the average time
and throughput of a lattice that many sources feed with no-op frames.

**Why.** An end-to-end figure for the control plane, to check each change of the hot path against.

**How.** `cargo run --release -p euhedral-benchmarks --bin high_contention_throughput` (see the crate's README for the
flags and `EUHEDRAL_HCT_SOURCES`).

**Semantics.** One frame in 64 is timed from its source handing it out to a worker executing it, and each iteration and the summary report the latency quantiles P0, P25, P50, P90, P99 and P100 (`--no-latency` turns it off). 3 forks (processes) of 3 warm-up iterations of 3 s and 5 measured iterations of 5 s; one invocation
waits for 32,000,000 completions. The harness thread has a core of its own. The output is one line per iteration and a
summary of the mean and standard deviation of the measured iterations.

The repeating source holds its frame queue's consumer and its banked demand in a `SourceCell`: the lattice serializes a
source's `request` and `pull`, so they are plain state of whoever is inside, and the queue the finished frames return
to is multi-producer, single-consumer (no per-frame consumer lock; one claim per call). Java's sink re-pushes a fixed
array and takes nothing back; a Rust frame cannot be aliased, so the return path is a harness cost with no Java
counterpart.

The completion counter has one cell per CPU id (a `PaddedLongAdder` with Java's `(cpus, true, true)` options: checked
indexes and each cell padded to two cache lines). A worker is pinned to its own CPU, so its cell has one writer and
finishing a frame is a load and a store; the CPU is read once per worker thread, from its affinity, and cached. A thread
that shares its CPU with another, runs on no worker CPU, or cannot learn its CPU (a platform that does not pin) takes a
shared cell by arrival order with a `fetch_add` and says so once on stderr. The latency recorders follow the same
cells. The harness thread never counts. Java counts with `getAndAdd`; the plain store on a cell with one writer is a
deviation the user asked for. A claimed cell is never released: a tally lives for one fork. The latency measured is from
the source handing a frame out to a worker starting it, and excludes the recycle path.

**Tests.** The harness-core selection, the worker CPU set, the completion target and its bounded wait, the sources
default, the output lines, and a smoke run of a fork with a tiny target on a real lattice.

## Fan-in without locks: one-shot, sequencer, lake; `Latch` removed (2026-10-29)

**What.**
- `one_shot` / `OneShotSender` / `OneShotReceiver` / `RecvError` (`euhedral-data-structures::sync`): Java's
  `CompletableFuture` for one result. The sender writes the value and publishes it with one release store; the receiver
  checks with `try_take` and `is_set`. A sender dropped without sending abandons the hand-off. **Nothing waits:** there
  is no blocking receive, no park and no wake.
- `PipelineRunner::submit`, `submit_seeded` and `submit_on` (audit C14) return `OneShotReceiver<Outcome>` instead of
  an `mpsc::Receiver` (**breaking**): poll with `try_take()` (`Ok(None)` while the chain runs).
- **`Latch`, `LatchSetter` and `LatchWaiter` are removed** (**breaking**; G5). A latch let the main thread block until
  the lattice's work was done; the main thread can check on it periodically instead, with a one-shot. It was the last
  blocking call in `euhedral-graph`.
- `Sequencer` (G6) is Java's: a ring of cells indexed by sequence number, each with a ready state word, and the thread
  that raises the work-in-progress count from zero concludes the ready prefix. **Breaking:** `Sequencer::new(capacity,
  emit)` returns the sequencer with its one `Registrar` (not `Clone`; `register(&mut self)` returns `None` while
  `capacity` slots are unreleased). A registration allocates nothing and takes no read-modify-write; the registrar
  keeps the order, so registration is by one thread at a time. A slot still holds an `Arc` of the sequencer.
- `Lake` (G7-G9): the attached set is a cell of the lattice's registry; `offer` and `admit` read it from the calling
  thread's view (a producer thread that offers every frame calls `register_reader` once, to hold the set and read it
  with no reference-count update). Attach and detach run under a lifecycle lock off the hot scope. The idle watch's downstream
  is a `DownstreamSlot`. `ControlPlaneLattice::registry()` is new.
- Lane sources and `Join` (G16, G17; barriers, not locks): `LaneSource::request` banks demand with one release
  `fetch_add` (and spends unbounded demand with none) and sets its wake flag with a release store, where it did
  three sequentially consistent read-modify-writes per call. `euhedral-data-structures` now builds the loom crate as a
  dependency under `--cfg loom` (the graph's join models run again).
- **`Join` API change (breaking).** A part is a move-only token: `Join::reset`, `Round::rearm`, `Join::once` (was
  `Join::new`) and the unsafe `Join::arm_owned` return the round's `Parts`, an iterator of `Part`s;
  `Part::arrive(value)` and `Part::abandon()` consume a part, and dropping one abandons. `Join::arrive(index, value)`
  and `Join::abandon(index)` are gone. A part ends once because it is consumed, so a double arrival does not compile,
  and the debug-only `closed` flag and the range check are gone; an arrival stays one `fetch_sub(AcqRel)`. A killed
  unit drops its parts and the round completes with `None`s. `Join::with_capacity` returns an `Arc<Join>` (a part holds
  its join, because there is no collector to keep it alive). `Join::discard_round(&mut self)` (for an `Arc::get_mut`
  owner), `Join::arm_owned` (unsafe: only the caller knows that no part of the old round will end) and `Join::is_idle`
  remain; `Join::reset` keeps its check. Reason: the earlier contract ("each part ends exactly once") was undefined
  behaviour reachable from safe code.

- `HOT_FIX_TAGS` loses C14, G5, G6 and G7 and lists 35.

**Why.** An outcome crossed a channel whose waker took a mutex on the worker that finished the chain; a latch took a
mutex per set; the sequencer took a mutex per registration, completion and released slot; and every offer to a lake
took the read lock of its generation and cloned its `Arc`. Locking is a failure of the dependency chain, and a frame's
path should hit no memory barrier.

**How.**
- `let mut outcome = runner.submit(x)?; ... outcome.try_take()` from the thread that wants the result, on its own
  schedule (a short sleep between checks is fine outside the lattice).
- A frame that hands a value to the main thread holds an `OneShotSender` and `send`s; the main thread checks `is_set`.
- A lake is used as before; its `offer` takes no lock while a set is attached.

**Semantics.**
- A one-shot has one receiver and one value. `try_take` returns the value once; a later call reports
  `RecvError::Abandoned`; `is_set` stays true after the take.
- The sequencer's drain is one thread at a time; a completion that arrives during a drain makes it look again. A
  panic in `emit` does not stop the slots behind it and resumes on the releasing thread once the drain ended. The
  `ready` flag is stored with release and loaded with acquire; the work-in-progress count is the only read-modify-write
  (the claim).
- A lake that finished, or an attach that returns the set that just refused a frame, hands the frame back. A set
  detached while an offer was on its way stays allocated until the offer has passed.
- The lake's watch stores the time a unit ended before it lowers the count, and reads the count before the time.

**Tests.** `send_before_take_and_take_before_send_both_deliver`, `a_dropped_sender_abandons`,
`ten_thousand_pairs_across_two_threads_each_deliver_once`, `loom_try_take_never_sees_a_value_before_it_is_complete`,
`outcomes_of_1000_chains_from_4_submitters_each_arrive_once`,
`registrations_from_4_threads_complete_in_reverse_and_emit_in_order`, `an_emit_that_panics_does_not_stop_the_ones_behind_it`,
`offers_racing_an_idle_detach_land_in_exactly_one_set`, `offers_on_an_attached_set_take_no_lock`,
`an_attached_for_life_lake_never_detaches`, `offers_from_8_threads_racing_complete_finish_every_admitted_unit`.

## Routing, cache and edges without locks (2026-10-29)

**What.**
- A lattice's changing state lives in **cells** of its `UpstreamRegistry` (`registry.cell::<T>()`, `set_cell`,
  `set_cell_if`, `cell_value`): the writer keeps the current value under a lifecycle lock and sends it, through a queue
  (`MpscQueue`), to the mailbox of every registered reader (`register_reader`, called by `register` for a worker). A
  worker drains its mailbox in one batch at the start of each cycle (`refresh_view`) and at a read, and applies the
  values to a view only it reads (`with_view(|view| view.get(&cell))`). A frame reads worker-owned state: no lock, no
  atomic read-modify-write, no barrier instruction. No reader locks: a thread that reads without registering gets a
  light mailbox on its first read (through the same queue) and withdraws it when it exits; its view holds weak
  references, upgraded for the length of one call (one reference-count update), so an idle thread never keeps a replaced
  value alive.
- Reclamation is `Arc`: a worker's view holds a replaced value until it drains (at its next cycle or read); a thread
  that exits drops its view, and the last holder to let go of a value drops it.
- `ControlPlaneCache` partitions (audit C4) are `ClaimCell`s, Java's `pLocks`: a consumer that finds a partition held
  passes it over, as before, with no mutex.
- `CacheDirectory` slots (C5) are cells of weak references: a steal reads one from its view with no lock.
- `LatticeVertex` routing (C6, C7): the routing generation is a cell of `Arc<RoutingState>`; a push reads it from the
  worker's view. The generation's downstreams are released from the `Drop` of the state, by whichever holder lets go of
  it last. Java's reader count (`admission`) is not needed: a push takes no count, and neither does it wait for a
  retirement. `routing_state()` and `RouteGuard` give way to `with_routing_state(|state| ..)`.
- `UpstreamInterceptor::request` names its vertex for the call, so the source's pushes inside it take no reference of
  their own. The drain flag and the edge's closed flag on the request and pull path are `Relaxed` (Java `getOpaque`).
- `LatticeEdge` (C8, C9): the downstream is a `SetOnce` and the parent a cell; neither read takes a lock. A receiver
  added to a closed edge is told `on_complete`, once, whether the edge took it or refused it.
- `HOT_FIX_TAGS` loses C4 to C9 and lists 39.

**Why.** Every frame a source pushes through the lattice crossed two vertex routing locks and two edge downstream
locks, each with a reference-count update on a line every worker shares; every steal attempt took a directory lock and
every cache take a partition mutex. Java has none of them: it reads the routing state, the downstream and the parent
with volatile loads and claims a partition with a compare-and-set. Rust has no collector to keep a replaced value
alive for a late reader, so a queue carries each replacement to the threads that read it, and they drop their copy when
they drain.

**How.**
- Read a routing generation with `vertex.with_routing_state(|state| ..)`.
- A long-lived thread that reads cells on every frame outside a worker's cycle calls `registry.register_reader()` once,
  to hold the values and read with no reference-count update.

**Semantics.**
- A remap reaches a worker at its next read or cycle; a frame in flight finishes on the generation it began with
  (nested reads do not drain). A dropped vertex clears its cell.
- **Retirement timing (deviation from Java).** A retired generation's downstreams are released when the last view
  holding it lets go: for each worker, at its next cycle or read. Java releases them when the last push that counted
  against the state ends. Category: missing Rust equivalent (there is no per-push count, which is what the views remove
  from the frame path); the delay is bounded by a worker's cycle and its timed parks.
- **Retirements never wait on a frame path (deviation from Java).** When the last holder is a reader letting go (a
  worker draining, or a light reader ending a read: a producer, another lattice's worker), `release_generation` hands the
  deferred retirements to a thread of its own (a worker that is a generation's last holder takes the book lock, allocates
  and hands off or spawns: per generation, not per frame); the writer's own drop on a lifecycle thread runs them inline; Java runs them on the last
  reader, where `closeClone` waits for the clone's workers, and for the clone's own worker that is a wait on itself.
  Category: Java bug against the frame-path rule.
- **Cost per push, exactly.** Inside the interceptor's `request` the routing state is read from the view: a worker pays no
  read-modify-write, a light reader one reference-count pair (the state's upgrade). Outside a request every push also
  upgrades the interceptor's `Weak` of its vertex, one more pair for any thread (a worker one, a light reader two).
- A dropped vertex runs the retirements still waiting for a generation to be released, on a thread of their own: the release
  of a generation needs the vertex, so nothing else would run them (a clone removed by a rebalance and closed by such a
  retirement would otherwise live, with its pinned worker, for the life of the process). No frame can route through a
  dropped vertex, so nothing is left to wait for.
- Cells are freed: a dropped `Cell` returns its id to the registry and tells every reader to forget its value, so
  rebalances no longer grow the store and every view. Each id carries a reuse epoch (in the `Cell`, the updates and the
  views): a read in progress cannot drain, so its view may still hold the dead cell's value for a recycled id, and a read
  whose epoch does not match the cell's reads the value under the lock instead. The same fallback serves a light read
  whose reader the writer dropped for a backed-up mailbox. A light reader whose mailbox holds more than 1024 updates (a
  thread that read once and never again) is dropped by the writer and registers again at its next read. Lifecycle code
  reads `LatticeEdge::parent()` under the lock and does not become a reader.
- `euhedral_hardware_utils::affinity::PinnedThreadExecutor::get_or_create_within` waits (up to a timeout) for a closed
  executor's tasks to end where `get_or_create` refuses at once with `ClosedWithActiveTasks`; building a fragment or
  placing a clone uses it, because closing an executor returns before its workers have wound down.
- The downstream of an edge stays allocated until the edge drops. A cache stays visible until it closes, and a
  stealer that found one holds it for the steal, so a closed cache lives until its last stealer lets go.

**Tests.** The cell and view tests in `flow_control::views`; `stealers_racing_a_greedy_owner_never_take_an_ordered_frame`,
`a_stealer_skips_a_claimed_partition_without_waiting`, `a_cache_closed_while_stolen_from_lives_for_the_steal_and_its_slot_reference_is_reclaimed`,
`pushes_racing_remaps_reach_only_validated_downstreams`,
`the_last_reader_of_a_retired_generation_closes_its_dropped_downstreams_once`,
`a_panicking_routing_function_gives_its_count_back`, `close_while_pushing_finishes_or_delivers_every_frame`,
`a_closed_edge_refuses_a_new_downstream`, `attaches_racing_a_close_tell_the_receiver_exactly_once`,
`set_parent_with_the_same_parent_stores_nothing`. The concurrency tests run under Miri with many seeds (the `miri` CI
job).

## The hot source and the fragment's output without locks (2026-10-29)

**What.**
- `LatticeHotSource` (audit C1, C10):
  - `before_each` and `after_each` take `Fn + Send + Sync` hooks, set when the source is built and called without a lock
    (**breaking**: they took `FnMut + Send`);
  - the downstream is one atomic word (Java keeps two, `complete` and `downstream`): null while open with no receiver,
    a link while one is attached, and a `COMPLETE` tag once completed. `accept` reads it (`Acquire`), runs the
    before-hook, reads it again, pushes and runs the after-hook;
  - `add_downstream` is a `SeqCst` compare-and-set loop that installs over null or `COMPLETE` and refuses over a
    link, `complete` is `swap(COMPLETE)`, and the receiver it removed hears `on_complete` once. Racing `complete`
    and `add_downstream` therefore never leave a receiver untold or tell a live one;
  - the after-hook follows every before-hook that returned, also when the push panics; a before-hook that panics
    finishes the frame with an error.
- `StopWatch` (C2): plain fields, `start` and `stop` take `&mut self`, as Java's watch is plain state of one thread.
  `StopWatch` is still `Clone`.
- `BodyCost` (C3): plain fields owned by the worker's decision tree; `record`, `calibrate`, `reset` and the new
  `timed` take `&mut self`. The worker times its own pushes with `BodyCost::timed` (a guard that records also when the
  push panics) instead of a pair of hooks sharing an `Arc<StopWatch>`, so the fragment's output carries no hooks.
  Another thread reads a snapshot, `BodyCostView`, that the owner publishes once per completed window of 32 samples
  and on reset; `ControlPlaneFragment::body_cost_ns()` returns it (`None` before the first full window).
- `HOT_FIX_TAGS` loses C1, C2, C3 and C10 and lists 45.

**Why.** The fragment's output runs for every frame its worker runs. Its two hooks shared a `StopWatch` behind a
mutex, took a second mutex per sampled frame for the body cost, and the source read its downstream under a read lock.
Java has none of that: the hooks are final fields, the stop watch and cost window are plain fields of the one worker,
and the downstream is read with an opaque load. The first Rust design kept the watch and window as relaxed atomics
because two hooks shared them; the worker times its own pushes instead, so both are plain.

**How.**
- Build a hot source with `LatticeHotSource::new().before_each(|frame| ..).after_each(|| ..)`; hooks that count or time
  use atomics (a hot source may have several pushers).
- State one thread owns needs no hook: the fragment's worker times its pushes with `BodyCost::timed`.

**Semantics.**
- Every receiver a source installed stays alive until the source drops (Java's collector keeps a detached receiver for
  a pusher still holding it). The source holds each in a link; a removed link is pushed onto a stack that only grows
  and is freed with the source. A source attached `k` times holds `k` retired receivers, and what they own, until it
  drops. No lifecycle call takes a lock.
- `accept` finishes the frame with an error when the source is complete or has no downstream, also when the
  before-hook completes it; the after-hook runs whenever the before-hook returned.
- A reopened source (`complete` then `add_downstream`) takes the new receiver; a second `add_downstream` on a live
  source is told `AlreadyAttached` and the first is kept. Racing attaches install exactly one.
- A `StopWatch` serves one thread, as Java's does; `&mut self` says so.
- `BodyCostView::publish` runs once per window (every 8192 frames at the default interval) and on reset, never per
  sample.

**Tests.** `hooks_run_around_each_push_from_one_pusher`, `complete_while_accepting_never_frees_the_receiver_in_use`,
`a_complete_source_reopens_with_a_new_receiver`, `complete_tells_the_old_receiver_on_complete_once`,
`racing_attaches_install_one_receiver_and_refuse_the_rest`,
`attaching_and_completing_from_many_threads_leaves_every_receiver_told_at_most_once`,
`dropping_the_source_drops_every_receiver_it_kept`,
`a_source_completed_by_its_before_hook_fails_the_frame_and_runs_the_after_hook`,
`attach_racing_complete_tells_every_receiver_exactly_once`, `the_after_hook_runs_when_the_push_panics`,
`a_panicking_before_hook_fails_the_frame_and_the_panic_goes_on`, `a_stop_watch_times_one_call_in_256`,
`the_estimate_follows_expensive_and_cheap_windows`, `the_policy_times_a_sample_of_bodies`. They run under Miri with many seeds (the `miri` CI job).

## Lock-free sources and claims (2026-10-29)

**What.**
- `euhedral_data_structures::sync`: `ClaimCell<T>` and `ClaimGuard`. `try_claim` is a `SeqCst` compare-and-set that
  returns `None` instead of waiting; dropping the guard releases with a release store, and
  `ClaimGuard::release_seq_cst` releases with a `SeqCst` store and a `SeqCst` fence, for a holder that reads other state
  next (its "request pending" flag, the queue's emptiness).
- Ingest (`QueueIngestSink`, `ArrayIngestSink`, `PipelineRunner`, `SingleUseSource`; audit C11-C13):
  - the receiver is a `DownstreamSlot` and the demand a padded atomic with Java's saturating `accumulate`; a source that
    is complete, has no receiver or has no demand refuses `request` and `pull` at once, and a `request` with no receiver
    banks nothing;
  - the queue's consumer is a `ClaimCell`, Java's `draining` flag. `pull`, the request drain and `discard_queued` each try
    it and never wait. A request that finds it held leaves `request_pending` (a wakeup, not demand), and the holder
    serves it after releasing;
  - `QueueIngestSink::clear` no longer waits for a running drain: it sets `clear_requested` and takes the claim if it is
    free; the holder applies the request as it lets go. A frame is cancelled exactly once either way;
  - the kill switch of a `PipelineRunner` is written and read `SeqCst`;
  - dropping a queue source cancels every frame still queued;
  - `SingleUseSource` takes its frame with a compare-and-set (`pull`, `request` and `complete` each try it). `complete`
    cancels an untaken frame, a completed source delivers nothing to a later `pull`, a `pull` whose stop condition
    matches the frame gives it back, and a frame nobody took is cancelled when the source drops.
- `euhedral-graph`: `Completions` (G1-G3) holds its poll state in a `SourceCell` (state the holder mutates) that `pull`,
  `request` and a late registration's sweep each try to enter. A `request` that finds it held banks its demand and leaves a wakeup, and a sweep that
  finds it held sets `sweep_pending`; the holder serves both after it releases. The lane pool is a fixed `Arc` that lives
  as long as the source (a marker is reached when its lane says so, also after `complete`), and the downstream is a
  `DownstreamSlot`. `complete` touches no poll state. Dropping the source, a sweep and a refused registration finish (`do_finally`) what
  they cancel, except a registration whose marker its lane has still not reached: that frame is leaked (`mem::forget`,
  as an I/O ring leaks in-flight buffers) and counted in `Completions::leaked_unreached()`, because the device may
  still use what the frame holds. `pending()` is decremented as each frame is handed to the consumer, and
  `demand` as each is pushed, so a consumer or downstream that panics leaves both exact.
- `euhedral-io`: the `AsyncIo` front (I1, I2) keeps the continuations a pull's `stop` held back in a `SourceCell` and its
  downstream in a `DownstreamSlot`; a `request` banks its demand with the same wakeup. The engines lock their tables
  through a `lock!` macro (the function it replaces named the lock type).
- State one thread owns is plain, or a load and a store, instead of a read-modify-write:
  - `Histogram::record_owned` records with plain loads and stores for a histogram with one recording thread at a time
    (`record` stays for any number of threads). A worker's service-time and throughput summaries, `Completions`'
    lateness (recorded under the poll claim) use it;
  - a worker's frame count and its in-progress count change by a load and a release store (the worker is the only
    writer; other threads read);
  - a pipeline's seed counter, drawn by the one owner of its frame manager, is a load and a store.
- `HOT_FIX_TAGS` loses 8 ids (C11, C12, C13, G1, G2, G3, I1, I2) and lists 49. The ratchet also counts the engines' `lock!(` call sites per file (5 in `uring.rs`, 31 in `win/mod.rs`), so the macro cannot hide a new lock.

**Why.** A source's `request` and `pull` are serialized by the lattice, and its lifecycle calls (`complete`, `clear`,
kill) arrive from any thread. None of that needs a lock: the lifecycle calls set atomics, the thread that holds the
source applies them, and a thread that finds the source held leaves a wakeup the holder serves.

**How.** A source keeps its consumer or poll state in a `ClaimCell` (or its worker-only state in a `SourceCell`), calls
`try_claim` and returns when it gets `None`, and after releasing re-reads the flags a refused caller sets before it tried
(`request_pending`, `sweep_pending`, `clear_requested`).

**Semantics.**
- `QueueIngestSink::clear` returns at once; the frames are cancelled by the caller if the queue was free, otherwise by
  the drain that held it, before that drain returns.
- A refused `request` is never lost. It banks its demand and stores `request_pending` (`SeqCst`) before it tries the
  claim; every holder, whatever it was doing (a pull, a request drain, a `clear`, a `discard_queued`, a sweep), ends
  with one tail that re-reads the flag after a `SeqCst` release and serves the request. The holder takes the flag with
  one `swap(false)`, which synchronizes with the store that set it, so it reads the banked demand with the flag (a
  plain store of `false` could overwrite a racing request's and read older demand on weakly ordered hardware). The
  same holds for `sweep_pending` and `clear_requested`.
- `Completions::pull` and `AsyncIo::pull` return 0 when another poll is inside; a panicking consumer still lets the
  poll serve what was refused. A panic while cancelling frames (`clear`, `discard_queued`) is raised after the rest
  were cancelled and the tail ran. A panicking stop condition or consumer ends a `SingleUseSource`'s frame and
  completes the source.
- Rule for the two cells: a `SourceCell` wherever the claim guards state the holder mutates (`Completions`' poll, the
  `AsyncIo` front's held frames); a `ClaimCell` where the claim guards no state of its own (the ingest queue's
  consumer role handle, Java's `draining` flag).
- `Completions` holds its lanes until its last owner drops it, not from `complete`.

**Tests.** `ClaimCell`: `a_second_claim_fails_while_the_first_is_held`, `a_released_claim_can_be_taken_again`,
`claims_from_8_threads_never_overlap`, `writes_under_one_claim_are_seen_by_the_next`, the wakeup test, and the `loom`
model `loom_two_claimers_exclude_each_other_and_see_prior_writes`
(`RUSTFLAGS="--cfg loom" cargo test -p euhedral-data-structures --release --lib sync::claim_cell::loom`). Ingest:
`a_request_while_a_pull_holds_the_queue_is_served_when_the_pull_releases`, `request_pushes_no_more_than_the_banked_demand`,
`a_source_driven_only_by_request_delivers_every_frame`, `a_publish_after_close_is_discarded_by_someone`,
`frames_queued_when_the_source_drops_are_finished`, `clear_racing_a_pull_discards_every_frame_once`,
`a_frame_is_delivered_or_cancelled_exactly_once`, `a_completed_source_delivers_nothing_to_a_later_pull`. Completions:
`registrations_racing_complete_are_each_cancelled_or_emitted_once`, `a_request_while_another_thread_polls_returns_at_once`,
`a_sweep_that_finds_the_poll_held_is_run_by_the_holder_when_it_lets_go`,
`a_request_refused_by_a_clear_holder_is_served`, `a_panicking_cancel_does_not_stop_the_clear_or_wedge_the_queue`,
`a_marker_registration_racing_complete_on_an_unreached_lane_is_not_emitted`. `AsyncIo`:
`a_request_only_lattice_delivers_every_completion`,
`a_request_while_a_pull_holds_the_front_returns_at_once_and_is_served_after`.

## Hot-path guard rails (2026-10-29)

**What.**
- `euhedral_data_structures::sync`: `LifecycleMutex<T>` and `LifecycleRwLock<T>` (locks for start, stop and rebalance
  state; they ignore poison) and `HotScope` (`enter`, `leave`, `active`), the debug check that keeps them off the hot
  path.
- A workspace `clippy.toml` (and the same entries in the `euhedral-graph`, `euhedral-io` and `euhedral-gpu`
  configurations) lists the standard lock types (`Mutex`, `RwLock`, `Condvar`, `Barrier`, the `mpsc` endpoints) and the
  calls that park, sleep, yield or spin.
- Every lifecycle lock of the audit (worker slots, fragment and lattice start/stop/close state, the registry, the
  pinned executors, the monitor's poller, the lake's retiring generations and idle watch, the driver and compiler
  handles) is a `LifecycleMutex` or `LifecycleRwLock`.
- Every hot-path lock the audit lists is tagged `HOT-FIX(<id>)` at its field and at each use the lint reports: 57
  ids (the audit's findings C1-C14, C16-C20, G1-G3, G5-G7, G10-G15, I1-I15, H1-H7, M1, and the source-contract markers
  S1, S2 and S6a). `euhedral-core/tests/hot_fix_ratchet.rs` lists the ids with the number of places each is used and
  checks each against a row of the audit. It also checks that every `allow` of a disallowed type or call in the library
  sources begins its reason with a listed `HOT-FIX(<id>)`, a `LIFECYCLE(<id>)` that is a row of the audit, or (for a
  call) `JAVA-BACKOFF`, and it refuses a type alias of a lock type. A change that replaces a lock lowers or deletes
  its entry; a reused or new id fails.
- The lint list also names `parking_lot`, `spin` and `lock_api` locks (`allow-invalid`, so an absent crate is fine).
  `Once`, `OnceLock` and `LazyLock` are lifecycle state (C34, H11) and are not listed. CI lints `euhedral-memory` with
  its `cuda` feature.
- `euhedral-hardware-utils` depends on `euhedral-data-structures`, so the layers are: data-structures and hashing,
  hardware-utils, core, graph and io, memory, gpu (`euhedral-gpu/tests/layering.rs`).

**Why.** The hot path (per frame, pull, request, offer, completion and tick) takes no lock. The lint makes a new lock
on it a build failure, the debug check makes a lifecycle lock reached from a frame end the test run, and the ratchet
makes the remaining hot locks a visible, shrinking list.

**How.**
- A new lock for start, stop or rebalance state is a `LifecycleMutex` or `LifecycleRwLock`; `lock()`, `read()` and
  `write()` return the standard guards directly.
- A wait, park, sleep or spin that is part of lifecycle work, or of an upstream back-off, carries
  `#[allow(clippy::disallowed_methods, reason = "LIFECYCLE(<id>)")]` or `reason = "JAVA-BACKOFF"`.
- A lifecycle step that a frame legitimately reaches (the first attach of a lake, the retirement of a routing
  generation, a sink's completion, a lattice's `add_upstream`) starts with `let _cold = HotScope::leave();`.
- Code that runs per frame, pull, request, offer or completion starts with `let _hot = HotScope::enter();`. The worker
  cycle, the upstream queue's `request` and `pull`, `LatticeVertex::try_push`, the cache's `push`, `greedy_while`,
  `poll_while` and steals, the ingest queue's `offer*`, `Lake::offer`, `Completions::add`, `Join` arrivals,
  `Sequencer::register` and `finish`, the stage graph's `arrive`, `run_stage` and `submitted`, `AsyncIo`'s submissions,
  the memory planner's and tier mover's `wake`, `Reaper::reap` and the CUDA retirement callback are covered.
- The process-wide compiler and driver handles (`Nvrtc::shared`, `Driver::shared`) read a `SetOnce` after the first
  load, so a stage that compiles a kernel takes no lock; the first load runs under `HotScope::leave()`.

**Semantics.**
- Release builds carry none of it: `HotScope` does nothing, `active()` is `false`, and the lifecycle locks are the
  standard locks.
- A debug build prints "lifecycle lock taken inside a hot scope, at <file:line>" (the lock call, by `#[track_caller]`)
  and aborts the process when a lifecycle lock is taken while the thread's hot depth is above zero. It aborts because
  the frame runners catch panics: a panic would be reported as the frame's failure and could pass unseen. The depth is
  per thread, scopes nest, and `leave()` suspends all of them until its guard drops. A test that provokes a violation
  installs `HotScope::install_violation_hook` (debug builds; the returned guard restores the previous hook, also when
  the test panics). The hook receives the location and the lock then proceeds. The hook is process-wide, so it keeps
  the locations it expects and forwards the rest to `HotScope::report_default`; the lake test has a test file, and so a
  process, of its own. The default report is written straight to stderr, because the test harness's output capture
  would otherwise swallow it when the process aborts.
  `HotGuard::drop` asserts the depth is above zero.
- The same locks guard the same state in the same places. The lifecycle locks ignore poison; the upstream
  registry's state, which took `lock().unwrap()` and so panicked after a panic in a holder, continues instead, as the
  rest of the lifecycle state already did and as the audit specifies.

**Tests.**
- `sync::lifecycle::tests` (data-structures): the lock outside a scope, the hook receiving each lock call inside one
  (debug), the default report aborting even inside `catch_unwind` (a child process, debug on Unix), `leave` and the
  restored depth, a poisoned lock, `try_lock`.
- `a_worker_cycle_runs_inside_a_hot_scope` (core fragment tests), `a_frame_that_completes_its_sink_does_not_panic` and
  `a_frame_taking_a_lifecycle_lock_through_a_lake_reaches_the_violation_hook` (graph `tests/lake.rs`).
- `hot_fix_ratchet` (core): the tags and their uses equal `HOT_FIX_TAGS` (57 ids), each id is a row of the audit, every
  disallowed `allow` is explained by a tag at the start of its reason, no type alias hides a lock, and the scan finds
  library code after an inline test module.

## GPU lane sources (2026-10-29)

**What.** `euhedral-gpu`:
- `Gpu::open_lanes_at(first, names, options)`: streams for lanes `first..first + n` of a pool built elsewhere
  (`LanePoolBuilder::reserve`). `open_lanes` is the same call at lane 0, with the pool made of the streams' queues (a
  provided method).
- `StreamOptions::priority` (`StreamPriority::{Normal, High}`): `High` is the context's greatest stream priority
  (`cuCtxGetStreamPriorityRange`, `cuStreamCreateWithPriority`). `CudaStream::priority()` reports it
  (`cuStreamGetPriority`); the fake reports `FAKE_NORMAL_PRIORITY` or `FAKE_GREATEST_PRIORITY`.
- `LaneSubmit` for `CudaStream` and `FakeStream` (`Error = GpuError`; `Raw` is the `CUstream`, or the queue id for the fake).
- `euhedral-graph`: `Outcome::Failed(S::Error)` (the item could not do its work: the source calls `failed` and not
  `then`, so no successor is delivered; `Outcome` takes the error type as its second parameter) and
  `LaneMetrics::stranded` (items dropped without `retired` because an item took their retirement).
- `open_lane_sources(gpu, lanes, groups)`: one pool of the device's lanes, its `LaneIntakes` and a `LaneSource` per lane
  (`LaneSpec`, `OpenedLanes`).

**Why.** A lane is a source that owns its stream, so the lattice's claim gives one worker at a time the lane's
submitter. The streams needed to join a pool of several backends, to carry a priority, and to speak the backend-neutral
`LaneSubmit`.

**How.** `open_lane_sources::<_, X, W>(&gpu, vec![LaneSpec { name, options, state }, ..], &[&[LaneId(0), LaneId(1)]])`,
then attach a receiver to each source and deliver work through `opened.intakes`. A pool of several backends: reserve
a range per backend in a `LanePoolBuilder`, `open_lanes_at` at the range's first lane, set each stream's `queue()`, then
`LaneIntakes::new` and `LaneSource::new`.

**Semantics.**
- The CUDA lane array is `Arc<[Option<Arc<LaneRing>>]>` of length `first + n`: the ids below the call's first lane are
  holes. `await_marker` refuses (`Err(Invalid)`) a marker of a lane the call did not open, or under another queue;
  `LaneSubmit::accepts` is the same test, so the lane source hands such a marker to the item (`LaneCx::bridges`).
- `LaneSubmit::mark` maps `Err(Busy)` (a full ring, or a slot an awaiter pins) to `Ok(None)`. `arm_retirement` returns
  the number the stream's retirement queue gives the retirement, which `poll_retired` reports as `Retired::seq`;
  `poll_retired` settles the ticket (`confirm_retired`) and reports the device failure.
- A retirement armed behind a lane that faulted may never get its callback: the work it follows never completes, and a
  drain of the stream's queue sees nothing. So when no callback has arrived and retirements are outstanding,
  `poll_retired` looks at the device once (one `cuEventQuery` of the stream's marker events, at most every millisecond;
  nothing when every marker completed). A query that fails for any reason but "not ready" poisons the device, and the
  next drain reports the outstanding retirements with `POISONED_STATUS`, so the items get `retired` with
  `Poisoned`. A retirement that arrives with status 0 is confirmed with the same query, as Java's `confirmRetired`
  queries the completion event. A retirement armed behind a fault is stranded only if no marker is outstanding on its
  own lane (nothing to query).
- The fake models the device's fault apart from the host's knowledge of it: work behind a fault never runs, its markers
  never complete, and the device is poisoned when a call that reaches it learns of the fault (a submission, a marker
  query, a retirement's status; `FakeGpu::observe_fault` stands for such a call in a test).
- `raw` lends the `CUstream`. The caller makes the context current (`Device::enter`) and a mark afterwards covers the
  work.
- `open_lanes_at` is `Err(Invalid)` for no names, a different number of options, a ring of no markers or lanes past 63;
  `open_lane_sources` is `Err(Invalid)` for a group lane that is not a lane or a lane in two groups.
- Lanes of two `open_lanes_at` calls on one device cannot order on the device: each call's streams refuse the other's
  markers. Open the lanes that must order each other in one call.
- Both `Stream` and `LaneSubmit` have `mark`, `id` and `await_marker`: code that imports both writes
  `Stream::mark(&mut s)`.

**Tests.**
- `tests/fake_streams.rs`: lanes at reserved ids, a marker of a lane the call did not open, the priority option.
- `tests/fake_lanes.rs`: a chain across a lane group, retirement read-back, a foreign lane's marker bridged, a full
  marker ring, the priority, bad group lists, a retirement behind a faulted lane reported with and without the
  faulting item arming one, a failed submission ending the item, and the submitter's numbering of arms.
- `tests/cuda_lanes.rs` (feature `cuda`, on the device): a 300-item chain across a group and a high-priority lane, the
  greatest priority, raw-handle work covered by the next mark, a foreign lane bridged with the CUDA lanes opened at
  ids above a hole. `tests/cuda_lanes_fault.rs` and `tests/cuda_lanes_stranded.rs` (a process each): a poisoned device
  fails armed items, with and without the faulting item arming a retirement.

## Lane sources (2026-10-29)

**What.** `euhedral-graph`:
- `LanePoolBuilder`: composes a `LanePool` from the queues of several backends. `reserve` takes consecutive lane ids,
  `set` places a queue at one, `build` makes the immutable pool.
- `LaneSubmit`: the backend-neutral submitter of one lane (`lane`, `id`, `queue`, `accepts`, `await_marker`, `mark`,
  `arm_retirement`, `poll_retired`, and the `unsafe` `raw`). `LaneState`: a lane's own hardware state (`check`,
  `met`) and what an item can wait for. `LaneWork`: an item (`run`, `then`, `retired`, `failed`, with `Outcome` and the
  `LaneCx` it runs in).
- `LaneIntakes`, `LaneInputs`, `Deliver` and `GroupId`: delivery into each lane's own intake (MPSC) and each lane
  group's shared intake (MPMC).
- `LaneSource<S, X, W>`: a `LatticeSource` per lane; `LaneMetrics`.
- `testing`: `FakeLanes`, `FakeLane`, `FakeOp`, `FakeLaneError`: a stepped fake `LaneSubmit`.

**Why.** A device lane's submitter has one owner. Running the lane as a source lets the interceptor's claim give one
worker at a time the lane's state, with no lock, no owner thread and no hand-off. A long call runs on the worker that
needs it, and other sources of the group take the shared intake meanwhile.

**How.** Build the pool with `LanePoolBuilder`, make the intakes with `LaneIntakes::new(pool, groups)`, make one
`LaneSource::new(submitter, state, inputs, intakes)` per lane and attach each with `add_upstream`. Deliver work with
`LaneIntakes::deliver` (or `LaneCx::deliver` from an item).

**Semantics.**
- `request(demand)` is always called. It banks the demand (a saturating add; a spend floors at zero), then in this order: drains the retirements that arrived and runs their continuations; calls
  `LaneState::check` once; retries the mark of an item the marker ring could not take; runs the waiting items whose wait
  is met; runs the lane's own intake; runs the group's shared intake; pushes at most the banked demand of ready frames,
  in the order they were made, and subtracts what it pushed. It runs every ready item, with no budget.
- Readiness is selective admission: nothing ready pushes nothing. There is no "has work" flag. Unmet demand
  accumulates.
- `pull(demand)` hands over at most `demand` ready frames, stopping before the first the `stop` callback refuses. It
  never banks demand, never runs an item and never drains a retirement.
- An item awaits input markers on its first run: markers of its own lane are skipped, markers the submitter `accepts`
  are awaited on the device, and any other (another backend's) is left for the item to bridge (`LaneCx::bridges`).
- `Outcome::Submitted { retire }`: the lane marks, calls `then(Some(marker))`, and arms a retirement if asked; the item
  waits in arm order for `retired`. `Finished` calls `then(None)`. `Wait(a)` keeps the item in the source; the lane asks
  `met` once per request, and items of the same order key wait behind it.
- A full marker ring (`mark` returns `Ok(None)`) stalls the lane: the item is marked first at the next entry, and
  no other item runs before it (retirement continuations still run first).
- The source's `SourceCell` claim is taken in every build (`SourceCell::try_enter`, one `SeqCst` compare-and-set). A
  `request` that finds it taken (a direct call racing the lattice, or a call from inside an item) has banked its demand
  and set a wakeup (`pending`, the ingest sinks' `requestPending`); the holder serves the wakeup when it lets go, so no
  demand is lost. A `pull` that finds the claim taken hands over nothing, as the sinks' `pull` does when their drain is
  taken.
- A retirement is paired with its item by the sequence number `arm_retirement` returned, in every build. A retirement an
  item armed itself (through `LaneCx::submitter`) pairs with no continuation. Items must not call `poll_retired` or `arm_retirement`; a retirement an item polls away strands that item's
  continuation, and the item is dropped when a later retirement arrives (arrivals are in arm order).
- A `pull` serves the wakeups left by requests made while it held the claim (from its consumer), as the ingest sinks'
  `pull` does in its `finally`.
- `LaneIntakes::deliver` to a lane that completed or was dropped, or to a group whose lanes all did, returns the work in
  `Err(LaneClosed)`, to be ended with an error. A delivery that races the closing can land after the lane drained its intake; that item is dropped with the
  intakes.
- Work an item answers `Wait` for stays in the source that took it, also when it came from a group's shared intake.
- Delivery is an enqueue. It spends no demand and runs nothing. The shared intake is taken one item at a time and its
  claim is not held while an item runs.
- `complete` is the ingest sources' `complete`: compare-and-set, zero the bank, tell the receiver; it drains nothing.
  Dropping the source drops the submitter first, then every item it holds, then ends the unpushed frames with an error.

**Tests.**
- `euhedral-graph/tests/lane_source.rs`: delivery, `pull`, completion, drop, and every rule of `request` on the stepped
  fake, with two-thread tests for the shared intake.
- `tests/lane_source_lattice.rs`: three group sources and one lane source on a real lattice (4 workers), 20 000 items
  with retirements, every frame executed once.
- `tests/lane_intake_alloc.rs`: delivery, `request` and retirements allocate nothing in steady state.
- `lanes.rs`: `LanePoolBuilder`.
- `euhedral-core` `SourceCell`: entry refusal in every build, `try_enter`, and a racing `try_enter` never giving two threads the state.

## Re-armable `Join` (2026-10-29)

**What.** `euhedral-graph`: `Join` is a lock-free fan-in cell that is armed again each round without allocating.
- `Join::with_capacity(capacity, then)` makes a cell for a pooled unit: `capacity` part slots and a continuation stored
  once. `Join::reset(parts)` arms a round (1 to the capacity); `arrive(part, value)` and `abandon(part)` end a part.
- The continuation receives a `Round`: `len`, `get`, `take` and `values` read the round's values (`None` for an
  abandoned part). The round ends with `Round::rearm(parts)` (starts the next round), `Round::end()` or a drop (the
  join is idle, ready for `reset`). It drops the values the continuation left. `Round` is `Sync` only when `T` is.
- `Join::new(parts, then)` keeps its behaviour: it arms at construction and runs the `FnOnce` with a `Vec` of the
  values (its one allocation per round). A join made by `new` has one round; `reset` on it panics.
- `new`, `arrive` and `abandon` are unchanged for callers. The `Mutex` is gone.

**Why.** Every completion took a `Mutex`, and a unit that recycles (a pooled object that joins its retirement with its
sender, round after round) had to build a new `Arc<Join>` and boxed continuation each time.

**How.**
```rust
let join = Join::<u32>::with_capacity(2, |mut round| {
    let (a, b) = (round.take(0), round.take(1));
    // Another round follows: arm it, then deliver its work.
    // round.rearm(2);
    // Otherwise, end the round BEFORE the unit that holds the join goes back to a pool:
    // until then `reset` refuses, and another worker that takes the unit would panic.
    round.end();
    deliver(a, b);
});
join.reset(2);
join.arrive(0, 10); // from any thread
join.abandon(1);    // the last arrival runs the continuation, once
```
Semantics:
- The count is one atomic. An arrival writes its slot, then `fetch_sub(1, SeqCst)`; the arrival that read 1 runs the
  continuation and sees every earlier arrival's value.
- A part is taken by one swap on its own flag, so two arrivals of one part cannot both write: the second panics. An
  arrival at a part beyond the round, at a join that is not armed, or after its round completed panics the same way.
  These checks run in every build, because a slot is shared memory.
- `reset` is one compare-and-swap from the idle state. It panics while a round is armed or its round is still held (not yet ended).
  `Round::rearm` is the form for inside the continuation: it consumes the round, so the values cannot be read once the
  next round's parts can write them. `rearm` stores the count and then reopens the parts, so a late arrival of the
  previous round is refused before it touches the count.
- Values a round leaves in a slot are dropped when the round ends (a panicking drop does not strand the join: every
  value is dropped, the join is released, then the panic continues), so a slot is empty whenever a part can write it.
- The continuation must not wait; it delivers work.

**Tests.** `a_join_of_64_parts_from_8_threads_runs_once_per_round`, `reset_from_inside_the_continuation_arms_the_next_round`,
`a_re_armed_round_never_sees_the_previous_rounds_values`, `fewer_parts_than_capacity_use_only_the_first_slots`,
`an_abandoned_part_reaches_the_continuation_as_none`, `a_unit_handed_back_inside_the_continuation_is_re_armed_at_once_by_another_thread`,
`a_duplicate_arrival_around_a_re_arm_is_refused_and_the_count_survives`, `a_value_whose_drop_panics_does_not_strand_the_join`, a `compile_fail` doctest that `Round<Cell<_>>` is not `Sync`, `reset_before_the_round_completes_panics`,
`reset_through_the_join_while_the_continuation_runs_is_refused` and the arrival-refusal tests (`join`);
`a_join_rearmed_10_000_times_allocates_nothing_after_construction` (`tests/join_alloc.rs`, a counting allocator); the
`loom` models `loom_two_parts_run_the_continuation_once_and_rearm`, `loom_a_unit_ended_and_handed_over_is_re_armed_by_another_thread`,
`loom_an_abandoned_part_and_an_outside_reset_start_a_clean_round` and `loom_one_part_racing_itself_is_taken_once`
(`RUSTFLAGS="--cfg loom" cargo test -p euhedral-graph --release --lib join::loom`).

## The source invariant's primitives (2026-10-29)

**What.**
- `euhedral-data-structures`: `sync::SetOnce<T>`, a cell installed at most once by a compare-and-set (`SeqCst`) and read
  with an acquire load. Its value lives until the cell drops.
- `euhedral-core`:
  - `SourceCell<T>` and `SourceGuard`: a source's plain state under the lattice's single-entry guarantee. (Amended by
    "Lane sources" below: `enter` and `try_enter` are safe and take a claim in every build.)
  - `DownstreamSlot`: the one receiver a source pushes to. `attach` refuses a second receiver with `on_error`, tells a
    late receiver of a completed slot `on_complete`, and otherwise installs the receiver, sets `live` and hands the
    receiver the source through `add_upstream`. `complete` tells a live receiver `on_complete` exactly once, however
    attach and completion race. `receiver()` reads without a lock.
  - `LatticeReceiver::serialize(action)`: runs `action` when no `pull` or `request` of the source the receiver serves is
    in progress, without waiting. The default runs it at once. It is the interceptor's own hand-off; a source's
    lifecycle calls do not use it.
  - `UpstreamInterceptor` implements `serialize`: actions go on an MPSC queue, and whoever holds the claim runs them
    before it releases. The interceptor installs its source before it is registered and drops it, through
    `serialize`, when it finishes.
- **Breaking** for code that implements or drives `UpstreamHandle`:
  - `try_acquire` returns `Option<Claim>` where it returned `bool`. A `Claim` is the proof that the caller holds the
    handle's claim. Code outside `euhedral-core` cannot make one; the default `try_acquire` still never contends.
  - `pull` and `request` take `&mut Claim` first, and `release` takes the `Claim` by value. A handle refuses a claim
    taken from another handle. This makes the interceptor's `unsafe` entry into its source sound for safe callers: a
    spurious `release`, or a `pull` while a serialized action runs, cannot be written.
  - `UpstreamInterceptor::upstream()` is replaced by `has_upstream(&Arc<dyn LatticeSource>)`. The source is identified
    by a weak reference whose allocation outlives the source, so an address reused after the source is dropped never
    matches.
  - The interceptor's claim is a counter (`wip`): `try_acquire` is `fetch_add(1) == 0`, and release is one swap to zero.
    A source completed through its interceptor (a source panic, `complete()`) is now completed when the worker that
    holds it releases it, not at the call.

**Why.** A source's state is touched by exactly one worker at a time, so it should need no atomics. Its lifecycle
calls (completion, release) arrive from other threads while a worker may be inside `pull` or `request`, and used to
need a lock or a flag per field. A source's lifecycle calls now set atomics only and the source applies them in its next
`request` or `pull`, where its state is single-consumer. The interceptor's claim as a counter lets a releasing worker
see an action that arrived while it held the claim, with no fence on the uncontended path.

**How.** A source keeps its worker-only state in a `SourceCell` and its receiver in a `DownstreamSlot`. Its lifecycle
calls (`complete`, and any clear or kill it offers) set atomics; its `request` and `pull` read them and apply the change
to the cell. The interceptor releases the source it holds through its own `serialize`. An implementer of
`LatticeReceiver` that is no lattice needs nothing: the default runs the action at once.

**Semantics.**
- Every serialized action runs exactly once, in the order it was handed over, never while a `pull` or `request` of the
  source is in progress, on the worker that holds the claim or on the caller if no worker does.
- The claim: `try_acquire` is `wip.fetch_add(1, SeqCst) == 0`. `serialize` offers the action, sets `pending`
  (`SeqCst`), then tries the claim; if it gets it, it runs the actions (clearing `pending` with one swap) and releases.
  `release` is one swap of `wip` to zero (`AcqRel`). If the swap returns 1, no caller tried the claim meanwhile; a later
  `serialize` finds zero and runs its own action. If it returns more, the swap has acquired from a caller's
  `fetch_add`, which follows that caller's `pending` store, so the holder sees `pending`, takes the claim again and runs
  the actions. An uncontended service is the `fetch_add` and one swap.
- The source is installed (compare-and-set, once) before the interceptor is registered, so a worker that finds the
  handle finds the source. The interceptor's `complete` flag is checked again after the install, and the source is
  released through `serialize`.
- `DownstreamSlot` touches atomics only. A lifecycle call from another thread never enters the source's `SourceCell`.
- `SourceGuard` is `Send` when `T` is and `Sync` only when `T` is.
- A panicking action is caught and logged; the actions behind it still run.
- `has_upstream` answers by identity (a weak reference, whose allocation is not reused while the interceptor lives) and stays true after the interceptor has dropped its source.

**Tests.**
- `SetOnce`: `set_hands_the_value_back_when_one_is_set`, `a_set_value_is_dropped_exactly_once`,
  `racing_setters_install_exactly_one`, and the loom model `loom_one_setter_wins_and_every_reader_sees_it`
  (`RUSTFLAGS="--cfg loom" cargo test -p euhedral-data-structures --release --lib sync::set_once::loom`).
- `SourceCell`: `a_second_thread_entering_while_one_is_inside_panics_in_debug`, `a_nested_enter_panics_in_debug`,
  `a_direct_request_racing_the_lattice_is_caught_in_debug`, `entries_in_turn_from_many_threads_are_accepted`.
- `DownstreamSlot`: `attach_racing_complete_tells_the_receiver_exactly_once` (10 000 rounds), the attach and complete
  order tests.
- The interceptor (`flow_control::vertex`): `serialize_runs_at_release_when_another_worker_holds_the_source`,
  `serialize_from_inside_the_sources_own_pull_runs_before_release`,
  `an_action_never_runs_while_a_pull_or_request_is_in_progress`, `release_races_serialize_and_no_action_is_stranded`,
  `a_release_and_a_serialize_in_the_same_instant_never_strand_the_action` and
  `two_serializers_and_a_release_in_the_same_instant_never_strand_an_action` (ignoring the release swap's result makes
  both fail), `the_source_is_in_place_before_a_worker_can_find_the_handle`,
  `a_new_source_is_never_taken_for_a_dropped_one_at_the_same_address`, `a_claim_taken_from_another_handle_is_refused`,
  `the_interceptor_drops_its_source_when_it_finishes`, `complete_completes_the_source_through_serialize`.
  `lifecycle_calls_from_another_thread_touch_only_atomics_and_take_effect_on_the_next_request`, and the compile-fail
  doctest on `SourceGuard`. CI runs the stress tests in release and the loom model. The `SetOnce` loom model carries a loom
  `UnsafeCell` payload, so a `get` weaker than `Acquire` fails it.

## `Marker` names its queue (2026-10-28)

**What.** `euhedral-graph`: `Marker` gained `queue: QueueId`, and `Marker::new(queue, lane, value)`. `QueueId` is an opaque,
non-zero identity drawn with `QueueId::next()` from one process-wide counter. `DeviceQueue` gained `fn id(&self) -> QueueId`.
**Breaking** for code that builds a marker with a struct literal (`Marker { lane, value }`) or implements `DeviceQueue`:
draw an id once per queue, return it from `id()`, and stamp it on the markers the queue makes (`Marker::new`).
`LanePool::reached` is false for a marker whose queue is not the lane's (or whose lane the pool does not have);
`FakeDevice` and `MarkerRetired` check the same. `euhedral-gpu`'s `await_marker` refuses a marker of another pool with
`Err(Invalid)`, and its `RetireTicket` carries the stream's `QueueId`.

**Why.** A marker named only a lane and a value, so a marker of another pool, with a lane in range and a value already
done, looked like one of this pool and could be treated as done.

**Tests.** `a_marker_of_another_queue_or_lane_is_never_reached`, `queue_ids_are_unique_and_non_zero` (`euhedral-graph`);
`a_marker_of_another_pool_is_refused_not_treated_as_done` (`euhedral-gpu`, fake and CUDA).

## GPU access: `euhedral-gpu` (2026-10-28)

**What.**
- A new workspace member, `euhedral-gpu`: backend-neutral, asynchronous GPU access on the lattice, with a stepped fake
  backend (feature `fake`) and a CUDA backend (feature `cuda`).
  - A stream is a shared, `Sync` queue (`DeviceQueue`, held by the `LanePool`) and a single-owner submitter (`Stream`:
    `Send`, not `Sync`). `submit`, `mark`, `await_marker`, `notify_retired`, `confirm_retired` and `Graph::replay`
    take `&mut`, so ownership replaces locking: `euhedral-gpu`'s own submission, marker, retirement and replay paths take no lock (the lock-free chunk pool's try-lock and `Completions`' internal locks are tracked by the separate lock audit). `submit` enqueues launches, copies and
    memsets; `mark` and `await_marker` order work across streams on the device.
  - `notify_retired` arms a completion point with the stream callback (`cuStreamAddCallback`, required at load; it reports
    the device status exactly once, even after a fault). The driver's callback only pushes the outcome onto the stream's
    unbounded, lock-free MPSC queue (pooled chunks, no allocation or free in steady state); the owner drains it with
    `poll_retired` and tells the listeners inside the owning source's `request` or `pull`. `arm_retirement` is the listener-free form. `retire_into` takes the
    submitter by value, turns the retirement into a frame of a `Completions`, and hands the submitter back to the
    continuation with the ticket; `OnceFrame` runs an `FnOnce` that owns it. `confirm_retired` is a submitter method.
  - A `Module` loads from source (NVRTC, loaded at run time, cached under a content hash) or from a prebuilt image
    (PTX, cubin, fatbin). `Args` packs typed arguments; the driver's parameter sizes are checked before a launch.
  - `Gpu::record`, `fingerprint`, `update` and `rerecord` record a recurring sequence on shadow streams, probe its
    shape, set new argument values in place and re-record it; `Graph::replay` launches it on any stream.
  - A device fault poisons the device; later calls fail fast with the cause.
- `euhedral-memory`: `cuda::Driver::shared()` (one library and one primary context per process) and
  `Driver::symbol(name)` (an entry point beyond the loaded table).
- The workspace layering is a test (`euhedral-gpu/tests/layering.rs`): a crate depends only on lower layers, through
  any dependency table. CI builds, lints and tests the `cuda` feature on Linux.

**Why.** Programs on the lattice drive a GPU without a frame ever blocking on it. Each application would otherwise
write its own submission, completion and interop layer.

**Use.** Open a device (`CudaGpu::open(0)`), load kernels with `CudaModule::from_source` or `from_image` at start-up,
open streams with `open_lanes`, and submit from any worker. See the [crate README](euhedral-gpu/README.md) and the
program `examples/graph_replay.rs`.

**Tests.**
- `cargo test -p euhedral-gpu` (no device): unit tests; `tests/layering.rs`; `tests/fake_streams.rs` (ordering,
  markers across streams, retirement once and in order, kept values, contiguous concurrent submissions, faults and
  poisoning, `retire_into` on a poisoned device); `tests/fake_graph.rs` (record, probe, update, re-record, replay).
- `--features cuda`, with a device: `tests/cuda.rs` (streams, retirement, NVRTC, modules and the cache, launches
  against the CPU bit for bit, cross-stream markers, the marker ring), `tests/cuda_graph.rs` (record, replay, updates
  in flight, re-record, a failed capture), and `tests/cuda_fault.rs` (a deliberate fault, in its own process). Without
  a device they skip, passing.
- The example `graph_replay` replays a recorded graph 100 times with changing arguments and checks each result against
  a CPU reference.

## `AsyncIo` moves to its own crate, `euhedral-io` (2026-10-28)

**What.** `euhedral-graph`'s `io` module (the `AsyncIo` API, the io_uring engine, the Windows IoRing and completion
port engines and their simulated tests), its integration test `tests/io_owned.rs`, its `async-io` feature and its
`io-uring`, `windows-sys` and (for the engines) `libc` dependencies move into the new workspace member `euhedral-io`.
`Continuation<T>` (what turns a completed operation's result into the next frame) moves with it: only the I/O used it.
`euhedral-graph` loses the `async-io` feature and the `io-uring` and `windows-sys` dependencies; `Completions`,
`ThreadUsage` and the rest stay.

**Why.** Asynchronous I/O is a piece of the control plane of its own, apart from completions, lanes and stage graphs.
`euhedral-io` builds on `euhedral-core` and `euhedral-data-structures`.

**Use.** `euhedral_graph::{AsyncIo, AsyncIoOptions, Continuation, Create, IoBuf, IoDone, IoDoneOwned, IoMemory, IoThen,
OpenSpec, OwnedFile, OwnedSock, RawFile, RawSock}` become `euhedral_io::{...}`; add `euhedral-io` to the dependencies.
Behaviour is unchanged: the code, its docs and its tests moved as they were, with their paths adjusted.

**Tests.** The same tests, now `cargo test -p euhedral-io`; the Windows workflow runs that package.

## Tiered admission and the copy rate: `euhedral-memory` (2026-10-28)

**What.**
- `PlanItem::tiered(consumer, priority, required, unit, units, min_first, order)`: a consumer of equal units that may
  live in any of `order`'s locations, fastest first. `Planner::admit` places its `min_first` units in `order[0]` with
  the plan's other items (spill, cut, refuse as before); once those fit, the other units fill the first location of
  `order` with free room, then the next, highest priority first. `Admission::tiers` gives the units per location;
  units that fit nowhere are left out (the consumer runs with fewer). Extra units use free room only, never ordering a
  give-back.
- Example `copy_rate` (feature `cuda`): pinned host memory to and from the device, by how the host memory is pinned
  (the driver's `cuMemHostAlloc`, a registered mapping on huge pages, on small pages), copy size and stream count.

**Why.** Residency in tiers: as much as possible in the fastest location, the rest streamed from the next, refused only
when nothing can hold it. And a measured answer to how to saturate the link.

**Measured** (RTX 5070 Ti, PCIe 5, 1 GiB per direction): registered huge pages 50-52 GB/s host to device, 57 device to
host, 58 both ways; registered small pages and `cuMemHostAlloc` 24-27 one way, 31 both. Copy size (2-128 MiB) and
stream count (1-4) change nothing: pin on huge pages.

**Tests.** `tests/planner.rs`: `a_tiered_consumer_fills_the_device_then_the_slower_tiers_in_order`,
`tiered_consumers_take_the_fast_tier_by_priority_and_what_fits_nowhere_is_left_out`,
`a_tiered_consumer_whose_required_units_do_not_fit_is_refused_or_dropped`.

## Tier moves: `euhedral-memory::tiers` (2026-10-28)

**What.** Planned movement of claimed memory between locations (device, pinned host, pageable host, any modeled one):
- `TierPool`: one planned allocation per tier, cut into slots, leased and returned without allocating;
- `Mover`: residents (one slot of an owner's data each) placed by priority, moved by asynchronous copies, spilled
  under budget pressure and brought back as room returns;
- `Copier`: the copy engine per pair of locations: `HostCopier` (`memcpy`), `cuda::StreamCopier` (`cuMemcpy*Async` on
  one stream, a ring of events made once), or any copier whose completion is a lane's `Marker` (`MarkerRetired`);
- `Moves`: a `LatticeSource` whose frames deliver completions to the residents' owners and drive the moves;
- planner: `Claim::transfer` (a claim changes owner without leaving its location's total), `Claim::is_elastic`,
  `Elastic::into_claim`.

**Why.** Planning where memory lives is half the job; the other half is moving it when the plan changes: a
higher-priority claim arrives, a consumer turns off, a budget shrinks. Each consumer copying its own buffers to host
memory on its own repeats the race the planner removed. One mover does every move under the planner's accounting.

**How to use it.** Allocate each tier once and give it to a `TierPool` under one owner. Make a `Mover` with the pools
(fastest first), the copiers and an optional staging tier. `place` residents with a priority and a completion handler;
`move_to` moves one; `with` reads or writes it while it is still; `release` gives it up (and cancels a move). Call
`pump` from any thread, or add `mover.moves()` upstream of a lattice. Install `give_back_handler()` as the pools'
owner's give-back handler and the handler of residents' owners, and call `restore` when budget frees up.

**Semantics.**
- No locks: residents are cells of atomics (free, resident, moving, busy); moves, free slots and completions go
  through lock-free queues. Nothing waits: a copy's completion is a test (`Retired`) checked by `pump`.
- Exact accounting at every point: a move leases the destination slot (its bytes become the resident owner's) before
  the copy starts and returns the source slot after it retires. A location's total never changes during moves.
- A resident placed in a full tier evicts that tier's lowest-priority resident below it to the next tier with room.
  Spilled residents come back home, highest priority first, whenever their home tier has a free slot.
- Slots of residents that can spill (not in the slowest tier) are elastic holdings of their owner. A give-back order
  at a tier retires free slots first, then spills the lowest-priority residents; a spill for an order retires its
  source slot rather than freeing it, so bring-back cannot refill it. `restore` takes retired slots back when the
  location has room.
- A pair no copier joins goes through the staging tier in two hops; a move that cannot continue leaves the resident
  in the staging slot.
- Releasing a resident mid-move marks it cancelled: when the copy retires, both slots go back and the owner hears a
  cancelled `MoveDone`.

**Tests.**
- 5 tests without a device (a copier whose copies retire a few checks late): moves between every pair with the bytes
  intact and the accounts exact while in flight and after; a move released midway; eviction by priority and
  bring-back; a give-back order that retires a free slot, spills a resident and gets its budget back; eight owners
  placing, filling and moving at once with no lock.
- 1 test on a device (feature `cuda`): one resident from pageable host to device to pinned host and back through stream
  copies and two-hop staging, bytes intact, accounts exact at each step.

## Memory planner: `euhedral-memory` (2026-10-28)

**What.** A new crate, [`euhedral-memory`](euhedral-memory/README.md):
- a location-agnostic `Planner`: budgets per location, owners with priorities and scopes, firm claims, elastic
  holdings, give-back orders, and a leak check;
- admission of a plan's whole working set before it allocates (`admit`: spill, then cut, then refuse);
- arenas (`SlotArena`, `ScratchArena`) that hand a session's planned memory out and back without the driver, with
  `BackendCalls` to prove the steady state allocates nothing;
- CUDA allocation backends (feature `cuda`): `DeviceMemory`, `StreamPool`, `Vmm` with POSIX-fd export, `PinnedHost` with
  a capacity cache, and `Device::import_fd`.

The rest of the workspace is unchanged.

**Why.** Consumers that size themselves from the free memory, each on its own, race: the last to allocate fails, and a
leak shows only as an out-of-memory error somewhere else. One planner per process accounts every location and owner,
admits a plan before it allocates and orders give-back by priority: "a pool where you can claim or free memory on a
device or the host".

**How to use it.** Make one `Planner` with the process's locations. Open an owner per component and lifetime.
- `admit` a plan before building it, and allocate from its `Reservation` once.
- Lease slots and scratch from arenas per unit of work.
- Drop the arenas (and so the claims) at the session's end, then `end_scope`.
- Add `planner.give_backs()` upstream of a lattice so give-back orders run as frames.

**Semantics.**
- No locks.
  - Claims are CAS loops on a location's `used`, which never exceeds capacity less reserve.
  - Owner slots are recycled through a lock-free queue once an ended owner's last claim drops. The slot's generation
    changes, so a stale `OwnerId` is refused.
  - A claim pins its slot; an order reads its owner's handler only under a pin.
- Give-back takes only from strictly lower priorities: lowest first, then the biggest holder. An elastic holding does not
  grow while an order to its owner is open. Freed elastic bytes count against the open order first.
- `end_owner` ends the owner's live descendants too. What they still hold is reported, and stays accounted until those
  claims drop (the memory is still allocated).
- Admission places an item's bytes per location. It keeps everything preferred if that fits in free plus reclaimable.
  Otherwise it spills items lowest priority first, each only if the spill location has room, then drops optional items
  lowest priority first, else returns `Shortfall`.
  - With give-back needed, it returns the orders and no reservation.
  - Otherwise a `Reservation` holds firm claims per location, and `take` moves bytes from it to an allocation's owner.

**Tests.**
- 14 tests without a device: claims, reserve, elastic give-back and its frames through the `GiveBacks` source, priority,
  leaks, baseline, admission fit / spill / cut / refuse / reclaim, the reaper, slot recycling under 1000 owners, eight
  threads claiming at once, and arenas over 10,000 units of work with no backend call.
- 3 tests on a device (feature `cuda`): every backend at 256 B to 100 MiB, VMM fd export, and pinned cache reuse.
- The `alloc_sweep` example measures CUDA against Vulkan allocation, import and copy on the local GPU.
## `Completions` and the io_uring ring take registrations through `MpscQueue` (2026-10-26)

**What.** In `euhedral-graph`, `Completions`' registrations (`after`, `after_marker`, `at`, `register`) go into a
`euhedral_data_structures::queues::MpscQueue` instead of a `Mutex<Vec>`, and an `AsyncIo` io_uring ring's entries that were
queued while another thread held its `sq` lock go into one instead of a `Mutex<VecDeque>`. The crate now depends on
`euhedral-data-structures`. `held`, `Completions`' waiting list, `Sequencer`, `Join`, the retry counts and the Windows
engine's backlog are unchanged.

**Why.** A thread registering a completion or a ring entry no longer takes a lock the polling thread also takes; the
poll no longer waits behind a registrant, and the registrant never waits behind a poll.

**Semantics that changed.** A registration that races `complete`. Before, `complete` set its flag under the registration
lock, so a registration either landed or was refused on the spot. Now `complete` sets the flag and appends one marker to the
queue. A registration that sees the flag is refused on the spot, as before (`do_finally`, a panic in debug builds). One that
does not is queued, and its position against the marker decides: ahead of it, it is a registration like any other and is
emitted; behind it, the next poll (`pull` or `request`, also of a completed source) cancels it through `do_finally` without
running it, and so does the last drop of the source if no poll comes. It ends exactly one way, never both and never neither;
that cancellation does not panic. The argument is on `Completions::complete`.

**The ring.** The `sq` holder drains the queue before it lets go, and looks again after it does; `flush_waiting` has the
argument that an entry pushed just after the holder's last drain is submitted by its pusher taking `sq` or by that re-check.
The flag that says "something was queued" stays, set after the entry is published: a queue's size counts reserved slots,
so it cannot tell a producer between reservation and publish from a hidden entry, and the crate does not spin.

**Tests.** `Completions`: a registration ahead of the marker is emitted and one behind it is cancelled; a `request` of a
completed source and the last drop cancel what is behind the marker; a registration racing `complete` (1500 rounds) ends
exactly once; 8 threads x 10 000 registrations against a hand-driven poller are emitted once each, in per-thread order.
Ring: entries queued while another thread holds `sq` are never stranded (1000 rounds of 4 threads against a slow enter,
the last pushes together so no later push can rescue one). The existing backlog and refused-enter tests pass unchanged.

## The branches of a fan-out run on different device lanes (2026-10-26)

**What.** A stage graph now places stages on lanes by Euhedral-Inference's PATH placement
(`StageGraph.markPaths`): each stage's lane is continued by exactly one successor, its critical
successor, and every other successor of a fan-out takes a lane in turn. `Topology` computes this once,
when the graph is built, as `path_predecessor`.

**Why.** `path_predecessor` was the predecessor on a stage's longest path from a root, so in a fan-out
A -> {B, C} both B and C continued A's lane. The branches never spread over lanes and ran one after the
other on the device, although the docs say a fan-out's other branches take a lane in turn.

**How to use.** Nothing changes in the graph's API. Give the branches of a fan-out several allowed
lanes in `StageSpec::lanes`; with a pool of two or more lanes they now run on different ones, and a join
waits (device side, in `StageCx::waits`) for the markers of the predecessors whose lane it does not
continue.

**Semantics.**
- Only submission edges place lanes; a completion edge never carries one.
- A stage's critical successor is its successor of greatest height (the stages on its longest
  submission path to a sink). Of equal heights, the first listed (in edge order) wins.
- A stage continues the lane of the predecessor it is the critical successor of. Stages are visited
  sinks first in a first-in first-out order (sinks by stage index; a stage is queued when its last
  successor was visited, and its predecessors are taken in stage index order), so a join that is the
  critical successor of several predecessors continues the one visited last. A join that is the
  critical successor of none continues no lane.
- The Java `transfers()` rule (a transfer stage never continues a compute chain) has no counterpart: a
  stage's allowed lanes already say which lanes it may use, and a continued lane outside them is
  ignored.
- Frame routing, id hashes and sinks are unchanged; this concerns the device lane a stage submits to.

**Tests.** In `stage_graph`: `fan_out_runs_both_branches_and_fan_in_runs_the_join_once_behind_the_other_lane`,
`a_fan_out_spreads_its_branches_over_the_lanes_and_the_join_waits_for_the_other_branch`,
`a_chain_keeps_one_lane`, `a_wider_fan_out_uses_every_lane`,
`a_longer_branch_continues_the_lane_whatever_its_place_in_the_edge_order`,
`of_equal_heights_the_first_listed_successor_continues`,
`a_strictly_greater_height_beats_an_earlier_successor`,
`a_join_continues_the_last_visited_of_the_predecessors_it_is_critical_for`,
`a_join_continues_only_the_predecessor_it_is_the_critical_successor_of` and
`a_completion_edge_never_carries_a_lane`.

## A fragment closes only its own use of its CPU's executor (2026-10-26)

**What.** `PinnedThreadExecutor` handles are now counted uses of the CPU's one shared executor, and
`ControlPlaneFragment::close` and `dump_locks` end only their own fragment's use: they interrupt the
fragment's worker task and `release` the handle. The executor closes when its last use ends. Fragments
of different lattices on one CPU, and a shard's replacement clone on a core whose old clone is
closing, no longer interrupt each other's workers.

**Why.** `close` and `dump_locks` called `PinnedThreadExecutor::close`, which closes the executor for
every user for good and interrupts every task on it. A second lattice on the same CPU lost its worker
to the first one's close, and its next `start` panicked ("a closed executor cannot restart"). In a
shard, a clone that failed to drain in time was replaced on the same core; the replacement shared the
running executor, and the deferred retirement of the old clone then closed it. The replacement's worker
left on `is_interrupted()` while its fragment still counted as running, so the core stopped without a
sound and its frames hung.

**API.**
- `PinnedThreadExecutor::release(&self)`: ends this handle's use. Idempotent; dropping the handle
  does it too.
- `PinnedThreadExecutor::submit_interruptible(task)`: `submit`, plus a `TaskInterrupt` whose
  `interrupt()` sets the `is_interrupted()` flag of that task alone and whose `is_finished()` says
  the task has ended and left the executor.
- `PinnedThreadExecutor::close` keeps its meaning: closed for every user. A user that only wants to
  stop its own work does not call it.

**Semantics.**
- A use is a handle. `get_or_create` and `get` each return a new use of the live executor; `Clone`
  adds one. A shut-down executor is restarted by a `get_or_create` as before. A handle joins an
  executor in one step with the check that it is not closed, so a use never lands on an executor that
  has just closed.
- When the last use ends the executor closes as `close` does (interrupting any task still on it) and
  its registry slot is freed once no task is left.
- A fragment's worker task has its own `TaskInterrupt`, set on `close` and on `dump_locks`. The
  fragment's other users of the CPU keep running, and `start` on a fragment sharing the executor finds
  it running.
- When the last use ends while its worker is still finishing, the executor is closed with a task left, and
  its slot stays taken until that task ends. A re-placement on that CPU in the meantime gets
  `ClosedWithActiveTasks`, and `BaseCloneableObject::place` panics on it. This limit of the registry is
  unchanged; closing a lattice waits for its workers (which leave the registry just before the task
  ends), so only a quick re-placement from another thread can meet it.
- `BaseCloneableObject::place` no longer shuts the executor down after the build: that interrupted
  every task on a shared executor, and a build racing another lattice's start could stop its worker.
  The executor is created under the fragment's worker name and left as found.

**Tests.** `executor_closes_after_last_user`, `releasing_a_user_leaves_the_other_users_tasks_running`
and `a_task_interrupt_reaches_its_own_task_only` (`euhedral-hardware-utils`);
`replacement_clone_on_same_core_keeps_running` and `dumping_locks_interrupts_only_the_fragments_own_worker`
(`fragment`); `two_lattices_on_one_cpu_close_independently` (`base_cloneable`, three lattices on one CPU
closing in turn).

## Lakes, latches and stage graphs over any frame sink (2026-10-26)

**What.** `euhedral-graph` gets `Lake` (with `UnitGuard` and `LakeClosed`) and `Latch` (with `LatchSetter` and `LatchWaiter`).
`GraphRuntime::stages` is now an `Arc<dyn FrameSink>` instead of an `Arc<QueueIngestSink>`, so a stage graph publishes into
a lake (or any other sink) through `offer`. The workspace gets one CI workflow, `.github/workflows/ci.yml`.

**Why.** A program has several kinds of ready work (stage frames, host work, control), each of which wants its own pool, spread
over several sources so producers and workers stay off one cache line, and attached to the lattice only while there is work,
because a worker polls every attached source for as long as it is attached. And the main thread needs one place to wait for
the lattice to hand it a result.

**Usage.**
- `Lake::new(lattice, sinks, idle_release)` makes a lake of `sinks` queue ingest sinks of one partition each.
  `Duration::ZERO` as `idle_release` never detaches them.
- `lake.admit()` counts a unit in (a quantum, a host task), attaches the sinks if they are detached, and returns a `UnitGuard`;
  dropping the guard terminates the unit. `UnitGuard::fork()` admits another unit even while the lake drains.
- `lake.offer(frame)` (also `FrameSink::offer`) queues the frame in the sink `routing_hash % sinks` picks, or hands it back.
- `lake.complete_gracefully()` closes admission.
- `Latch::new()` returns a `LatchSetter` to move into a frame and a `LatchWaiter` for the main thread; `wait` parks until
  `set`.
- `GraphRuntime { stages: lake.clone(), .. }`. The lake's units are the graph's quanta: admit before `StageGraph::start` and
  drop the guard in `retire`, or hold one for as long as the graph runs.

**Semantics.**
- A frame goes into one sink, by `routing_hash` taken as unsigned modulo the sink count. Frames of one hash therefore keep their
  offer order, and a sink has one partition, so a sink delivers in offer order; an ordered frame still runs in its own chain's
  order, and two chains in one sink may run at the same time.
- A frame is accepted only while a unit is admitted: with none, `offer` hands the frame back and attaches nothing. A refused
  frame is the caller's to end (the stage graph ends it in place).
- Admission counts units in one word with a closed bit. `complete_gracefully` sets the bit; admission then fails with
  `LakeClosed`, units already admitted may still offer frames and fork units, and when the last one terminates every sink
  completes gracefully (it delivers what it holds, then completes and detaches) and the idle watch ends. A lake with no unit
  when it is closed completes at once. After that `offer` hands every frame back.
- The sinks attach to the lattice at the first `admit`, not at `Lake::new`. The attachment is a *generation*: the sinks and
  their idle watch. The watch is a `LatticeSource` that holds no frames and checks the lake whenever a worker pulls from it or
  requests from it (two atomic loads while a unit is admitted). When no unit has been admitted for `idle_release`, it takes
  the generation out of the lake, completes its sinks gracefully and completes itself, which detaches all of them. The next
  `admit` makes a new generation (`Lake::attachments` counts them). `admit` counts the unit before it asks for a generation,
  and the watch checks the count again under the lock that takes the generation, so a unit never loses its sinks.
- A frame that races a detach (its sink completed first) goes to the generation attached since, as long as a unit is admitted;
  an offer re-checks the unit count under the lock before it makes a generation, so a unit that ended meanwhile leaves no sinks
  attached. `Lake::is_attached` is true until every sink, including those of a detached set that is still draining, has completed.
- Attaching registers the new sources with the lattice outside the lake's lock (registration asks the source for demand, which
  polls the watch). A lattice that refuses (closed) fails `admit` with `LakeClosed::Lattice` and the half-attached generation
  cancels what it holds.
- A lake dropped before it completed lets its sinks drain and complete.
- `Latch::wait` is the one blocking call: it parks the thread until the value is set, returning at once if it was set before.
  A `LatchSetter` dropped without setting makes `wait` panic instead of hanging.

**Tests.** `tests/lake.rs`, on a lattice of one CPU (the first the process may run on, so the tests assume no second core):
`frames_of_one_hash_keep_order`, `sinks_detach_after_idle_and_reattach_on_admit`, `a_lake_with_no_idle_time_never_detaches`,
`offer_without_admitted_unit_is_refused`, `complete_gracefully_drains_then_completes` (with a fork), `latch_set_before_wait_returns`,
`latch_set_from_frame_wakes_waiter`, and a latch whose setter was dropped. They take turns (two lattices of one CPU running
together made a rebalance panic with "cannot restart the executor"). `tests/credit_graph.rs` publishes its stage frames through
a lake of two sinks. The stage graph's unit tests publish through a queue sink behind a small `FrameSink` adapter.

## `AsyncIo::read_into`: reads into caller-owned memory (2026-10-26)

**What.** `AsyncIo::read_into(file, offset, buf, then)` reads into memory the caller owns, such as a pinned host
arena, instead of an `IoBuf`'s `Vec`. `buf` is any `IoMemory`; `then` receives an `IoDoneOwned { buf, result }`. The
engines (io_uring, IoRing and the completion port) work on a view of the region, so nothing is copied.

**Why.** The inference engine reads weights from disk straight into host memory it allocates and pins itself.

**API.** `pub unsafe trait IoMemory: Send + 'static { as_mut_ptr, len, is_empty }`, implemented for `Vec<u8>`;
`IoDoneOwned<B> { buf: Option<B>, result, filled }`. `read` is unchanged.

**Semantics.**
- The result is a `read`'s: `Ok(n)` with `n` the region's length, or less if the file ended after some bytes (the first
  `n` bytes are the file's, the rest untouched); `UnexpectedEof` when no byte was read. An empty region is refused at
  submission, with nothing started.
- The region is cut into pieces of at most 256 KiB, as a `read`'s buffer is; each piece lands at its own offset and
  the engines' short-transfer and slot-identity rules apply unchanged.
- `then` always runs. The value comes back in `IoDoneOwned::buf` after a success and after an error alike. `buf` is
  `None` only for an operation the engine cannot prove finished with the kernel, which already leaked its buffer on
  Windows (a ring that broke, a ring entry that may have reached the kernel): the value is leaked (never dropped) and
  `result` is the ring's failure. A submission that returns `Err` started nothing and drops the value.
- `filled` is the count of bytes at the start of the region that arrived: `n` for `Ok(n)`; after an error, the bytes of a
  Windows read that failed with a warning status (`ERROR_MORE_DATA`) and moved bytes anyway, as `IoBuf::filled` reports.
- `IoMemory` is the only new `unsafe` surface; its contract (initialized, stable when moved
  without claiming unique ownership, exclusive until returned) is on the trait.

**Tests.** `tests/io_owned.rs` (`read_into_fills_owned_region`, `read_into_split_pieces_preserve_offsets`,
`read_into_short_read_reports_count`, `owned_buffer_returned_on_error`); in `io/uring.rs`,
`reads_into_parts_of_one_arena_land_in_place`; in `io/win/tests.rs`, the owned reads through the simulated ring and port
and the leak of a broken ring's region (the continuation runs with `buf` `None`); in `io/win/live.rs`, a read into owned memory on a real Windows.

## `AsyncIo` on Windows (2026-10-26)

**What.** `euhedral-graph`'s `AsyncIo` gets a Windows engine: IoRing for file reads and writes where the OS has a kernel
ring, and I/O completion ports for everything else (sockets, accept, connect, and files without a ring). Linux and
Android keep io_uring. The portable half of `io` (the public API, the `LatticeSource` behaviour, the frames a pull's
`stop` holds back) moved to `io/mod.rs`; the Linux engine and its tests are otherwise unchanged. The default feature is
now `async-io` (it was `io-uring`).

**Why.** Applications need `AsyncIo` on Windows too, and it was Linux-only.

**API additions, on every platform.**
- `RawFile`, `RawSock`, `OwnedFile` and `OwnedSock`: the platform's handles (descriptors on Linux and Android, `HANDLE` and
  `SOCKET` on Windows). Linux signatures are unchanged.
- `AsyncIo::open_path(path, OpenSpec, then)` with `OpenSpec { read, write, create: Create, unix_mode }`. `AsyncIo::open()`
  stays the constructor, so the plan's "`AsyncIo::open(path, ..)`" is `open_path`; `open_file(path, flags, mode, then)`
  stays on Linux and Android.
- `AsyncIoOptions { windows_ioring }` with `AsyncIo::open_with_options`; the option is ignored off Windows.

**Semantics on Windows.**
- Each operation ends through a poll: the "skip the port on success" mode is not set. An overlapped call that fails at
  once (no packet will come) ends with that error at the next poll.
- File reads and writes use rings only if the probe says the OS has a kernel ring (not `IORING_FEATURE_UM_EMULATION`) with
  both operations supported (`IORING_VERSION_3`, Windows 11 22H2 and later); otherwise both go through the port. A file keeps
  its route: IoRing refuses a handle that belongs to a completion port (`ERROR_INVALID_PARAMETER`, found by a live test), so
  a handle that joined the port stays on it and a handle a ring serves is never joined. The IoRing functions are resolved with `LoadLibraryExW` and `GetProcAddress`, never linked, so the
  library loads on Windows without them.
- Open and rename run on the OS thread pool (`TrySubmitThreadpoolCallback`) and post their result to the port, so they
  come out of the same poll. This is the one place the crate uses threads it did not create.
- A handle joins the engine's port when its first operation is submitted and must not belong to another port. A file handle
  opened without `FILE_FLAG_OVERLAPPED` is refused with `InvalidInput`.
- A full ring submission queue goes to the ring's backlog and is handed over by a later submission or poll, as on Linux.
  A flush builds at most 16 entries before it submits, and a submission never waits behind a submit.
- **Operation identity.** An operation's record lives in a slab and is never freed while the engine lives, so a late
  packet naming its `OVERLAPPED` can be read safely. A slot is idle, issuing, in flight or busy; its generation changes at
  every issue, and a ring entry carries slot and generation. A port packet carries only an address, so it is accepted for a
  slot that is in flight on the port with an `Internal` status that is not `STATUS_PENDING`. A poll leaves the packet of a
  slot whose call is still returning for the next poll.
- **Warning statuses.** A call that reports failure with a warning status (`ERROR_MORE_DATA`, `WSAEMSGSIZE`) still queues a
  packet; the real layer reads the `OVERLAPPED`'s status after such a call and treats a warning as "a packet follows".
- Results are decoded from the packet's `NTSTATUS` and byte count, not through the handle (which the caller may close). Socket
  statuses map to Winsock errors for the common cases (refused, reset, aborted, unreachable, timed out, message too long).
- A handle that skips the port on success, or a socket opened without overlapped I/O, is refused. A handle already on
  another port is refused too (`ERROR_INVALID_PARAMETER` for a handle this engine did not join): a handle serves one
  `AsyncIo`, ever.
- A slot stays `Issuing` until its call is made (or its ring entry or pool job is handed over): nothing that ends or fails
  operations touches a record being filled. A ring that cannot be read ends its operations and the entries behind it, and an
  operation sent to a broken ring ends with an error instead of waiting. A poll whose inbox holds only packets of returning
  calls also looks at the port. A packet is taken only if its count agrees with the `OVERLAPPED`'s `InternalHigh`; status and
  bytes are read from the `OVERLAPPED` as atomics. A read or receive that fails with a warning status keeps the bytes that
  arrived: the result is the error (`ERROR_MORE_DATA`, `WSAEMSGSIZE`) and `IoBuf::filled` is their count.
- Open and rename leave their result in a queue the poll drains (a job that panics or is dropped still ends the operation
  with an error). Writes go in pieces of at most 256 KiB, since a write that extends a file is synchronous on NTFS. Paths
  near the Win32 limit go as verbatim paths. A ring whose completions cannot be read ends its operations with the error.

**Tests.** 45 tests run on every platform against a simulated `Sys` (every operation's success, error and short transfers,
the ring and its fallbacks, a full submission queue, the order across ring and port, a pull's `stop`, late and warning packets,
slot reuse, routes and generations, handle modes, pool failures). 16 run on Windows
only (`io/win/live.rs`: files, loopback TCP and UDP, accept, connect, open and rename, threads each with a ring), each twice:
with IoRing and forced onto the port. `.github/workflows/windows.yml` runs the crate's tests on a `windows-2025` runner on
pushes to `graph`.

## Dataflow sources: `euhedral-graph` (2026-10-26)

**What.** A new crate, [`euhedral-graph`](euhedral-graph/README.md), adds two kinds of `LatticeSource` that the
lattice's own polls drive, and the structures built on them: `Completions` (continuation frames behind markers,
timers and completion tokens), `AsyncIo` (io_uring file and socket operations whose completions are frames; Linux and
Android), `Sequencer`, `Join`, `LanePool` with `DeviceQueue` and `Marker`, and `StageGraph`. They are ports of
Euhedral-Inference's `runtime.graph` package (`StageGraph`, `LanePool`, `Join`, `AsyncReads`) and
`quantization.lattice` (`GpuCompletions`), and of Euhedral-Execution's `FrameSequencer`. `euhedral-core` is unchanged.

**Why.** A frame must not wait: a worker is a core. Work that finishes elsewhere (a device queue, a file, a socket, a
deadline) was left to the application to poll by hand. These sources make the completion itself a frame: the lattice
polls the source like any other, and the continuation runs on whichever worker it is routed to.

**How to use it.**
```rust
let (lanes, devices) = FakeDevice::pool(&["compute"]); // or your own DeviceQueue lanes
let completions = Completions::new(lanes.clone());
lattice.add_upstream(completions.clone())?;
let marker = devices[0].submit(cost, &[]);            // submit; this returns at once
completions.after_marker(marker, Box::new(next_frame)); // next_frame runs once the marker is reached
```
- A `StageGraph<Q>` runs a static DAG of stages per quantum `Q`, with submission, completion and external edges, a
  kill switch per quantum and a `retire` callback that receives the `QuantumOutcome`. Its stage frames go to a
  `QueueIngestSink`; ordered stages use the id hash (`StageSpec::ordered`), unordered ones `randomize_hash`. Frames keep
  the default routing policy.
- `GraphRuntime::retry_backstop` (default `DEFAULT_RETRY_BACKSTOP`, 20 ms) bounds how long a retried stage waits for
  a lane's progress.
- Features: `io-uring` (default; `AsyncIo`, Linux and Android only) and `testing` (`testing::FakeDevice`). Windows and
  macOS get everything but `AsyncIo` for now.

**Semantics.**
- `Completions` queries each pending token once per poll, emits continuations in registration order and honours the
  pull's `stop` (ordered frames go out through `request`'s pushes and the lattice's routing, so ordered lanes keep
  registration order). A frame whose kill switch is set is emitted anyway: the executor skips it and runs its
  `do_finally`, so `pending()` drains to zero. A registration after `complete` finishes its frame through `do_finally`
  and fails a debug assertion.
- `Completions::lateness_us` reports `(p50, p99, max)` in µs, each rounded up, from a `metrics::Histogram`: the maximum
  is exact, the percentiles are interpolated within a bucket (a quarter of the value wide).
- A `StageGraph` never scans for ready work: the last arrival at a stage publishes it. A quantum retires once none of
  its frames can run again and every lane it used reached its last marker, and not before every `QuantumRef` clone was
  dropped.
- `QuantumOutcome` is how a quantum ended; it is not `frames::Outcome` (how a pipeline chain ended).
- `AsyncIo` has one submission ring per submitting thread; an operation belongs to the thread that submitted it.

**Tests.** 75 unit tests at that point (`Completions`, `AsyncIo`, `Sequencer`, `Join`, `LanePool`, `StageGraph`, `FakeDevice`), the
README doctests, and `tests/credit_graph.rs`: a 4-worker lattice running a per-item stage graph with a `Sequencer`, a
`Join`, credit-bounded admission, a jump to a new generation and a pause, which fails if a frame callback runs over 200 µs without the OS
preempting it.

## Metrics restored (2026-10-24)

**What.** `euhedral-core` gets a [`metrics`](euhedral-core/src/metrics/mod.rs) module, the port of upstream's
`metrics` package (`ExecutionMetrics`, `CacheMetrics`, `MetricsAggregator`), which the port had dropped. Each fragment
worker and each cache registers meters in a `MetricsRegistry`; `MetricsRegistry::snapshot` and
`ControlPlaneLattice::metrics` read them all without stopping the workers. The fragment's cycle state has upstream's
two `FlowRecorder`s back, which feed the throughput summary and the two flow meters.

**Why.** Upstream reports latency, throughput, in-progress, backlog and cap-factor meters through Micrometer; the
port had the raw state (`in_progress`, `cap_factor`, the cache's count) but no way to read it as metrics.

**Departure from upstream: service time, not latency.** At the user's direction, RustEE has no `.execution.latency`.
Upstream's was a batch-end sample of a smoothed per-cycle service time (cycle time over frames). RustEE's
`.execution.serviceTime` summary records every frame's own body time: how long its `execute` takes to return. It is
`execute` only, not `do_finally` or the rest of the frame's lifecycle, and not the time a frame takes to get from
ingest to a CPU. Its percentiles are the frames'.

**How to use it.**
```rust
let registry = MetricsRegistry::new();
let config = LatticeConfig::with_metrics("app", registry.clone()); // or:
let fragment = FragmentConfig::default().with_metrics("app", registry.clone()); // fragments and their caches
// ... run the lattice ...
let snapshot = registry.snapshot(); // or lattice.metrics()
let p99 = snapshot.get("app.execution.serviceTime", cpu).and_then(|m| m.summary()).and_then(|s| s.percentile(0.99));
```
- `FragmentConfig` and `CacheConfig` have upstream's `metric_prefix()` and `registry()`, with `with_metric_prefix`
  and `with_registry` (`None` turns metrics off). `FragmentConfig::with_metrics` sets both its own and its cache
  config's, like `FragmentConfig.ofDefaults(metricPrefix, registry)`; `LatticeConfig::with_metrics` is
  `LatticeConfig.ofDefaults(.., metricPrefix, registry)`.
- `CloneableObject::metrics_registry` (default `None`) lets a lattice find its object's registry.

**Semantics.**

| Meter | Kind | Recorded | Upstream |
|---|---|---|---|
| `<prefix>.execution.serviceTime` | summary, ns | every frame, around its `execute` call in `AbstractExecutor::run` (`time_execute`) | replaces `.execution.latency` (`reportLatency` in `reportMetrics`) |
| `<prefix>.execution.serviceTime.flow` | flow, ns | after each productive cycle: the `FlowStats` of a recorder of the cycle's mean `execute` time | none |
| `<prefix>.execution.throughput` | summary, frames/s | at each batch end: the frame recorder's rate × 10^9 | `reportThroughput` in `reportMetrics` |
| `<prefix>.execution.throughput.flow` | flow, frames/s | after each productive cycle: the frame recorder's rate `FlowStats` | none |
| `<prefix>.execution.inProgress` | gauge | 1 while the worker is inside a cache take, a direct pull or a steal (`timed`) | `executionStarted`/`executionFinished` around `drainLocalCache`, `pullAvailableUpstream`, `stealWork` |
| `<prefix>.execution.frames` | counter | after each productive cycle | none |
| `<prefix>.cache.backlog` | gauge, frames | read at snapshot: the cache's count | `CacheMetrics` gauge on `TOTAL_COUNT` |
| `<prefix>.cache.capFactor` | summary | in `ControlPlaneCache::update`, the cap factor it set | `recordCapFactor` in `update` |

- **Execute timing.** `AbstractExecutor::run` wraps its `execute` call in `metrics::time_execute`. A metered worker
  installs its meters in a thread-local for its loop, so on that thread `time_execute` reads the clock before and
  after `execute` and records the difference; the finalizer is outside it. A frame that is not alive is not executed,
  so not timed; an `execute` that panics is not recorded. An executor that overrides `run` opts in by wrapping its own
  `execute` call in `time_execute`, and nothing else. An executor that runs frames on another thread is not timed.
  The decision tree's body cost keeps its own sampled timing of the push (one in 256), unchanged.
- **The recorders** are recorded where upstream's `recordProgress` records them, after each productive cycle and at
  the cycle's end time: the mean `execute` time of the cycle's frames (from the service-time summary's count and sum,
  so no further clock read) and the frames run. A worker reset starts them over, as `CycleState.reset()` does; the summaries
  stay cumulative.
- **Prefix:** `euhedral` unless set; blank means the default, and a trailing `.` is dropped (`metricName`).
- **Tags, per CPU:** `core` (the clone's core id) and `cpu`. Upstream has only `core`, so a core's two SMT workers
  share one Micrometer meter per name; here each worker and each cache has its own, which is what the user wants.
  `HistogramSnapshot::merge` combines them if a reader needs a core's total.
- **Summaries** are cumulative histograms of atomics: count, sum, max, and log2 buckets (each octave from `2^-16` to
  `2^48` split in four), so percentiles are within a quarter-octave. Negative and `NaN` values are ignored, as
  Micrometer ignores negative amounts.
- **Flows** are published by the worker through a sequence lock: the worker never waits, readers retry a read a write
  overlapped.
- **Lifecycle:** a fragment or cache registers when built and leaves its registry when closed or dropped (upstream's
  caches never removed their meters).
- **Cost.** No lock and no allocation on a worker's path; each worker owns its meters on their own cache lines.
  Without a registry a cycle pays one untaken branch, and each frame's `run` one relaxed load of a process-wide flag
  (and, once any metered worker has started in the process, a thread-local lookup) before calling `execute`. With
  one, each frame pays two clock reads and a histogram record, and each productive cycle up to about 30 ns, mostly the
  two `FlowRecorder` updates (`metrics_cost_per_cycle`, which records no `execute`: 21 to 22 ns over 4 to 8 ns off).
  Measured on an i9-14900K, in release, one SMT core's two workers running empty frames from an array sink
  (`metrics_overhead_per_frame`, medians of two runs of seven rounds, off and on alternating in one process): greedy
  mode 156 ns/frame off, 175 to 176 on (+19 to +20 ns, +12 to +13%); poll mode, with a cycle per one or two frames,
  244 to 246 off, 302 to 303 on (+55 to +59 ns, +22 to +24%). The user's frames run for milliseconds, so this is noise
  for them.
- `MetricsAggregator.getInProgressGauges(registry)` matched the latency suffix upstream; `in_progress_gauges` matches
  the in-progress suffix.
- No exporter: the `metrics` crate facade is push-based, so a bridge would either record through a global recorder on
  the hot path or poll snapshots on a thread of its own; an application can write the latter in a few lines.

**Tests:**
- `metrics/histogram.rs`: buckets and their bounds, recording, percentiles, `since` and `merge`, concurrent writers.
- `metrics/flow.rs`: publishing, no torn reads under a concurrent writer, `FlowStats` from a recorder.
- `metrics/tests.rs`: the names (upstream's, and service time) and prefix rules, nothing built without a registry,
  meters and tags, the aggregator lookups, sources leaving the registry, snapshots while four writers record.
- `config/*`: the prefix and registry settings and defaults.
- `control_plane/cache/tests.rs`: no meters without a registry; backlog and cap factor tagged with the core; closing or
  dropping a cache removes its meters.
- `metrics/tests.rs` also: `run` times `execute` alone on a thread with a sink, not a 3 ms `do_finally` and not a dead
  frame, and nothing without a sink; `time_execute` returns what `execute` returns.
- `control_plane/fragment/tests.rs`: no meters without a registry; both SMT workers and caches register, tagged;
  running workers record frames, throughput and flows while a reader snapshots; a cycle counts frames, feeds the
  service-time flow from the timed `execute` calls and reports throughput at batch ends.
- `impls/base_cloneable/tests.rs`: a metered lattice reports every worker's meters, every frame's `execute` timed,
  until closed; `the_service_time_is_execute_alone_not_the_finalizer`: 50 µs `execute`s with 2 ms finalizers record
  at least 50 µs each and under 1 ms.
  Ignored measurements: `metrics_cost_per_cycle` (fragment tests) and `metrics_overhead_per_frame`.

## Greedy, not drain, for holding a partition while its frames run (2026-10-23)

**What.** `ControlPlaneCache::drain` and `drain_while` are renamed `greedy` and `greedy_while`; the mode they make is
**greedy mode**, against **poll mode**. The tests and docs that named it "drain" follow.

**Why.** In RustEE, **drain** means stop accepting work and finish what is in flight (`set_drain_mode`, a draining
edge or vertex, `is_drained`, a shard draining its clones). **Greedy** means consume as fast as possible by holding
locks longer, which is what this take does: it holds a partition while it runs the frames it takes from it. One word
for both was confusing.

**How to use it.** Replace `cache.drain(..)` with `cache.greedy(..)` and `cache.drain_while(..)` with
`cache.greedy_while(..)`. Behaviour is unchanged. The queues in `euhedral-data-structures` keep their `drain*`
methods: there the word means taking items out of a container.

## Routing policy honoured by stealing and direct pulls (939ccfb, 2026-10-23)

**What.** Work stealing and a worker's direct pull from its upstreams now follow a frame's
[`RoutingPolicy`](euhedral-core/src/flow_control/mod.rs). Until this change, stealing stopped only at ordered frames.
So:
- an idle worker on any core could steal an unordered `CacheLocal` frame from the core it was routed to;
- a `SocketLocal` frame could be stolen across sockets;
- the direct path could run a `CacheLocal` frame bound to another core.

**Why.** The routing policy and the ordered flag are both binding. A frame's policy says how close to its origin it
must run. Routing already placed frames by it:
- the lattice's `route_to_socket` sends `SocketLocal` and tighter frames to the origin's socket;
- a shard's `route_to_core` sends `CacheLocal` frames to the origin's core.

Stealing and direct pulls must not undo that placement.

**How to use it.** Set the policy and the origin on the frame's header before it is published:
```rust
let mut header = FrameHeader::new(id_hash);
header.set_origin(euhedral_hardware_utils::affinity::current_cpu_info().copied()); // or the CpuInfo to stay near
header.set_routing_policy(RoutingPolicy::CacheLocal);
```
A frame with no origin, or with `Anywhere` (the default), goes anywhere, as before.

**Semantics.** `locality_allows(frame, here, queued)` in `control_plane/cache.rs` decides whether a worker on core
`here.0` of socket `here.1` may take a frame that another cache holds (`queued`), or that is still in an upstream
(`queued = None`). The cache that holds a frame may always run it.

| Policy | Who may take it from elsewhere |
|---|---|
| `Anywhere`, or no origin | any worker |
| `CacheLocal` | a worker on the origin's core only: its SMT threads, where `route_to_core` places it |
| `SocketLocal` | a worker on the origin's socket only |

**Fallbacks keep a frame stealable:**
- **`CacheLocal`, origin core inactive:** routing falls back to a hashed core. The frame then keeps to the origin's socket, so it is never left to one worker.
- **`SocketLocal`, origin socket inactive:** routing falls back to another socket. The frame then goes anywhere.

**Stealing:**
- `work_steal` and `work_steal_polled` stop, in each partition, at the first frame that is ordered or that its policy keeps where it is.
- `upstream_pull` (the direct path) stops before the first ordered frame and the first frame bound to another core, leaving both to the lattice's routing.
- Ordered frames are unchanged: only the owning cache's CPU runs them (see poll mode below).

**Tests** (`control_plane/cache/tests.rs`, `impls/base_cloneable/tests.rs`):
- `locality_allows_what_each_routing_policy_lets_leave`: the predicate for every policy and fallback.
- `stealing_leaves_cache_local_frames_to_their_core_in_greedy_and_poll_mode`.
- `a_cache_local_frame_behind_a_blocking_one_waits_for_its_own_core`.
- `socket_local_frames_are_stolen_only_on_their_socket_and_anywhere_frames_by_all`.
- `a_cache_local_frame_that_fell_back_to_another_core_stays_stealable_on_its_socket`.
- `upstream_pull_leaves_a_frame_bound_to_another_core_to_routing`, `upstream_pull_runs_a_frame_bound_to_its_own_core`.
- `cache_local_frames_behind_a_blocking_one_stay_on_their_core_in_both_modes`: on a real lattice of two cores, 64 `CacheLocal` frames queued behind a blocking one run only on their core, in greedy and in poll mode. Before the change, the other core ran them.

## Poll mode (8cb789d, 845d5e9, 2026-10-23)

**What.** A worker whose max batch is at most `FragmentConfig::POLL_MODE_MAX_BATCH` (2) **polls** its cache instead
of taking from it greedily.
- **A poll takes one frame at a time,** holding the frame's partition only while it takes the frame out.
- **It steals the same way.**
- **So a frame that blocks no longer holds up the unordered frames queued behind it:** idle workers steal them.

**Why.** The two modes exist for two kinds of work:
- **Greedy mode is for short frames.** A greedy take holds a partition while it runs the frames it takes, so the consumer consumes them as fast as it can without touching the producer side. If one of those frames blocks, though, it holds up every frame queued behind it in its partition, and work stealing passes the held partition over.
- **Poll mode is for lattices that run slow or blocking work.** Each frame costs the partition hold once, and in exchange no partition is held while a frame runs.

**How to use it.** Give the lattice's fragments a max batch of 2 or less:
```rust
let fragment = FragmentConfig::default()
    .with_max_batch_size(NonZeroU64::new(FragmentConfig::POLL_MODE_MAX_BATCH).unwrap());
assert!(fragment.polls());
let config = LatticeConfig::new(Arc::new(BaseCloneableObject::new(fragment, DefaultExecutor::new())));
```
- **`FragmentConfig::polls()`** says whether a config's workers poll. The fragment's cycle uses it to choose `poll` or `greedy` for its own cache, and `work_steal_polled` or `work_steal` for stealing.
- **A process can run lattices in both modes,** for example one greedy lattice for short frames and one polling lattice for blocking frames, each on its own CPUs (`LatticeConfig::allowed_cpus`).

**Semantics:**
- **`ControlPlaneCache::poll(consume, limit)`** moves up to `limit` frames into `consume` one at a time. While `consume` runs a frame, that frame's partition is free.
- **`poll_while(consume, stop, limit)`** does the same, but leaves each partition at its first frame that `stop` matches. Its walk starts one partition further on each call, so a busy partition does not starve the others.
- **`work_steal_polled`** is `work_steal` over `poll_while`: a stolen frame that blocks does not hold up the victim's partition.
- **Ordered frames keep their order with the hold released:**
  - only the cache's owner takes them;
  - stealers stop at an ordered head, and an SMT buddy takes from its own cache;
  - the owner runs them one after another.
  - So an ordered stream runs on its owning CPU, one frame at a time and in sequence, while unordered frames are stolen around it.
- **The routing policy limits polls and stolen polls** just as it limits greedy takes (see the entry above).

**Tests:**
- **`config/fragment_config.rs`:**
  - `workers_poll_at_a_max_batch_of_two_or_less`.
- **`control_plane/cache/tests.rs`:**
  - `a_poll_frees_the_partition_while_its_frame_runs`, `a_greedy_take_holds_the_partition_while_its_frames_run`;
  - `polls_take_one_frame_at_a_time_in_order_and_leave_ordered_heads_to_the_owner`;
  - `polls_walk_every_partition`.
- **`impls/base_cloneable/tests.rs`**, on a real SMT core:
  - `a_polling_lattice_runs_the_frames_queued_behind_one_that_blocks`: in poll mode the 512 unordered frames queued behind a 2 s blocker all run within a second. In greedy mode, 21 of them wait for it.
  - `a_polling_lattice_runs_ordered_frames_on_their_own_cpu_in_sequence_while_others_steal` (845d5e9): two ordered streams, one per SMT thread. Each runs only on its own CPU, one frame at a time and in sequence, while both workers steal the 20 µs unordered frames queued between them. Stealers take only unordered work.
