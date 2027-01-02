# How the trust is checked

The `verus_trust` source check classifies the Rust files it scans.
It skips each member's `probes/` directory. The [probe runner](../../scripts/verus/probes.py)
checks the [weak memory cases](../../euhedral-weak-memory/probes)
separately, including examples that must fail verification.

- `// verus: proven` marks source for the release checks. Verus checks the
  active implementations against their specifications. The separate
  source and VIR audits check coverage within the supported syntax.
- `// verus: trusted` marks hand-reviewed code. Each edit changes the
  file's recorded digest. Trusted files can contain verified functions
  alongside unchecked bodies, axioms, native glue and external specifications.
- A plain file has no label and no Verus code.

The workspace test [`verus_trust`](../../tests/verus_trust.rs) checks
source tokens and lines against the rules for each label. Run it with
`mise exec -- bash scripts/ci/workspace_checks.sh`. Reviewers still
check the assumptions and whether each contract states the public behavior.

| Label | What the check requires |
| --- | --- |
| proven | The general `#[verifier::...]` attributes are `rlimit`, `opaque`, `type_invariant`, `spinoff_prover`, `loop_isolation`, `accept_recursive_types` and `reject_recursive_types`. The check rejects `axiom`, `external...` attributes, `assume`, `admit` and `include!`. Build switches and proof-only code follow the restrictions below. |
| trusted | Each file's SHA-256 appears in its crate's manifest. Additional rules check specific native dispatches and trusted declarations. |
| plain | No `verus!`, no `verifier::` attribute, no `verus_keep_ghost`, no Verus crate (`vstd` and the like). |
| any | A label must match the first line exactly. The check rejects a misspelled or misplaced marker. |

## Code included in a proven file

The general build switches are `#[cfg(verus_keep_ghost)]` and the
lint-only `cfg_attr(not(doc), allow(...))`. An ordinary unit test uses
`#[cfg(test)]` followed by its `#[path]` at the end of its module.
An ordinary proof module can use a conventional external module declaration
under `#[cfg(verus_keep_ghost)]`. For a sibling `verus/` directory, follow
the guard with `#[path = "verus/name.rs"]` and `mod name;` on separate
lines. The host and leaf both carry the proven label. The leaf contains
specifications and proofs and must be reachable in the release Verus build.

Two queue modules mount private proof callers under
`#[cfg(verus_keep_ghost)]`. The [queue core](../../euhedral-data-structures/src/queues/core.rs)
mounts the [pending publication caller](../../euhedral-data-structures/tests/unit/queues/core/pending.rs).
The [partition dispatcher](../../euhedral-data-structures/src/queues/partitioned.rs)
mounts the [clear callers](../../euhedral-data-structures/tests/unit/queues/partitioned/clear.rs).
The check requires each exact private declaration once in its own module
and a proven label on both the module and the caller. Release verification
includes these callers even when ordinary unit tests are disabled.

The source and lock checks use the running package's manifest directory
when Cargo supplies it. A shared build directory can reuse a test binary
compiled in a different checkout.

Verus-only source in a `verus/` folder or under the ghost switch uses
specifications, proofs or `tokenized_state_machine!`. Modules under that
switch must have separate files with their own labels. Scoped exceptions
have additional checks.

Outside `euhedral-weak-memory/src/`, the check permits only listed
`vstd` paths, written in full. It allows `vstd::prelude::*` and rejects
other globs and brace groups. It also excludes `struct_with_invariants`
and `atomic_with_ghost` to prevent use of raw invariants and sequentially
consistent atomics from `vstd`.

## What the retry exceptions allow

`exec_allows_no_decreases_clause` allows an executable loop to run
without proving when it finishes. Verus still checks the body and its
invariants, and each return must meet the contract. These checks alone
establish neither individual termination nor system-wide progress.

| Operation | Sites | What can repeat |
| --- | ---: | --- |
| Pool metadata and tagged heads | 10 | Three size-class scans or reservations, five tagged head operations, one pin attempt and one free-ID claim |
| Pool epochs and cohort heads | 4 | Epoch allocation, push, pop and detach |
| Queues | 5 | Two reservation paths and three clear operations |
| Atomics | 5 | Integer transform and combine, and floating-point add, transform and combine |
| Synchronization | 4 | Two waits and the push and seal operations on a take-all stack |

The four epoch and cohort exceptions apply to those four methods.
The tagged heads, pinning and bitmap paths have separate checks.

The source check allows `exec_allows_no_decreases_clause` for three size-class
pool methods at their exact paths and implementation declarations.
`Credits::reserve_with_progress` retries the credit CAS in
`pool/size_class_pool/available_slots/credits.rs`. `AvailableSlots::claim_from_word`
retries the word CAS and `AvailableSlots::scan_after_miss` repeats the fallback
sweep in `pool/size_class_pool/available_slots.rs`. Verus checks the executable
bodies and partial-correctness contracts. The
[allocator proof](../../euhedral-data-structures/proofs/pool/size-class-pool.md)
states the remaining manual progress argument.

The banked stack checks the head acquisition loops in
`FastHead::guard_current` and `FastHead::current_tagged`, plus the
`pop_tagged`, `push_tagged`, and `detach_tagged` retry loops. The source
check allows the decreases exception and the proof-only loop attribute
on those methods in `pool/banked_lifo/banks.rs`. Verus checks the executable
bodies and their partial-correctness contracts. The
[banked stack proof](../../euhedral-data-structures/proofs/pool/banked-lifo.md)
records the remaining progress obligations.

The raw pin attempt `BankedLifo::try_pin_record` in `pool/banked_lifo/pin.rs` also
carries the decreases exception. Verus checks its executable body and
partial-correctness contract. Each lost strong comparison advances the
observed count timestamp. Verus checks this local retry bound and the
conflicting selector when the pin samples zero. The
[execution argument](../../euhedral-data-structures/proofs/pool/banked-lifo-progress.md)
relates count changes to the finite candidate history.

The metadata bitmap uses a checked `FreeIds::claim_word` retry loop. Its
source exception covers the decreases clause and the proof-only loop
attribute. The fixed-length initialization and prefix loops use checked
decreases clauses.

The [epoch allocation retry](../../euhedral-data-structures/src/pool/banked_lifo/epoch_allocate.rs)
uses the decreases exception only on `BankedLifo::new_epoch`. The source
check requires its verified receiver, native signature, single retry
loop, bounded allocation call and progress check. A pin on the method
body checks that the returned history is the same accumulator extended
on every miss. Verus ties success to the charged allocation.
Each miss preserves that charge and witnesses
a later bitmap revision. A caller can lose repeatedly while other
threads change the bitmap. System-wide progress still needs a separate
argument.

The [cohort push retry](../../euhedral-data-structures/src/pool/banked_lifo/cohort_push/retry.rs)
uses the decreases exception only on `BankedLifo::push_cohort`. The source
check requires the verified receiver, exact method signature, one loop,
and one call to the checked push attempt. A method pin fixes the history
append and return. Verus checks that every failed attempt supplies the
next attempt's slot custody and that the final attempt installs the
reserved slot. This leaves system-wide progress as a separate obligation.

The [cohort pop retry](../../euhedral-data-structures/src/pool/banked_lifo/cohort_remove/retry.rs)
uses the decreases exception only on `BankedLifo::pop_cohort`. The source
check requires the verified receiver, exact method signature, two loops,
and calls to the checked admission, retry, and detached fallback helpers.
A method pin (`POP_RETRY_SHA256`) fixes the loop control flow and return
handling. Verus checks that an empty return carries an observed empty
cohort sample and that a non-empty return supplies slot custody and its
head attachment. System-wide progress remains a separate obligation.

The [cohort detach retry](../../euhedral-data-structures/src/pool/banked_lifo/cohort_detach/retry.rs)
uses the decreases exception only on `BankedLifo::detach_cohort`. The source
check requires the verified receiver, exact method signature, one loop,
and one call to the checked detach attempt. A method pin (`DETACH_RETRY_SHA256`)
fixes the loop and return handling. Verus checks that an empty return carries
an observed empty cohort sample and that a non-empty return supplies the
owned detached chain, its per-slot head attachments, and its returning actors.
System-wide progress remains a separate obligation.

The [size-class drain guard](../../euhedral-data-structures/src/pool/size_class_pool/drain_guard.rs)
holds the `Drop` implementation for `DrainGuard`, the cold default-capacity
panic helper, and the erased native aliases for `ValueVault` and
`SizeClassPoolAccess`. It is labeled `trusted` and pinned as a whole in both
`euhedral-data-structures/verus-files.toml` and `SIZE_CLASS_DRAIN_GUARD_SHA256`
in `tests/verus_trust.rs`. Review changes to that file and
its SHA-256 pin together.

`NextLink::allocate` has one bounded initialization loop in
`pool/banked_lifo/link.rs`. The source check permits the proof-only loop
attribute there. The invariant and decreasing number of uninitialized
links are both checked.
`Record::allocate` uses the same proof-only loop attribute in
`pool/banked_lifo/record.rs`. Its decreasing count and invariant cover
the eagerly initialized records, their bitmap keys, and the zero-count
receipts passed to the allocator.

The two parking methods in `euhedral-data-structures/src/sync/waiters/wait.rs` may use
`#[verifier::exec_allows_no_decreases_clause]`. A caller can wait for a condition that never becomes
true, and the OS can wake it spuriously. Their loop isolation setting lets each exit carry
its checked observation to the return contract. Verus checks the loop bodies, invariants, and
return contracts. The token check accepts this attribute combination only on those methods
and only under `verus_keep_ghost`.

The token check permits `#[verifier::prophetic]` on the listed collection and
queue specifications and on the exact `Owned::write_transition` declaration.
The marker lets these specifications refer to the value at the end of a borrow
or to a callback or iterator observation. Verus still checks their bodies.

For drains the [declaration check](../../tests/verus_trust/rules.rs)
matches the complete specification signature under its direct owner inside
the file's Verus block. It covers the single-consumer `checked_prefix`,
the partition batch predicates `delivered` and `tested`, the free functions
`all_delivered`, `batch_callbacks` and `callbacks_ready`, and the traversal
trait's `future_partitions`, `ready` and `recorded` in the trait and both
consumer implementations. An executable function or a declaration inside
a different owner cannot use that permission.

The public `Waiters::wake_all` entry acquires and consumes one list lease. The
source check rejects a second acquisition or wake in that wrapper. Verus proves
the acquired snapshot is drained and one unpark obligation is consumed per entry.
The native guard drops before the notifications through Rust destructor dispatch.

The synchronization trust check (`sync_trust_problems` in
`tests/verus_trust/rules.rs`) pins the exact count of
`unsafe impl` blocks across `euhedral-data-structures/src/sync/`
(`claim_cell.rs`: 3, `mailbox.rs`: 2, `owned/trusted.rs`: 1, `take_all.rs`: 2,
and 0 elsewhere) and pins the `CompletionHook` adapter in
`euhedral-data-structures/src/sync/completion_hook.rs` so it holds one
`assume_new`, stores only `protocol: registration::Hook<Callback>`,
delegates `Default` to `Self::new()`, and forwards `new`,
`register`, and `fire` directly to `registration::Hook`. The CAS retry
exception also covers `TakeAllStack`'s checked `push` and `seal` loops in
`euhedral-data-structures/src/sync/take_all/checked.rs`, where a competing
pusher or sealer can force a retry while Verus still checks every loop body,
invariant, and postcondition.

The audit accepts the executable termination opt-out on the named integer
and floating-point CAS retry methods. A competing writer can make any
attempt lose, and a weak exchange can fail spuriously. The exception
matches the file, direct implementation, and method name. Verus checks each
attempt's bounds, effects and return contract. The VIR audit checks for
the corresponding body.

The same scoped decreases exception applies to three bounded multi-producer
queue loops at their exact paths and declarations:
`Core::mp_claim_bounded_loop` in `queues/core/mp_reserve.rs` (tail and epoch
CAS retry under concurrent producers), `Consumer::clear_bounded` in
`queues/queue/role_types/spsc_drain.rs`, and `Consumer::clear_bounded_single`
in `queues/queue/role_types/mpmc_ops.rs` (draining batches until a pass
observes an empty front under concurrent producers). Verus checks the bodies,
invariants and results on return. Competing offers can prevent an
individual caller from finishing. The per-observation counter-cycle bounds used by
`Core::mp_claim_bounded_loop` live in the trusted boundary
`queues/sp_access/native/counter_limits.rs` (`load_tail_obs`, `load_epoch_obs`,
`load_head_obs`, `tail_cas_no_wrap`, `epoch_renewal_cas_no_wrap`, and
`bounded_refusal_head_no_wrap`), coupled to linear tracked observation tokens
(`LiveTailObs`, `LiveEpochObs`, and `LiveHeadObs`) consumed by value at each
dependent executable step. The age of each sample remains an assumption.

The source check rejects literal `requires false` clauses in proven files. Growing slot selection (`sc_slot_select`, `sc_slot_select_step`,
`sc_advance_chunk_spsc`, and `sc_advance_chunk_unified` in `slot_selection.rs`
and `growing_handoff.rs`) proves the bounded two-iteration `LINK` traversal
directly across both single-producer and multi-producer queues. The check
is textual: it refuses a clause that is `false`, `!true` or a parenthesized
`false`, as well as the last expression of a block that is one of the clauses
(`({ let k = ..; &&& a &&& false })`). It does not look inside a call, a
generic argument list or a struct literal (`s == S { a: 1 }, false` and
`x matches S { a, .. } && b, false` are not caught), so it cannot catch every
contradiction. It guards against honest mistakes.

`Consumer<T, Single, S>::clear` in `euhedral-data-structures/src/queues/queue/spsc.rs`
carries a scoped `exec_allows_no_decreases_clause` exception. Each inner
`sc_drain` pass is bounded and proven to terminate, but a concurrent producer
can continuously replenish an unbounded queue while `clear` repeats full
`u64::MAX` passes. The source check matches the exact file, `impl`, and `clear`
method signature. Verus checks the loop body, invariant and return
contract.

## Native queue dispatch

A callback's Verus contract can hold for two successive calls on the
same argument. The [drain source check](../../tests/verus_trust/drain_callbacks.rs)
therefore records the reviewed method bodies from the public queue and
partition adapters through the consumer's slot operation. It includes
the branch that stops at the held item and the branch that advances the
head and calls the consumer. An extra call, a changed stop decision, or
a changed argument in a forwarding method requires review. The check
preserves executable expressions inside Verus macros and skips explicit
proof blocks. It checks source tokens without resolving names.
Verus checks the ticket, value, callback result and final queue state
along those paths.

The checked queue methods depend on the handoffs listed in the
[data structures manifest](../../euhedral-data-structures/verus-files.toml).
The proof build and native Rust use different dispatch in several places.

- Handle destruction in `queues/queue/role_types/role_drop.rs` forwards
  single-role handles to the checked release. The last owner enters the
  [cleanup walk](../../euhedral-data-structures/proofs/queues/automatic-cleanup.md)
  through `queues/core/trusted_drop.rs`. Native ownership and destruction
  supply exclusive access to that cursor and the remaining allocations.
- The same file holds the core's thread-safety declarations, unique-owner
  batch configuration and unwind guards for the consumer lock and head
  publication. The consumer claims adapter in
  `queues/queue/consumer_claims/trusted.rs` also handles unwinding.
- The native `Sink::push` implementations and the proof build's
  `SinkPush::push_with_view` methods meet in `queues/queue/sink/trait_def.rs`.
  The source check pins the forwarding calls for vectors, deques, plain
  queues and both producer modes. The payload and refusal contracts of
  the destinations apply through those calls. A custom sink defines its
  own behavior.

The [single-role checkout audit](../../tests/verus_trust/role_checkout.rs)
checks the queue module mounts, implementation headers, receipt factory
and method bodies along both checkout paths. The private fields make
the whole receipt module a construction boundary. Before changing a pin,
check the selected flag and the single strong Acquire compare-exchange
with Relaxed failure, then trace its result and receipt to the public
wrappers. Check method resolution through the shared Arc in both builds.
The [role proof](../../euhedral-data-structures/proofs/queues/single-role-handles.md)
explains which history facts Verus establishes independently.

The queue's inline `QueueWord::release_head_word` performs one Release store.
The source check permits `#[verifier::atomic]` on that exact leaf and
requires both head publication paths to call it. Verus checks the body and
rejects a second atomic operation.

The atomic traversal and callback audit checks the named methods for a
single loop with the recorded operations directly in its body. An extra
load can leave a thread view unchanged, so the audit also checks effectful
call sites and view arguments throughout the method. The `next_u64` body
check requires a single TLS advance and passes that step to the verified
mixer and receipt. The scoped source checks run alongside Verus's view and
result proofs.

The chunk reuse teardown uses a Verus-only statement attribute for the
invariant and decreasing count on its bounded loop. The source check binds
that attribute to the teardown loop and checks the shared Rust traversal,
including recovery of each cell before the cursor advances.

Verus checks both producer fill loops and their public return contracts.
The source pins also bind the multi-producer `mp_fill` and `mp_reserve`
dispatch, the multi-producer entry and the vector prefix cursor in
`queues/core/assembly/mp_reserve.rs`, `queues/vec_prefix.rs`, and
`queues/queue/role_types/multi_producer.rs`. Single-producer
`offer`, `fill`, `sp_offer`, `sp_fill`, `sp_make_room`, `sp_refresh_credit`,
and `sp_grow` are verified directly by Verus in
`queues/queue/role_types/single_producer.rs` and
`queues/core/assembly/single_producer.rs`; the source check forbids duplicate
definitions in `queues/core.rs`, `queues/queue/spsc.rs`, and `queues/queue/mpmc.rs`,
enforces the `Growing` receiver on `sp_grow`, and audits the single-producer atomic word
effects in `queues/sp_access/native/spsc_words.rs`.
The batch loop pin binds one callback invocation to each moved index and
item. The pins include literal values so changes to the dispatch and
reservation counts require review.

The multi-producer reservation loop in
`euhedral-data-structures/src/queues/core/assembly/mp_reserve.rs` permits
`exec_allows_no_decreases_clause` strictly on `Core::mp_reserve` and permits
the proof-only loop specification attribute only on `Core::mp_reserve`'s retry
loop and on `Core::mp_fill`'s decreasing drain loop (`decreases incoming.len()
- drain.cursor()`). Competing producers can retry `mp_reserve` indefinitely,
so Verus checks its partial-correctness contract. The fill loop proves
that each successful batch reduces the number of items left. Its individual
reservation calls can still retry indefinitely. The workspace test
`only_mp_reserve_may_omit_its_decreases_clause` rejects the decreases opt-out
on `mp_fill`, `mp_offer` and helpers in that reservation module. The allowed
`vstd` path list includes `vstd::tokens::CountToken` for the proven sliding-floor
cycle budget machine in `sp_access/verus/multi_producer/cycle_budget.rs`.

A crate with labeled files builds on labeled workspace crates and pinned Verus crates.
The production core crate also uses the workspace hardware utilities at version
`=0.1.0` and `log` at `=0.4.34`. The checker restricts these two dependencies to
those specifications in core. Hardware discovery and logging remain outside
the proof. The workspace root cannot patch or replace these dependencies.

The PlainQueue callback boundary also checks the executable shape of its two
[invocation helpers](../../euhedral-data-structures/src/queues/plain_queue/callbacks/invocation.rs).
Verus verifies their callback preconditions, results, and trace updates.
The source rule requires exactly one executable invocation per recorded
transition, since the verifier's callback contract does not count calls.
The source check also pins the entire callback owner, including
construction and receipt finalization. This covers the executable
guarantee that the original closures stay attached to their tracked
history through finalization. Verus still verifies the owner. Review
changes to the owner and its SHA-256 pin together.
[Callback owner](../../euhedral-data-structures/src/queues/plain_queue/callbacks.rs).

## File manifests

Label an ordinary proof file `// verus: proven` and declare it under
`#[cfg(verus_keep_ghost)]` in the owning module's `verus/` folder.
For a workspace crate's first proof, enable `verify = true` under
`[package.metadata.verus]` in its `Cargo.toml`. Give the crate a
`verus` feature when it needs proof-specific Cargo dependencies.

Refresh the crate's `verus-files.toml` from its labels:

```sh
VERUS_FILES_UPDATE=1 mise exec -- bash scripts/ci/workspace_checks.sh
```

Review the inventory diff with the source changes. Each inventory records
proven paths and the SHA-256 of trusted files. The source check rejects
missing, stale or unexpected inventories. A crate with trusted files
alone can keep an inventory without enabling a release proof job.
CI discovers verified crates from their Cargo metadata and inventories,
so adding a crate or module requires no shared list edits.

Labeled native modules must be connected to the crate's conventional
`src/lib.rs` library root. Library root overrides fail the check.
The check follows Rust module declarations and explicit paths in inline and
file modules. An unresolved configuration counts as possible in native
builds and cannot establish coverage in release Verus builds. Conditional
module paths are rejected when their declaration could be active. Proven files must be
reachable in release verification. The audited native leaves under
`verus/` keep their existing scoped exceptions.

## Release coverage

The CI `verus` job runs with `--release` and `--log vir`.
Each crate with proven files and each workspace member with
`[package.metadata.verus] verify = true` must supply a distinct log with an
executable or proof body from one of its own proven files.

`scripts/verus/vir_trust.py` compares named executable and proof definitions
in active proven files, including mounted proof clients, with the functions
in that log. It follows the release module tree and configuration, tokenizes
multiline declarations and counts each invocation of a supported local
single-arm method macro. A match needs the right source file, module, name,
mode and source position. A trait signature ending in a semicolon supplies
no implementation. A default method needs its own body even when an item
macro follows it or an implementation inherits it. The standard iterator
size hint can be inherited from the standard library.

Before following the item structure, the scanner indexes named `fn` tokens
and references to local macros that define functions. It checks nested
definitions in expression blocks and in signatures, including const
arguments and array lengths. An inactive list element ends at its own
boundary. A macro definition contributes functions at each active call.
A trailing optional group can supply arguments inside a signature or
call. Each active invocation still needs its own method bodies. The
checker rejects optional items, conditional attributes supplied by such
a group, unaccounted tokens and indirect template references.

For an external stub produced by `#[verus_spec]`, the full path, including
the implementation number, identifies one `_VERUS_VERIFIED_` twin.
The mode and signature span must match. When the verifier splits a
signature, the twin instead spans the exact specification attribute in
a compiler expansion. Each repeated template method needs a distinct
expansion per invocation. Methods in one generated implementation share
that expansion.

The typed VIR block for a function or method must span its source braces
in the original file and compiler context, including when the
signature was split. The pinned printer can wrap a block that never returns
in a conversion at the same span. A derived method instead spans the
derive name. A duplicate path, unmatched stub or missing definition fails
the check. The check also rejects unchecked bodies, assumptions and
external specifications outside the recognized exceptions.

Generated state-machine token methods need the exact source span of a
recognized invocation and a unique path in one compiler expansion.
Only the machine itself owns generated assumptions. It and its direct
`show` and `take_step` modules own generated external bodies. For machines
without a type parameter, the log can also omit the span on a numbered
field projection. That projection must occur once in the first implementation
and share its index with at least two generated variant projections.
Handwritten inductive lemmas keep their own source spans. The
`objective_tokens!` macro can emit a `const _` in its own module.

The comparison checks representation in the release log. The source scanner
handles the Rust and Verus forms used here, including common derive methods,
without independently expanding arbitrary macros. The span checks rely on
the verifier's log and do not authenticate an expression's contents.
The comparison does not require a body for each spec function, audit
restrictions on associated types, or establish a separate solver verdict
for each function. The verifier reports aggregate results for each crate.

The audit recognizes the pinned verifier's inferred resolution records for enum moves. In the
named pool, cleanup, and completion methods, these records must test the exact enum variant, resolve its
matching payload and type, and use the verifier's inferred read kind for both reads.
In `FastHead::guard_current`, the record must refer to the success payload of
`attempt: Result<BankReader, u64>`. In `FastHead::pop_tagged`, it must
refer to the success payload of `current: Result<(u64, BankReader), u64>`.
In `OwnedChain::apply` and `ChainEditResult::lost`, the record must refer to the first payload of
`edit` with the exact `Push` or `Pop` type. The completion journal combines ghost event facts, persistent claim receipts,
and a map whose keys and values must be objective. Verification covers the release build.
The debug build can add code under `cfg(debug_assertions)`.

`scripts/verus/check_verified.py` checks the output of the verify step itself: it fails unless Verus printed a
`verification results` line with a nonzero count and no errors for vstd and each crate. The checker also rejects
diagnostics about automatic quantifier trigger selection. A run that only compiles the crates exits 0 and verifies
nothing, so the exit status alone proves nothing. The proof actions use the Rust toolchain binaries directly so shell
wrappers cannot drop the environment variables that tell Verus which crates to check.

The audit requires active module declarations to resolve to their source files.
A production
source with executable definitions keeps its native module identity.
The audit rejects a proof source that shadows a native module defined by
another file or an inline declaration. An exception needs review when
a historical proof build mounts a production source under a different
module identity, or when proof coverage depends on an unchecked body or
external specification. Core's [mount manifest](../../euhedral-core/verus-mounts.toml)
pins the native and release identities of its historical mounts. It also
records existing required coverage, including spec-only baseline modules.
The audit rejects relabeling a baseline source as trusted or removing its
checked body. Discovery covers ordinary new proof modules without extending
the baseline.

The [core proof module](../../euhedral-core/src/verus/mod.rs) loads
production ingest, frame and selected flow-control operations by path.
The shared flow-control module supplies the other verified operations.
These sources appear in the core file list and supply checked bodies at
their production paths. Frame adapters and the batch cursor are pinned to the native calls
and argument bindings reviewed for the proof. For the
[default frame methods](../../euhedral-core/proofs/frames/ownership.md#default-frame-methods),
the source checks tie the trait bodies to the checked operations for success,
forwarding and consumption. The effects of a recycle override and native
destructors remain outside the proof. The
[flow-control proof index](../../euhedral-core/proofs/README.md#flow-control)
describes the verified ownership and routing operations and their native
callback boundaries.

The release audit compares the
pinned verifier's inferred enum-field resolutions in frame operations with
the reviewed function paths, expression shapes and counts. These resolutions
use the compiler's synthesized spec reads. The comparison ignores expression
locations and renumbers local identifiers by declaration order while
retaining their kinds and binding identity across the function. Missing,
duplicate or altered resolutions and explicit source assumptions fail the audit.
### Verify a crate locally

Install the [pinned Verus release](../../scripts/ci/verus-version) on
`PATH`. From the workspace root, run the verifier and audit the same
checkout. This example checks core using Bash:

```bash
set -eo pipefail
mkdir -p target
work=$(mktemp -d "$PWD/target/verus.XXXXXXXX")
package=euhedral-core
REAL_CARGO="$(command -v cargo)" CARGO="$PWD/scripts/verus/route_vir.py" \
  VIR_PACKAGE="$package" VIR_OUTPUT="$work/vir" CARGO_TARGET_DIR="$work/target" \
  cargo-verus verus focus --locked --release -p "$package" --features verus \
    -- --log vir 2>&1 | tee "$work/verify.log"
python3 -I scripts/verus/check_verified.py "$work/verify.log" "$package"
python3 -I scripts/verus/vir_trust.py "$work/vir" core
```

Omit `--features verus` for a crate without that feature. The audit's
crate selector is the Cargo package name, with aliases `weak`,
`structures` and `core` for the existing roots. For weak memory, use
`verify` in place of `focus` and include `vstd` before the package in
the verification-count check. CI also runs the independent weak-memory
probes.

### Proof build inputs

Each Bazel action includes the locked sources of its dependencies and
builds their specifications. Each job checks the verification counts and
audits its compressed VIR even on cache hits. The Objective audit runs separately from the
release proof jobs. The actions use
fresh target directories, offline vendored sources, the pinned Verus
bundle and a digest of the Rust toolchain. Gitea pull requests can read
the protected cache. Proof jobs that run on main publish results for later
pull requests. When CI reuses successful pull request checks for a verified
merge push, it skips the proof jobs and adds no protected cache entries.
A later pull request may have to build proof actions whose keys are missing
from the protected cache.

`scripts/verus/objective_audit.py` checks that every vstd and workspace type that can hold a permission or a view is
classified in `scripts/verus/objective-audit.txt`, and that no crate but `euhedral-weak-memory` writes an `Objective`
impl by hand. The labels do not say which types are objective; the compiler's `Objective` bound is the guard.

A trusted file may hold anything (a relaxed ordering, a view made from nothing, a raw `AtomicInvariant`): it is
reviewed as a whole, and its hash marks each change for review. A proven file outside `euhedral-weak-memory/src/`
names no raw `AtomicInvariant` and no sequentially consistent vstd atomic (rule "vstd name").

The weak-memory crate pins the native Boolean event adapters and the two
RC11 fence implications in its trusted manifest. The probes check the
identity and ordering premises and reject cursor transfer. The
[full-fence proof guide](../../euhedral-weak-memory/PROOFS.md#full-fence-event-binding)
records the Rust-to-RC11 interpretation reviewed for that boundary.
