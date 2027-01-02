# Proof index for euhedral-core

## Ingest

- [Queue](ingest/queue.md) tracks a publication to its matching consumer handoff.
- [Single-use source](ingest/single-use.md) retains the stopped frame for a later request.
- [Fixed batch](ingest/fixed-batch.md) preserves publication order even for equal inputs.
- [Dead-letter delivery](ingest/dead-letters.md) returns a refused payload and checks liveness before handling it.
- [Pipeline runner](ingest/pipeline_runner.md) follows admitted chains through handoff, cancellation and reporting.

## Frames

The [frame module](../src/frames/mod.rs) defines the generic frame and
its handles. [Base operations](../src/frames/base) include the header,
compact results and shared batch loop. The [Verus clients](../src/frames/verus)
check default methods, ownership, placement and atomic ordering.

- [Ownership and defaults](frames/ownership.md) cover exclusive moves,
  downcast refusal, compact results and the four default methods of `Frame`.
- [Headers](frames/header.md) cover placement restoration, routing hashes,
  origin encoding and kill switches.
- [Frame forms](frames/forms.md) cover batch iteration, task invocation,
  one-shot continuations, callback results and benchmark seeds.
- [Step and pipeline frames](frames/pipeline.md) cover action selection,
  payload updates, stage transitions, routing and reporting arguments.

The [switch](frames/header.md#ordering-proof-handles) and
[seed](frames/pipeline.md#seed-ordering-proof-handles) proofs use the
ordering handles exported by `euhedral_core::frame_ordering`.

## Generics

- [Interfaces](generics/interfaces.md) separate recommended pull behavior
  from checked defaults and ownership transfers. Third-party implementations
  of required methods and overrides are outside the proofs.
- [Default executor operations](generics/executors.md) cover dispatch,
  finalizer selection, batch order and recovery under callback contracts.
- [Source access](generics/source-cell.md) tracks the exclusive permit from claim to release.
- [Receiver publication](generics/downstream-slot.md) connects a live observation or
  notifying completion to the installer's original view. For overlapping attachment
  and completion, the proof identifies one notification owner given a valid order
  of SeqCst events and agreement on the history entries they read.
- [Admission and drain](generics/drain-count.md) cover refusal, closing and the unique transition to closed and empty.
- [Key ownership and pacing](generics/key-slot.md) cover key transfers, polling windows and deadlines.

Verus clients import `ViewSeen` and the `source`, `downstream`, `drain`,
`key` and `pacing` modules from `euhedral_core::generic_ordering`.
Use `proof_with!` to supply the thread view and bind receipts on a call.
For example, `drain::State::close` returns true exactly when the caller
receives the drain permission.

## Flow control

- [Hot endpoints](flow_control/hot-endpoints.md) cover receiver retry disposition
  and source slot ownership.
- [Edges](flow_control/edge.md) cover receiver publication, close notification and
  dispatch.
- [Views](flow_control/views.md) cover identity allocation and view storage.
- [Registry](flow_control/registry.md) covers worker roster and handle publication.
- [Upstream scheduling](flow_control/upstream_queue.md) covers bucket arithmetic,
  pull outcomes, replay selection and shuffle transfers.
- [Vertices](flow_control/vertex.md) cover routing strength, route selection and
  forwarding callbacks.

## Utilities

- [Sampling and waiting](utils/time.md) cover stopwatch cadence, deadline selection and wait phases.
- [Random draws](utils/random.md) cover the thread-local state transition and returned value.
- [Calibration](utils/calibration.md) covers work rounds, timed samples and median selection.
- [Flow statistics](utils/flow.md) cover recorder updates and per-thread counters.
- [Task pool](utils/task-pool.md) covers submission, dispatch and shutdown.

The pure arithmetic in [math.rs](../src/utils/math.rs) is trusted.
The sampling and calibration proofs rely on standard clock and duration
contracts. The flow and random proofs rely on a single owner per thread-local cell.

## Verification scope

The [core proof module](../src/verus/mod.rs) loads production ingest, frame,
generics, utility and scheduling operations by path with ghost state enabled. Routing
strength and hot receiver retry operations use the public flow-control module. Native builds load those
operations through adapters. The [file manifest](../verus-files.toml) lists
checked files and pins the erased permission alias, crate root and proof
module declarations.

The native source checks compare module declarations, dispatch bodies,
arguments and result handling against the reviewed sources for
[ingest](../../tests/verus_trust/ingest.rs),
[frames](../../tests/verus_trust/frames.rs) and
[generics](../../tests/verus_trust/generics.rs), and
[flow control](../../tests/verus_trust/flow_control.rs).
The [trust checks](../../docs/verus/trust-checks.md)
audit the boundary between the verified and native builds. Native callbacks
require review.

Flow-control views rely on a narrow standard-library boundary for Arc and
Weak allocation identity, Any type projection, and RefCell shared borrows.
Placement relies on UnsafeCell projection under caller-owned shared or
exclusive access. The trust manifest pins those wrappers. Access ordering,
callback effects, and the lifetime of native payloads follow their caller
contracts.

## Runtime coverage

Proof results concern normal returns. Frame proofs cover the local effects
of each operation under its callback contracts. Native source checks guard
the calls to these operations. Layout, concrete type checks, vtable selection,
reference counting and destructor effects remain native. Atomic proofs
use the [weak-memory rules](../../euhedral-weak-memory/PROOFS.md).

For ingest, dynamic receiver dispatch, downstream completion and callback
registration remain native. Tests cover concrete dispatch,
reentrancy, destructor behavior and panic containment. Scheduling, completion
of user callbacks and eventual execution of queued letters are outside the
proof scope.

## Running the checks

Run `cargo verus focus --locked --release -p euhedral-core --features verus`.
CI checks the [release coverage](../../docs/verus/trust-checks.md#release-coverage)
for core, including verification counts and coverage of production bodies.
