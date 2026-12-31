# Proof index for euhedral-core

## Ingest

- [Queue](ingest/queue.md) tracks frame ownership across admission, transfer and disposal.
- [Single-use source](ingest/single-use.md) delivers the original frame at most once.
- [Fixed batch](ingest/fixed-batch.md) offers frames in input order and stops on refusal.
- [Dead-letter delivery](ingest/dead-letters.md) returns the original frame on refusal.
- [Pipeline runner](ingest/pipeline_runner.md) accounts for admitted chains through completion and cancellation.

## Frame forms

- Array and collection frames share batch execution. An iterator advance takes one item, runs the step at most once, and stops the batch on the first execution error. Input order follows the Verus standard library iterator contract when the iterator obeys its prophetic laws.
- Runnable and once frames invoke their task or continuation. Callback frames track the result through execution and finalization.
- Benchmark and pipeline frames preserve their seed and placement rules. Pipeline operations track payload transformation and disposition through filtering, cancellation and outcome reporting.
- Step frame operations track the frame through transfer, refusal, retirement and recycling.

The frame proofs check normal returns under the supplied callback contracts. User callbacks, native frame storage, iterator implementations and scheduler dispatch remain trusted boundaries.

## Verification scope

The [core proof module](../src/verus/mod.rs) loads production ingest and frame
operations by path with ghost state enabled. Native builds load those
operations through adapters. The [file manifest](../verus-files.toml) lists
checked files and pins the erased permission alias, crate root and proof
module declarations.

The [native source checks](../../tests/verus_trust/ingest.rs) compare adapter
bodies and module declarations with the reviewed dispatch. They check calls,
arguments and result handling. The [trust checks](../../docs/verus/trust-checks.md)
audit the boundary between the verified and native builds. Native callbacks
require review.

## Runtime coverage

Proof results concern normal returns. Frame storage, downcasts, kill
switches, routing metadata, dynamic receiver dispatch, downstream completion
and callback registration remain native. Tests cover concrete dispatch,
reentrancy, destructor behavior and panic containment. Scheduling, completion
of user callbacks and eventual execution of queued letters are outside the
proof scope.

## Running the checks

Run `cargo verus focus --locked --release -p euhedral-core --features verus`.
CI checks the [release coverage](../../docs/verus/trust-checks.md#release-coverage)
for core, including verification counts and coverage of production bodies.
