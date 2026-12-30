# Proof index for euhedral-core

## Ingest

- [Queue](ingest/queue.md) tracks frame ownership across admission, transfer and disposal.
- [Single-use source](ingest/single-use.md) delivers the original frame at most once.
- [Fixed batch](ingest/fixed-batch.md) offers frames in input order and stops on refusal.
- [Dead letters](ingest/dead-letters.md) returns the original frame if a send is refused.
- [Pipeline runner](ingest/pipeline_runner.md) accounts for admitted chains through completion and cancellation.

## Verification scope

The [core proof module](../src/verus/mod.rs) loads production ingest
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
