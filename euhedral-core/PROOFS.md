# Proofs for euhedral-core

[Verus](https://github.com/verus-lang/verus) checks the release operations
for [ingest](proofs/README.md#ingest) and selected ingest callers.
The [queue](proofs/ingest/queue.md#receiver-handoff) and
[single-use](proofs/ingest/single-use.md#stop-and-retry) proofs follow a
frame to the consumer or receiver callback. The
[pipeline](proofs/ingest/pipeline_runner.md) connects submission to
frame disposition and reporting.

The [frame proofs](proofs/README.md#frames) cover exclusive ownership,
the [default Frame methods](proofs/frames/ownership.md#default-frame-methods),
header updates and the local behavior of each frame form.

The [generics proofs](proofs/README.md#generics) check shared operations
used by interface defaults and the default executor. They do not verify
third-party method bodies or overrides. The
`euhedral_core::generic_ordering` proof handles cover source access,
receiver publication, admission and drain, key ownership and poll timing
arithmetic.

The [utility proofs](proofs/README.md#utilities) cover sampling, waiting,
calibration, per-thread random draws, flow statistics and task dispatch.

The [flow-control proofs](proofs/README.md#flow-control) cover routing
strength, endpoint ownership, edges, views, registry publication, upstream
scheduling and vertex routing.

## Boundaries

The [file manifest](verus-files.toml) lists the proved operations and pins
reviewed native boundaries. The proofs use Verus and its standard library
and rely on contracts from [data structures](../euhedral-data-structures/PROOFS.md)
and [weak memory](../euhedral-weak-memory/PROOFS.md). The
[verification scope](proofs/README.md#verification-scope) describes what the
release proofs and native source checks cover.
