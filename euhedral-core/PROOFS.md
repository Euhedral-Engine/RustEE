# Proofs for euhedral-core

[Verus](https://github.com/verus-lang/verus) checks release ingest and frame operations
and selected callers. The [proof index](proofs/README.md) links to the
guarantees for queue ingest, single-use sources, fixed batches, dead letters,
pipeline runners, frame forms, frame ownership and frame headers.

## Boundaries

The [file manifest](verus-files.toml) lists the proved operations and pins
reviewed native boundaries. The proofs use Verus and its standard library
and rely on contracts from [data structures](../euhedral-data-structures/PROOFS.md)
and [weak memory](../euhedral-weak-memory/PROOFS.md). The
[verification scope](proofs/README.md#verification-scope) describes what the
release proofs and native source checks cover.
