# Proofs for euhedral-core

[Verus](https://github.com/verus-lang/verus) checks the release operations
for [ingest](proofs/README.md#ingest) and selected ingest callers.
[Delivery and dispatch](proofs/ingest/delivery.md) link the source,
receiver and default frame finalizers under their callback contracts.

The [frame proofs](proofs/README.md#frames) cover exclusive ownership,
the [default Frame methods](proofs/frames/ownership.md#default-frame-methods),
header updates and the local behavior of each frame form.

The [generics proofs](proofs/README.md#generics) check shared operations
used by interface defaults and the default executor. They do not verify
third-party method bodies or overrides. The
`euhedral_core::generic_ordering` proof handles cover source access,
receiver publication, admission and drain, key ownership and poll timing
arithmetic.

## Boundaries

The [file manifest](verus-files.toml) lists the proved operations and pins
reviewed native boundaries. The proofs use Verus and its standard library
and rely on contracts from [data structures](../euhedral-data-structures/PROOFS.md)
and [weak memory](../euhedral-weak-memory/PROOFS.md). The
[verification scope](proofs/README.md#verification-scope) describes what the
release proofs and native source checks cover.
