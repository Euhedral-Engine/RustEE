# Proofs for euhedral-data-structures

[Verus](https://github.com/verus-lang/verus) verifies the release build across
all five subsystems of `euhedral-data-structures` (atomics, collections, pools,
queues, and synchronization). Every operational source file is labeled
`// verus: proven`; only minimal hand-reviewed trusted boundaries (pinned by
SHA-256 in [verus-files.toml](verus-files.toml)) and non-operational
formatting, test-only helper, erased native alias, and module-glue files remain
outside `proven`.

[Proof index](proofs/README.md) | [Trust checks](../docs/verus/trust-checks.md)
