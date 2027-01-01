# Per-thread random draws

The [generator](../../src/utils/random/splitmix.rs) uses a single cell per thread.
Given the permission for that cell, one draw advances the saved value by
the SplitMix64 increment modulo 2^64. The return value is the
[SplitMix64 finalizer](../../src/utils/verus/random.rs) applied to the
advanced value. The same permission describes the cell after the draw.

The [cell operations](../../src/utils/local_cell.rs) rely on exclusive
thread-local use. Standard [thread-local dispatch](../../src/utils/random.rs) and seed selection by
`RandomState` remain native. No uniqueness, entropy or distribution
guarantee is assumed.
