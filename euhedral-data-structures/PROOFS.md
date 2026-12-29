# Proofs for euhedral-data-structures

[Verus](https://github.com/verus-lang/verus) checks the contracts of the
release implementations of atomics, collections, pools, queues and
synchronization primitives. The [proof index](proofs/README.md) groups the
guarantees, assumptions and checked callers by operation.

A guarantee applies when the caller supplies its stated inputs, permissions
and ordering. For example, a producer can reserve a queue position before
publishing its value. A consumer can take that value only after observing
publication at the front. A completed unbounded offer succeeds under the
[counter limits](proofs/queues/counter-limits.md). A particular producer
can still lose a race repeatedly.

The [file manifest](verus-files.toml) lists the checked files and pins the
reviewed native boundaries. Some operations cross those boundaries for
storage, atomic effects, thread synchronization, callbacks and destruction.
The [source checks](../docs/verus/trust-checks.md) also cover the forwarding
code that ordinary Rust builds select. The [verification commands](proofs/verification.md)
produce the release proof results and the corresponding coverage records.
