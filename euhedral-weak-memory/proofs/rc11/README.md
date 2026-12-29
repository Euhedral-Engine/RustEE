# RC11 full-fence rechecks

Each theorem concerns one RC11 execution. The model uses program order
(`sb`), reads-from (`rf`), modification order (`mo`), and acyclicity of
`psc` from *Repairing Sequential Consistency in C/C++11*, sections 3.1-3.2.
The proofs use the program-order and reads-before summands of `scb` and
the happens-before projections at SC fences. The other summands may be
any relations. [RC11 paper](https://people.mpi-sws.org/~dreyer/papers/scfix/paper.pdf)

- **Recheck.** An SC publication precedes an SC failure read on the publisher's
  thread. The failure reads a claim modification older than an unlock. On the
  releasing thread, the unlock precedes an SC fence and its subsequent recheck.
  If the recheck read a modification older than the publication, those events
  would form a cycle in `psc`. The recheck must read the publication or a later
  modification.
- **Retry.** If a failed SC retry after the fence read a claim modification
  older than the unlock before the fence, the fence and retry would form a
  cycle in `psc`.

The timestamp versions use the premise that timestamps for writes in the
same allocation period strictly embed modification order. The Rust binding
needs event, allocation, thread, and timestamp correspondence in the same
execution. [Verus trust boundary](../../PROOFS.md#full-fence-event-binding)

## Reproduce

With Rocq's `coqc` and `coqchk` on `PATH` (checked with Coq 8.18.0), run
from the crate directory. Pass a writable scratch directory for the build.

```sh
bash proofs/rc11/check.sh "$PROOF_SCRATCH"
```

The script requires both theorem queries to report a closed global context.
The independent kernel summary must report zero axioms and zero exceptions
for type-in-type, unsafe fixpoints, or positivity.
