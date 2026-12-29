# RC11 full-fence rechecks

Each theorem concerns one RC11 execution. The model uses program order
(`sb`), reads-from (`rf`), modification order (`mo`), and acyclicity of
`psc` from *Repairing Sequential Consistency in C/C++11*, sections 3.1-3.2.
The proofs use the program-order and reads-before summands of `scb` and
the happens-before projections at SC fences. The other summands may be
any relations. [RC11 paper](https://people.mpi-sws.org/~dreyer/papers/scfix/paper.pdf)

An update has a read and a write. Section 3.1 of the paper gives them
distinct events. A successful swap or compare-exchange publishes at its
write event. A failed comparison has only a read. A reads-before edge
requires different endpoints. [The split-event lemma](FullFence.v) proves
this condition is automatic when the targets of reads-from and modification
order are disjoint. It also prevents a self-edge when a single event records
both halves of an update, as in section 2 of the paper.

- **Recheck.** An SC publication precedes an SC failure read on the publisher's
  thread. The failure reads a claim modification older than an unlock. On the
  releasing thread, the unlock precedes an SC fence and its subsequent recheck.
  If the recheck read a modification older than the publication, those events
  would form a cycle in `psc`. The recheck must read the publication or a later
  modification.
- **Retry.** If a failed SC retry after the fence read a claim modification
  older than the unlock before the fence, the fence and retry would form a
  cycle in `psc`.

The timestamp theorems use the event labels of the Rust wrappers. The
different labels for a failed comparison, a load and a write establish
the required endpoint distinctions. The binding supplies the reads-from
source of each observation and the correspondence of write timestamps
to modification order within one allocation period.
[Verus trust boundary](../../PROOFS.md#full-fence-event-binding)

The [publication example](../../tests/rc11/Publication.v) starts with a
held claim. A publisher swaps the flag and fails to claim it. The holder
unlocks, fences and observes the publication. A third thread acquires the
claim before the holder retries. The proof checks that the SC relation
admits these observations under both update representations. The two
timestamp theorems rule out a stale flag and a stale retry separately.
The example checks SC acyclicity, one of the RC11 consistency conditions.

## Reproduce

With Rocq's `coqc` and `coqchk` on `PATH` (checked with Coq 8.18.0), run
from the crate directory. Pass a writable scratch directory for the build.

```sh
bash proofs/rc11/check.sh "$PROOF_SCRATCH"
```

Both timestamp theorems and all three execution checks must report a
closed global context.
The independent kernel summary must report zero axioms and zero exceptions
for type-in-type, unsafe fixpoints, or positivity.
