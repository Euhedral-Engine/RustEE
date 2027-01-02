# What the weak-memory proof assumes

Two threads can read the same atomic value and still have different guarantees about
other writes. A thread's *view* records which writes it has seen. If an acquire load
reads a value published by a release store, the reader gains the view published with
that value. A relaxed load alone gives no such guarantee. The full-fence API proves
two local publication and retry consequences of the RC11 SC order.

[Verus](https://github.com/verus-lang/verus) checks callers against these rules. The
rules themselves need manual review.

## What Verus checks

- The [view lemmas](src/thread_view/verus/proofs.rs) follow from the axioms in
  [the thread model](src/thread_view.rs).
- An [`ObjectiveInvariant`](src/invariant.rs) can hold only values whose meaning is
  independent of the thread's view. For example, a thread cannot store its own view
  in the invariant and let another thread claim to have seen the same writes.
- A `NamespacedCell` keeps a value and its proof state together on one thread. The
  creator specifies a condition they must satisfy and chooses a namespace for the
  invariant that enforces it. `get` takes a shared reference to the cell's proof handle
  and returns a copy of the value it records. The cell's value and ghost state stay
  unchanged. `replace` returns the old pair and preserves the condition for the new
  pair. Both methods open only the cell's namespace and cannot unwind, so the caller
  can keep an invariant in another namespace open during either call.

## Standard Boolean atomics

The [Boolean interface](src/atomic_weak/std_bool.rs) uses the standard
`AtomicBool` in native builds. In proof builds its type is `PAtomicWeakBool`.
Verus checks the three operations against the existing Boolean history rules.
Use `proof_with!` to supply the permission and thread view and to collect
the [receipts](probes/cases/atomic_weak/std_bool/observed_release_PASS.rs).
The compiled calls take only the native arguments.

- `new_bool` starts a fresh location with a single write of the supplied value.
  It returns the history permission, initial view and timestamp in the proof.
- `load_bool` with `Acquire` borrows the matching history permission. Its
  receipt identifies the observed timestamp and message view. The resulting
  thread view includes both the previous view and the observed message.
- `store_bool` with `Release` needs mutable access to that permission. It
  records the value in the same history at a fresh timestamp and publishes
  the resulting thread view.

Each receipt records the exact ordering. To connect a read to a particular
write, match the location and timestamp in the same history. Equal Boolean
values alone do not identify a write.

The correspondence between builds requires manual review. The source
audit pins the type aliases, arguments and calls for both builds. A shared
reference gives no history permission. A proof using an existing atomic must
supply its matching permission and account for every write, including writes
through other references. The interface gives no guarantee about untracked
writes or when another thread will observe a change.

## What needs manual review

**Atomic operations.** The [atomic specifications](src/atomic_weak.rs) define what each
operation can read and how it changes a thread's view. For `SeqCst`, the proof uses
only the corresponding acquire and release guarantees. It makes no use of a single
global order of sequentially consistent operations.

Load, store, and update receipts record the exact ordering argument sent to
Rust. A compare-and-exchange receipt records both orderings and distinguishes
strong and weak exchanges. Verified callers can check these fields against
the required orderings while reasoning about the acquire and release effects.

**Initialization and access.** The gpfsl rules `AtomicPtsTo_CON_from_na` and
`AtomicPtsTo_CON_from_na_rel` in `atomic_preds.v` start the concurrent history from
an initialized location. The access rules need an observed history fragment and
authority over the concurrent history. The Rust specifications assume that a live,
safely initialized reference carries an observation of the initial write and its
view for the lifetime of that atomic. They also assume that `AtomicPointsTo` holds
exclusive history authority at a hidden view. A load or failed compare-exchange
leaves the history intact while that hidden view can grow. Shared borrows of the
token assume that this bookkeeping can be serialized while exclusive mutation is
excluded. The Rust reference and borrowing interpretation is a manual assumption.

**Writer records.** The [atomic model](src/atomic_weak.rs) records the
writing thread's post-operation view at each store and successful update.
This is trusted bookkeeping. The initial singleton carries its initializer's
view. Each insertion preserves the records for all existing timestamps,
including timestamps later than the inserted one. A record describes
the view at that write. It gives no thread a new permission. A release
store publishes the recorded view. A relaxed store may publish less.
An acquire load imports the message it observes.

**Permission separation.** The local `AtomicPointsTo::disjoint` axiom adds
`*final(self) == *old(self)` to the upstream location inequality. This
trusted preservation rule lets a caller compare two exclusive permissions
and retain the original location, history and view observations. The
operation compares proof permissions only. It performs no atomic access
and supplies no synchronization. Queue growth relies on this rule to
distinguish a candidate entry marker from the active one while keeping the
candidate's history for reset.

**Updates.** Dang's thesis *Scaling Up Relaxed Memory Verification with Separation
Logics* (Definition 3.22, OM-UPDATE) and gpfsl's `AtomicSeen_CON_CAS_int` support the
successful compare-exchange history rule. At the event level, a native
read-modify-write reads an old value and writes its operation's result at the same
location in one step. This uses the successful compare-exchange rule with that old
value as the expected value and the operation's result as the desired value. The
event keeps its ordering, reads-from edge, and place in modification order. The
gpfsl `AtomicSeen_CON_XCHG_aux_int` rule describes an exchange loop with a
preliminary load. The native update relies on the event correspondence and the
primitive's value semantics, including wrapping arithmetic modulo `2^width`
and bitwise operations.

A spurious weak compare-exchange failure, including one that reads the expected
value, is a load under the failure ordering. It follows the AT-READ-SN or
AT-READ-SN-ACQ rule (Dang, Figure 10.3).

The [pointer bridge](src/atomic_weak/pointer.rs) applies the same history rules
to native pointer loads, relaxed and release stores, weak and strong compare-and-exchange,
and swaps. Strong compare-and-exchange uses AcqRel on success and Relaxed
on failure. Failure proves different addresses and leaves the history
unchanged. An Acquire swap imports the message of the pointer it removed.
Its write has no release guarantee.
The history records the full pointer read and the full pointer written. Rust's
compare-and-exchange compares addresses. A success establishes address equality
with the expected pointer, while the returned pointer has the provenance of
the actual read. The operation supplies neither pointee ownership nor evidence
that equal addresses belong to the same allocation.
The history authority represents its value type through a proof-only marker.
It can be shared with a native invariant even if that type is a raw pointer.
Sharing the authority transfers no access to the pointee.

A compact peek reads the pointer word through a plain shared reference.
The [loan rule](src/atomic_weak/pointer/peek.rs) requires the history
authority for the whole borrow. The consumer must cover the messages
and the writers' views through the last publication. The native
interpretation relies on those views ordering the earlier writes before
the plain read. Holding the exclusive permission on loan prevents a
verified writer from clearing the word while the reference remains live.

The [reuse example](probes/cases/atomic_weak/pointer/ordered_pointer_reuse_PASS.rs)
keeps the clearing thread's view through a later publication and borrow.
A reader with [only the latest publication](probes/cases/atomic_weak/pointer/latest_publication_alone_FAIL.rs)
can miss earlier writes. Even [all the messages](probes/cases/atomic_weak/pointer/clear_message_without_writer_FAIL.rs)
can omit a relaxed writer's full view.
[Acquiring the vacancy](probes/cases/atomic_weak/pointer/acquiring_vacancy_without_handoff_FAIL.rs)
therefore cannot replace the consumer handoff. In a
[two-owner example](probes/cases/atomic_weak/pointer/role_handoff_before_reuse_PASS.rs),
the new owner starts with only the role flag's initial view. A successful
Acquire comparison on that flag reads the previous owner's Release.
This orders the prior clear before the new owner's refill and borrow.
The [live loan case](probes/cases/atomic_weak/pointer/live_peek_excludes_word_reuse_FAIL.rs)
requires the compiler to reject a clear before the last use of the reference.

Exclusive teardown reads through the real `AtomicPtr::get_mut`, consumes that
cell's history authority, and returns its last pointer and observed message
view. Rust's exclusive handoff orders the earlier accesses before that read.

**Target assumption.** The model relies on RC11's requirement that program order and
reads-from together are acyclic (Dang, Definition 2.14). On AArch64, rustc and LLVM
do not guarantee the resulting restriction on load buffering. Proofs involving
relaxed accesses on that target depend on this assumption.

**Views and permissions.** The proof relies on the view axioms and on the
[`Objective` implementations](src/thread_view.rs) and [auto trait](src/objective_auto.rs)
classifying types correctly. A raw permission to access a non-atomic cell depends on
the thread's view. A permission tied to a specific view through `ViewAt` can be shared
as proof state because a reader must establish that view before using the permission.

For a state machine, [`objective_tokens!`](src/objective.rs) asks the Rust compiler to
check both the state and the instance before marking the named tokens as objective.
The [audit list](../scripts/verus/objective-audit.txt) records the classifications
that reviewers have approved. It matches direct exclusions by qualified type name.
Verus builds also compile a Rust trait check for each inherited exclusion.

## Full-fence event binding

The [Boolean event wrappers](src/atomic_weak/full_fence.rs) record
the actual native operation and retain its release/acquire history contract.
The publication is an SC store, the write half of an SC swap, or the write
half of a successful SC strong compare-exchange. A failed SC strong compare-exchange gives the failure read
and leaves the history intact. It uses SC as its failure ordering. The unlock
is a release store, the fence is `fence(Ordering::SeqCst)`, and the recheck
is an SC load. The fence preserves the thread's current view lower bound.
The fence step in the PLDI 2025 artifact
(`gpfsl/base_logic/base_lifting.v`, `iwp_sc_fence` and `iwp_sc_fence'`) supports
that monotonicity.
The event API supplies no additional view synchronization.
[Verifying General-Purpose RCU for Reclamation in Relaxed Memory Separation Logic](https://doi.org/10.1145/3729246)

The event binding assumes a single RC11 execution supplies both the access
histories and event receipts. A receipt's `CellId` identifies a live atomic
allocation period. Its timestamp identifies the write or the exact
reads-from source in that period. Timestamps within the same period strictly
embed modification order. In the split RC11 graph, the read of a swap or
successful compare-exchange takes its source from the existing history.
The immediately following write carries the successor timestamp and is
the event named by the publication receipt. A failed comparison or a load
has a read receipt only. The [timestamp proofs](proofs/rc11/FullFence.v)
use these distinct receipt kinds to establish strict reads-before edges.
As with ordinary atomics, the Rust-to-RC11
binding and the target's implementation of the orderings need manual review.
An ordinary acquire/release specification receipt gives its recorded
ordering and history effect. Only the event wrappers certify an occurrence.

Each wrapper records the actual executing thread and returns its fresh
`IsThread` witness. `LocalOrder` retains the previous completed event.
A wrapper certifies program order from that event only when both recorded
thread identities match. Its private, zero-sized executable handle
inherits the negative `Send`, `Sync`, and `Objective` traits of
`IsThread`. Verus rejects moving the handle into tracked storage, including
`ViewAt`. Past event facts can be shared. They grant no local authority.
The client proves matching identities using vstd's same-thread witness rule.

The [Rocq proof](proofs/rc11/README.md) checks the two timestamp implications
used by the [Verus fence rules](src/atomic_weak/full_fence/verus/proofs.rs). Both require
matching execution and allocation identities and actual program-order
edges. A failure must read an older claim modification for the publication
result to apply. The result is a lower bound on the recheck's reads-from
timestamp. Any value or guard interpretation, later overwrites, participation
in the protocol, or progress still needs a client proof.

The [event wrappers](src/atomic_weak/full_fence.rs) also bind pointer
sequentially consistent loads and swaps, U64 sequentially consistent
wrapping fetch-add and loads, and U8 sequentially consistent stores and
acquire loads. A load records the timestamp of the write it read. A
pointer swap and U64 fetch-add record a write at the successor of their
actual read timestamp. A U8 store records the timestamp assigned to its
release write. The Rust-to-RC11 binding of each wrapper and the target's
implementation of these orderings remain manually reviewed trust
boundaries.

## What the probes test

The [probe cases](probes/cases/) are small programs with an expected outcome on the
first line. Some must verify. Others must fail for a specific reason. A passing suite
shows that the verifier draws these distinctions in the examples. It cannot establish
that the model describes every behavior of the hardware.

- [Atomics](probes/cases/atomic_weak/). A failed compare-exchange reports the value
  it read and uses the failure ordering. A stale read cannot establish the latest
  value. The proof that a read-modify-write sees the newest write requires a
  history with no gaps, which a plain store can break. Other cases check acquire
  and relaxed loads and try to derive a contradiction from ordinary operations,
  including `SeqCst`.
- [Full fences](probes/cases/atomic_weak/full_fence/). A publisher and
  claimer each open objective invariants around their native accesses.
  Rejection cases cover a missing fence, a release publication, a relaxed
  failure, unrelated executions or allocations, and treating a failed CAS
  as a publication. Cursor cases check local ordering, tracked storage, and
  cross-thread transfer.
- [Invariants](probes/cases/invariant/). The wrapper rejects a thread's view and a
  raw cell permission. Callers can open the invariant through `inner()` but cannot
  access its private field directly.
- [State machines](probes/cases/state_machine/). The macro accepts plain values
  and permissions wrapped in `ViewAt`. It rejects a raw permission.
- [Trust checks](probes/cases/trust/). Verus accepts a raw `vstd` atomic invariant.
  The workspace's source checks prevent proven code outside this crate from
  using it directly.

From the workspace root, with the [pinned Verus release](../scripts/ci/verus-version)
on your path, run the following checks.

```sh
python3 -I scripts/verus/probes.py
python3 -I scripts/verus/objective_audit.py
mise exec -- bash scripts/ci/workspace_checks.sh
```

The same positive full-fence clients also compile with ordinary Rust.

```sh
cargo build --locked --release --manifest-path euhedral-weak-memory/probes/Cargo.toml --examples
```

The runner uses `--no-cheating` except when a state machine must verify. In those cases,
the macro generates assumptions and unchecked functions. The runner checks Verus's
intermediate representation (VIR) against the [approved list](probes/cases/machine-vir-trusted.toml).
It also rejects cases expected to verify if their source names `Objective` or `verifier`
directly.

The [file manifest](verus-files.toml) lists the proven files and pins each trusted
file by its SHA-256 digest. The [workspace trust checks](../docs/verus/trust-checks.md)
explain how to update the manifest after reviewing a change.
