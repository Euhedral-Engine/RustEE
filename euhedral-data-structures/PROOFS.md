# Proofs for euhedral-data-structures

[Verus](https://github.com/verus-lang/verus) verifies the release build. The
[file manifest](verus-files.toml) lists the proven sources and records a SHA-256
digest for each trusted file that needs manual review. The workspace
[trust checks](../docs/verus/trust-checks.md) enforce those labels and check
which functions Verus verified.

## Running the checks

Install the [pinned Verus release](../scripts/ci/verus-version) and run these
commands from the workspace root.

```sh
cargo verus verify --locked --release -p euhedral-weak-memory -p euhedral-data-structures --features verus
cargo test -p euhedral-hashing --test verus_trust
```

## ClosableCount

`ClosableCount` starts open at zero. **Every call to `enter()` adds one, even when it returns
`false`.** The return value tells you whether the count was open when you entered. Either way,
you owe the count one `leave`. You can leave directly or give that responsibility to a
`Leaving` guard.

Verus checks the [count and guard](src/atomics/closable_count.rs)
against a [state machine](src/atomics/verus/closable_count.rs) that tracks each entry separately.
The proof covers all interleavings allowed by the [weak-memory model](../euhedral-weak-memory/PROOFS.md),
subject to the assumptions below.

### Closing and reading the count

- `close()` closes the count permanently. It leaves existing entries in place.
- `close_if_empty()` returns `true` exactly when this call changes the count from open and
  empty to closed. If the count was already closed or had any entries, the call returns
  `false` and changes nothing.
- Once a thread has observed the close, subsequent calls on that thread see `true` from
  `is_closed()` and `false` from `enter()`.
- `count()` reports the number of outstanding entries at some point in the count's history.
  A concurrent update can make that number stale. If a caller holds three entries and
  has seen all three increments, for example, it must read at least three.

For example, suppose a thread sees `is_closed() == true` and then reads `count() == 0`.
It has seen a point after the close when every earlier entry had left. The count can still
rise again if another thread calls `enter()`. That call will return `false`.

The proof uses the atomic orderings in the release build. The accounting works even with
relaxed operations. A caller that uses the count to publish other data needs a separate
proof that readers can see those writes.

### Who owns each entry

A verified caller gets a proof token for each entry. Only `enter` creates these tokens.
`leave(n)` consumes exactly `n` tokens for this count, so a caller cannot leave twice for the
same entry. A guard starts empty and can take over entries from the caller.
The proof does not guarantee that a caller eventually leaves.

| Guard operation | Who is responsible for the entries afterward? |
| --- | --- |
| `add(n)` | The guard takes responsibility for `n` more entries. The count stays the same. |
| `held()` | The guard keeps its entries and reports how many it holds. |
| `leave_now()` | The guard subtracts all its entries from the count and becomes empty. |
| `keep()` | The caller takes the entries back. The guard becomes empty and the count stays the same. |

Rust calls `leave_now()` when it drops the guard, including during unwinding. Verus checks
`leave_now()` itself. The [plain Rust tests](tests/closable_count.rs) exercise the drop path,
including unwinding, and check that a guard can move between threads (`Send`) but cannot be
shared by reference across threads (`!Sync`).

### Using the count in another proof

Proof arguments and results disappear from the compiled program. Verified callers use
`proof_with!` to pass the extra arguments listed under `with` and receive the proof results.

- Get one right from `enter_right()` for each call to `enter()`. A failed `close_if_empty()`
  returns the right obtained from `close_if_empty_right()` so the caller can try again.
- Keep the evidence of a close returned by `close`, a successful `close_if_empty`, or a read
  that sees the closed state. Pass it along with the thread's view to prove later reads
  cannot precede the close. Pass the tokens for entries the thread has seen and still
  holds to prove a lower bound on `count()`.
- Rights, receipts and observations of the count can go in an `ObjectiveInvariant`.
  The collection of entry tokens (`CountMachine::entries_multiset`) is a separate type
  from the individual `entries` token. Keep the collection outside that invariant or
  give it to a guard.

Verus uses a namespace to prevent a call from reopening an invariant the caller has open.
Choose three distinct namespaces for `ClosableCount::new` and a fourth for `Leaving::new`.
`Default` uses 0 for the count, 1 for the authority to close and 2 for issuing rights.
Keep any outer invariant in a namespace outside the set the call can open.

| Operation | Namespaces it can open |
| --- | --- |
| `enter`, `leave`, `count`, `is_closed`, `close_if_empty` | Count |
| `close` | Count and authority |
| `enter_right`, `close_if_empty_right` | Issuer |
| `Leaving::new` | None |
| `add`, `held`, `keep` | Guard |
| `leave_now` | Guard and count |

The executable methods in the table cannot unwind under their preconditions.
`ClosableCount::new` and `Default::default` give no such guarantee.

### What the proof assumes

- **Caller discipline.** Plain Rust callers have no proof tokens. They must account for each
  entry at most once, including entries handed to a guard. The debug check in `check_left`
  catches a subtraction larger than the total count. It cannot tell who owns an entry.
- **Capacity.** The high bit records the close. The proof assumes each increment fits in
  the remaining 63 bits. The count has no runtime overflow check.
- **Drop.** Verus requires a verified destructor to open no invariants. Leaving needs the
  count's invariant, so the proof relies on Rust running the destructor once when the guard
  goes out of scope, including during unwinding. Verus rejects an implicit drop of this
  guard in a `no_unwind` function in this crate, but can accept it in another crate.
- **Dependencies.** The proof relies on the weak-memory rules, the specifications of
  `CachePadded` and its accessor `padded_get`, and the token operations generated by
  `tokenized_state_machine!`. The workspace also trusts `euhedral-hashing`. Verified code
  needs an explicit specification to call into it.
- **Compilation.** The proof relies on `verus_spec` compiling the verified method body
  without its proof code. The [trust checks](../docs/verus/trust-checks.md) reject
  executable code exclusive to the plain build in a proven file. They allow the macro's
  unchecked stub only alongside its verified method.

The [capacity assumption, helper functions and destructor](src/atomics/closable_count/trusted.rs)
are reviewed by hand. Run the [guard and count tests](tests/closable_count.rs) from the
workspace root to exercise the compiled code.

```sh
cargo test -p euhedral-data-structures --test closable_count
```

## Padded integer atomics and array geometry

The [scalar](src/atomics/padded_atomic_long.rs) and
[integer array](src/atomics/padded_atomic_long_array.rs) prove which atomic
word each operation reads or writes, what it returns, and the exact ordering
passed to the native operation. Integer adds wrap. A strong exchange writes
exactly on a match. A weak exchange may fail on a match. Update and
accumulate calls return the old value or the callback's result from the
attempt that won the exchange. The receipt links each attempt's load,
callback input and result, and exchange at the same word. It carries the
failed attempts in order and identifies the observation that the winning
attempt used. The verified caller must supply a callback
that accepts every possible observed value. The proof covers completed
calls. Contention and spurious failure can extend a retry indefinitely.

The [layout](src/atomics/padded_index.rs) and
[storage](src/atomics/padded_slots.rs) proofs apply to both array types.
Logical mode addresses the cache-spaced elements. Physical mode can read
and write any slot in the backing allocation. The constructors expose
which spacing they selected, the physical extent, and the resulting index
bounds. Spacing starts at the requested width and shrinks only as needed
for the extent to fit. Mapping a raw index uses a
mask for power-of-two lengths and the Euclidean remainder after signed
32-bit truncation otherwise. The existing bounds panics precede any
callback or atomic mutation. Verified callers establish bounds and use
nonempty arrays for raw mapping.

Every integer physical slot starts at zero. A fill visits each logical
element once in order, and a distinct padding namespace prevents the
fill from writing padding. The slot methods borrow from fixed storage
and the atomic operations themselves allocate no memory. A caller's
callback can allocate or unwind. The separate owned-update operations
perform a relaxed load followed by a release store and require a
single writer for the slot.

The proofs use the [weak-memory layer](../euhedral-weak-memory/PROOFS.md)
and the reviewed shared cache-padding accessor. The atomics return proof
receipts recording their actual native orderings. The weak-memory model
explains the acquire and release consequences of sequentially consistent
operations. The [scalar tests](tests/padded_atomic_long.rs) and
[array tests](tests/padded_atomic_long_array.rs) exercise the plain Rust
entry points and matching results. Tests for both arrays exercise writes
to physical padding across fills, including signed zero and a NaN payload
in the floating-point array.

## Floating-point atomics and striped counters

[AtomicDouble](src/atomics/atomic_double.rs) and the
[floating-point array](src/atomics/padded_atomic_double_array.rs) store all
64 bits of a value. An exchange compares encodings, so the signs of zero
and distinct NaN payloads matter. A successful callback update writes the
callback's exact result from that attempt. Arithmetic adds use the
existing weak exchange loop. The written value satisfies binary64
addition for the two actual operands. Operations that recompute a
returned sum apply the same arithmetic rules to the original operands.
Rust can choose a NaN encoding separately for each arithmetic operation.

The [integer adder](src/atomics/padded_long_adder.rs) and
[floating-point adder](src/atomics/padded_double_adder.rs) reduce logical
elements in increasing index order. Each read is acquire. Sum-and-reset
swaps zero into every logical element with sequential consistency and
reduces the previous values from those swaps. Reset publishes zero with
release ordering. Writers can continue during a reduction. The receipts
describe one observation or exchange per slot. Each fill and reduction
receipt connects the caller's starting view through every visited slot to
the final view. A traversal of an empty array leaves the view unchanged.

- The integer sum wraps, and its mean accumulates into an exact i128 sum
  before rounding the conversion and division.
- Floating-point reductions skip nonfinite observations. Sum and mean
  start from positive zero and add in binary64 order. The mean counts
  only finite slots. Sum-and-reset also clears ignored slots, and writes
  positive zero. Min and max return a selected finite operand at every
  step. A tie between signed zeros follows Rust's min or max operation.
- Random updates advance the per-thread stream once and map that word to
  a logical element. Indexed updates follow the array's indexing mode.
  The existing bounds panics apply to out-of-range access and random
  selection from an empty adder.

### Dependencies and test coverage

The [binary64 contracts](src/atomics/verus/float_primitives.rs) relate
Rust's bit conversions to vstd's injective bit encoding. Three one-way
implications connect the native add, divide, and i128 conversion result
predicates to the [binary64 rounding relations](src/atomics/verus/float.rs).
Those relations use exact subnormal-size units, rounding to nearest with
ties to even, overflow and underflow, signed zeros, infinities, and NaNs.
The model permits any NaN for a NaN arithmetic result. Rust places
additional limits on the encodings the implementation can choose. The
min and max contracts apply to finite operands and allow either zero
encoding on a mixed-zero tie. Verus checks all arithmetic call sites,
the compare-and-exchange loops, and the reduction steps.

The first use of the [thread-local stream](src/atomics/thread_random/state.rs)
seeds its state through the standard library. The pinned TLS boundary
reads and advances that thread's state once. The proof ties the returned
word to that step and checks the mixer and the index selection. The
[source audit](../docs/verus/trust-checks.md) checks the single TLS call and
the recorded atomic and callback call sites in traversal and retry loops.
The [cold platform query](src/atomics/parallelism.rs) provides an optional
positive count within the padded layout limit on supported platforms.
The checked constructors select one stripe when the query reports
failure. Fixed storage, element traversal, and atomics allocate no
additional memory in steady state.

The scalar, array, and striped-adder tests cover the plain Rust methods,
including NaN payloads, signed zeros, order-sensitive arithmetic, padding
writes across fills, the empty-array panic, and rejection before a
callback. A deterministic TLS test checks both the recorded state change
and the stream output. The same cases remain in CI's Miri coverage.

## IndexPool

The [pool](src/collections/index_pool.rs) starts with every index available
and hands them out in ascending order. A release puts the index on top of the
free stack. No index appears twice on the stack and the occupancy bitset
tracks its complement. An exhausted acquire returns `None`. Out-of-range
and duplicate releases return false and leave the pool intact. Reset restores
the initial order.

The bounds and state transitions use the [stack and bitset proof](src/collections/verus/index_pool.rs).
Acquire, release, and reset keep both backing vectors at fixed lengths. The
proof relies on Verus's standard `Vec` specifications. The Rust tests exercise
the compiled allocation paths, including release and reset on a clone.

## Queue sizing and indexing

The [queue helpers](src/queues/queue_utils.rs) prove the following bounds and
equivalences for release builds.

- For a positive chunk size, the rounded size is the least power of two that
  fits it, capped at `MAX_SIZE`.
- A ring layout provides both the length used for allocation and the mask
  used for indexing. The mask wraps an element counter to the same slot as
  dividing by two and taking the remainder by the ring size. The index is
  smaller than the layout's length.
- Seed routing returns the high half of the unsigned product. For any positive
  number of partitions, the result is a valid partition index.

The proof relies on Verus's standard leading-zero specification and arithmetic
lemmas. The [plain tests](tests/queue_utils.rs) also check that the Rust entry
point rejects zero by panicking.

## PlainQueue

The [single-owner queue](src/queues/plain_queue.rs) appends, moves batches, and
delivers items in FIFO order. A full queue returns a refused item unchanged.
Filling takes only the available room and leaves the remaining input in
order. A drain uses at most its limit, removes an item before handing it to
the consumer, and leaves the first item accepted by the stop predicate in
the queue. A zero limit leaves the contents untouched. The ghost trace
records the items delivered and the stop predicate's state, input, and actual
result at each invocation.

Each fixed-size ring reserves a spare slot to distinguish full from empty.
An unbounded queue links another ring when its tail ring fills. A bounded
queue admits exactly its requested capacity. A drain releases an exhausted
ring when another one follows it and retains the last ring for reuse. The
[ring proof](src/queues/plain_queue/ring.rs) ties the head and tail positions
to occupied slots and the FIFO sequence across wraparound.

The [standard-library boundary](src/queues/plain_queue/std_glue.rs)
specifies linked-list endpoints and node updates, fixed slot storage, and
the prefix yielded by `Vec::drain`. Finishing an exhausted iterator restores
the source suffix in order. The verified queue chooses the prefix length,
every ring transition, and every item handed to each callback. The cleanup
routine also runs from a Rust destructor if a payload destructor unwinds.
Runtime tests exercise the destructor and allocator, including reuse of the
last ring, allocation only on growth, and release of retired rings. A Miri
case exercises suffix preservation across a partial fill and a full queue's
zero-prefix fill.

Verified PlainQueue callers can import `prepare_callbacks` with
`broadcast use`. Its lemmas establish the
sealed readiness conditions for the supplied closures. The drain driver
records each callback's input, result, and state handoff in a tracked
history. The invocation helpers update that history directly and the
source trust check requires one executable call in each helper. The
callback owner consumes the history to return its receipt. Its checked
source pin covers the executable guarantee that the original closures
stay with their history through finalization. Both unconditional drains
prove that the supplied consumer received exactly the removed
FIFO prefix. A zero limit requires no callable callback and produces an
empty history. The rounded
unbounded ring size and the bounded queue's single ring remain stable
across mutations.

## Partitioned queues

The [partition table](src/queues/partitioned/layout.rs) creates the requested
number of partitions with the requested chunk and pool parameters. It acquires
producer and consumer handles in configuration order and selects a queue for
each checked size and emptiness query. A missing partition makes
no lower-level call.

The [producer entry points](src/queues/partitioned/producers.rs) select the
named partition or map the supplied seed to the partition range. A named
offer to an invalid partition returns the original item with no dispatch.
An offer without a seed uses the queue's thread-local random source. The
dispatch history records the actual selected producer, input, and returned
result. For a random offer it also records the seed supplied by the
thread-local source.

Constructing a verified producer or consumer returns a tracked dispatch
history bound to that wrapper. Verified calls borrow that same history.
The concurrent primitives append the handles, inputs, and outcomes they
actually dispatch. The wrapper proves the complete appended sequence.
An invalid index appends nothing. A drain also owns a fresh tracked
callback history. Each visit advances that same history with the supplied
callbacks and their resulting states. The drain consumes it to issue a
receipt. A checked caller supplies the dispatch history and receives the
drain receipt in `proof_with!`. Ordinary Rust uses the same method
signatures.

The [public drain methods](src/queues/partitioned/drains.rs) pass the
requested start and limit into the [traversal](src/queues/partition_traversal.rs).
The traversal visits each partition at
most once from the wrapped starting index. It passes the remaining budget to
each partition, never adds more than the caller's limit, and stops when the
budget is spent or every partition has been visited. The
[single- and multi-consumer adapters](src/queues/partitioned/drains.rs)
prove that each observation records the particular consumer selected,
the budget it received, and the count it returned. The callback trace
starts with the supplied callbacks and passes the resulting callback
state to the next partition. The wrappers require the supplied callback
preconditions before invoking a concurrent drain. Calls without a predicate
select the underlying drain operation with no stop. They use the
[concurrent queue dependency](src/queues/partitioned/trusted.rs).

A [targeted drain](src/queues/partitioned/targeted.rs) records the actual
consumer, requested budget, and callback arguments sent to that consumer.
Poll records each attempt and returns the first successful result. A poll
request is created only for an in-range partition and consumed by its poll. Checked
poll, peek, clear, and targeted drain calls refuse an absent partition before
dispatch. A queue-wide single-consumer peek checks in order and reads again
from the first partition that reported a value. A multi-consumer peek passes
the supplied callback forward unchanged across misses. Whole-queue size and
emptiness reports combine the observations from the partitions visited.

Single-consumer clear records a clear of every configured partition in order.
Multi-consumer clear [claims the partitions in order](src/queues/queue/consumer_claims.rs).
It can start clearing only after acquiring every requested claim. On a
refusal, the guard releases precisely the acquired prefix without dispatching
a clear. The guard also releases those claims during unwinding. Its
[concurrent boundary](src/queues/queue/consumer_claims/trusted.rs) supplies
the linear claim from a successful atomic acquisition, releases the
corresponding claim, and drains one queue under that exclusive claim. The
proof records release and discard at those operations and checks their
complete ordered sequences. Acquisition stores each claim in the guard as
it succeeds. Normal completion and refusal explicitly release through the
same checked routine used by Drop. A discard requires a full claim set.
Both the single-queue Multi clear entry and the set-clear helper require
the private permit made by the dispatch-history adapters in verified code.

Each concurrent offer must return a refused item intact. Each concurrent
drain must return a count at most its budget and leave consumers in the
same slots. The concurrent queue still owns FIFO within
each partition, each delivery's identity, the callback's observed result and
state, and role release.
Those operations and partial acquisition rollback remain covered by the
[partitioned queue tests](tests/partitioned_queues.rs) pending the concurrent
queue proofs.

## Slab

The [slab](src/collections/slab.rs) proves that each live value keeps its index
until removal. Empty slots form a LIFO sequence with no duplicates, and that
sequence agrees with the physical links. A successful insertion reuses its
head or uses a reserved slot. A full slab returns the value or the uncalled
constructor and keeps its capacity. A checked lookup returns the corresponding value
or reports absence. Mutable access can change only the returned value.
Reserve preserves the values and vacancy order. It succeeds without growing
storage when the occupied count plus the request fits the reserved slots.
Clear leaves no live slots.

The [free-list proofs](src/collections/verus/slab.rs) use Verus's vector
sequence model and the [Rust replacement contract](src/collections/verus/std_specs.rs).
The [vector capacity boundary](src/collections/vec_support.rs) specifies
reservation and storage-preserving vector updates. The
[shared](src/collections/slab/iter.rs), [mutable](src/collections/slab/iter_mut.rs),
and [draining](src/collections/slab/drain.rs) iterators yield occupied slots in
index order and report exact remaining lengths. The mutable iterator's borrow
contract ties the returned value's updates to its source slot. Each step
preserves the relation between the current and final vacancy links. After
ending the Rust iterator borrow, verified callers can use
`confirm_slot_links` on the saved final iterator snapshot to recover the
slab invariant and the values of untouched slots. The snapshot and
confirmation are erased from the Rust build.

```rust,ignore
let ghost tail;
{
    let mut iter = slab.iter_mut();
    if let Some((_, item)) = iter.next() {
        *item = 42;
    }
    proof { tail = iter; }
}
proof { tail.confirm_slot_links(); }
slab.clear();
```

The draining iterator leaves the slab empty at the original capacity. Its
standard-library boundary uses a full-range vector drain, which empties
the vector when the iterator is created. Rust tests exercise allocation
reuse, partial draining, and destructor unwinding.

## Intrusive lists

The [list head](src/collections/intrusive_list.rs) records its endpoints,
length, membership, and order. Given a consistent store, push, pop, unlink,
and moves update the selected slot and exactly the affected neighbors.
Same-end moves validate the current endpoint and its adjacent link before
succeeding. A refusal leaves the head and slot values intact when the
store and link selector meet their contracts.

Clear validates the whole chain before detaching its members. Append
preserves both lists' order and transfers source membership in order.
An empty destination checks both source endpoints and swaps heads in
constant time. A populated destination checks its tail and the full source
chain before rewriting links. The
[chain proofs](src/collections/verus/intrusive_list.rs) relate those checks
to the actual visited slots and resulting links.

Verified storage implementations cover `Slab`, slices, and vectors.
A custom `SlotStore` must provide stable, distinct indices and write a
mutable borrow back to its original slot without changing other slots.
A link selector must return normally, select the same field throughout an
operation, and limit writes to the returned borrow. The proof checks the
selector's call preconditions and accounts for its writeback. The public
proof contracts preserve the head's identity during unary operations and
record the exchange on append into an empty head. A verified caller can
use an unchanged slot's frame or carry another list's consistency through
an update to disjoint slots. Double-ended iteration yields the exact slot order when the store and selector agree
with the list. Its lower size hint is zero and its upper bound is the
remaining recorded length. On a mismatched store, iteration can yield a
recorded slot before stopping in that direction.

The [identity comparison](src/collections/intrusive_list/trusted.rs) uses
`Arc::ptr_eq` on two live allocations. Proof-only fractional resources
distinguish identity generations. Each head allocates its identity once,
and each retained link keeps it alive after its head drops. A verified
caller can borrow the link's witness to prove that a newly constructed
head has a distinct identity. The allocation
test covers push, move, unlink, append into empty and populated lists,
clear, and reuse without further allocation. The list unit tests cover
invalid storage and stale-link refusal.

## IndexedHeap

The [indexed heap](src/collections/indexed_heap.rs) stores at most one key
per reserved slot. The position table and heap agree on each live slot.
Insert, replace, and removal preserve the bindings of other slots and
restore heap order. Pop returns a minimum and peek returns the root.
Refused insertions and updates return the supplied key. Iteration follows
heap order and reports its exact remaining length.

A heap starts with an empty slot range or the exact requested capacity.
Explicit reservation grows that range, and cloning and clearing preserve
it. Cloning relates each key to the source key at the same slot. The clone
keeps heap order when cloning preserves key comparisons. The insertion proof uses the [vector capacity boundary](src/collections/vec_support.rs)
to keep mutations within reserved storage. The proof assumes stable, lawful
`Ord` and `PartialOrd` comparisons that return normally.
The [heap ordering proof](src/collections/verus/indexed_heap.rs) checks the
lookup table and order after each mutation. Rust tests exercise allocation
reuse and the standard vector cleanup when a key destructor unwinds.

## U32SlotMap

The [slot map](src/collections/u32_slot_map.rs) admits any 32-bit key and any
machine-word value. Its fixed table has at least twice the configured
entry limit. A replacement preserves the count, and a refused new entry
leaves the table unchanged. Lookup reaches every admitted key even when
its probe chain crosses the end of the table. Removal shifts displaced
entries backward to preserve those lookup paths. Clear empties the
table and keeps its capacity. Iteration returns each live pair once in
slot order, with an exact remaining length.

The [probe and shift proofs](src/collections/verus/u32_slot_map.rs) use a
[deterministic hash contract](src/collections/verus/u32_slot_map_support.rs).
Correctness holds for any collisions. The
[representation boundary](src/collections/u32_slot_map_support.rs)
supplies the platform allocation limit and preserves slot order when
converting the backing vector to a boxed slice. Runtime tests exercise the
allocation behavior, invalid constructor limits, and colliding keys.

## Collection and queue runtime coverage

Regular Rust and Bazel CI exercise compiled collection and queue entry points.
The checked arithmetic, collection invariants, and wrapper transitions replace
duplicate behavior tests. Retained runtime cases exercise native allocation,
representation, destructor and unwind behavior, and the collection proofs'
store and selector contracts.
The concurrent queue tests continue to exercise role admission, contention,
delivery, and FIFO within partitions. Miri selects those native cases alongside
its existing concurrent queue coverage. The ClosableCount runtime tests continue
to exercise Rust destructor dispatch.

## Owned state

A verified [`Owned`](src/sync/owned.rs) caller holds a permission for the cell
and a thread view. Each access requires the caller's view to include the prior
owner's access. Reads use a positive share and writes require the full
permission. A write callback's result and final mutable reference value agree
with the returned proof state. Each access supplies the view for the next handoff.

Plain Rust callers establish the ordering required by the safety contract.
During a write, access goes through the callback's reference, including access
on the same thread. The [raw cell boundary](src/sync/owned/trusted.rs) translates
permissions into Rust references. It relies on native `UnsafeCell` access,
Rust destruction and borrow lifetimes, and the [thread-view contracts](../euhedral-weak-memory/PROOFS.md).
The [runtime tests](tests/public_api.rs) exercise ordered handoff in both
directions, copy access, and destruction when a callback unwinds. Miri runs
these cases against the native cell.

## Lifecycle locks

[`LifecycleMutex` and `LifecycleRwLock`](src/sync/lifecycle/locks.rs) return the
actual native guard, borrow, or owned value, including on poison recovery.
`try_lock` reports contention through the native result. A verified caller
holding an actual mutex guard can prove that a second try on the same native
mutex returns `None`. Live shared and exclusive guards obey the native
read-write lock's compatibility rules. Verified guard access relates `Deref`
and `DerefMut` to the guarded value, and the owner-only `get_mut` proof describes
the initial and final values of the actual native borrow.

The [native lock boundary](src/sync/lifecycle/verus/specifications.rs) supplies
standard-library acquisition, exclusion, guard identity, access, and poison
ownership. A value observed within one guard or borrow has no proof of continuity
across released acquisitions. The [runtime tests](tests/unit/sync/lifecycle.rs)
exercise native mutex acquisition and read-write guard access through the
write and re-lock case. Other cases cover poison recovery, contention, and
debug hot-scope checks, including inactive scopes. Miri selects native
contention, poison recovery, and re-locking.

## Waiters

[`Waiters`](src/sync/waiters.rs) keeps at most one registration per thread. Nested
waits share that registration while it is live. Returning or unwinding from a
nested wait preserves the outer registration. A wake drains the current set and
unparks each thread in that snapshot once. A wait that continues after a drain
registers again.

The [checked list transitions](src/sync/waiters/registrations.rs) use the actual
mutex guard and record its final state before unlocking. Removal authority belongs
to the registration that created it. Exact cleanup preserves unrelated entries.
A drain releases the lock before notifying, and each native notification consumes
one obligation for the exact removed entry. The source trust check requires one
acquisition and one consuming wake operation at the public entry.

Each [parking attempt](src/sync/waiters/attempt.rs) checks its registration, calls
the supplied predicate, and observes membership after that call. Timed attempts
use the remaining duration from their own clock observation. The predicate runs
without the list lock. The [parking loops](src/sync/waiters/wait.rs) prove that
an untimed wait returns after observing a true predicate. A timed wait can also
return after observing the deadline. Progress depends on scheduling and on
callers publishing the condition and waking waiters as needed.

The proof relies on native clock and parking operations, live `Arc` allocation
identity, the vector storage operations, and Rust destructor dispatch during
unwind. The pinned verifier handles by-value predicate calls. Verified closures
with mutable-reference captures are outside that support. The
[registration tests](tests/unit/sync/waiters/registrations.rs) exercise nested
cleanup, allocation identity, unwinding, and re-registration after a wake.
Miri runs these cases alongside the public wake and deadline tests.
