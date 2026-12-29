# Progress of the banked stacks

A caller can lose every race while other callers finish operations.
Lock-free progress concerns the set of operations on a stack. It gives
no deadline for a push, a pop, a drain, or a particular producer. Both
the free-index stack and all class heads of one size-class pool use this
argument. The object pools use the queue protocol instead.

## Which executions the bound covers

Start at successful construction. Count each invocation of the banked
push, pop or detach once, including invocations that start on a tagged
head and cross to a cohort. Count a detach as completed only on return
from the primitive, after taking ownership of its suffix or observing
an empty class. Returning its entries and running a user's callbacks
are separate steps. A class head can be
empty while its drain is still delivering entries.

The [finite-prefix proof](../../src/pool/banked_lifo/cohort_admission/proof/verus/system.rs)
assigns each invocation the next ordinal at entry and an execution
slot. The slot can be reused only after the previous call returns.
Each return records how many calls had entered. Even if both calls have
returned by the end of the prefix, an earlier call using the same slot
must have returned by the later entry. A suspended call keeps its slot.
Two simultaneous calls on clones or
on the same shared reference need two slots. A nested call needs its
own slot if its parent is still in the primitive. Use one execution
across all heads sharing the allocation tables. Each instance has
finitely many preallocated heads, records, slots and epochs. A new
instance starts a new history.

Write `W` for an upper bound on simultaneously outstanding calls, `D`
for returned calls and `n` for all entries. Every entry is returned or
uses one of those slots, so `n <= W + D`. A fixed width is a hypothesis
on the execution. Over time, the program can clone more handles or
start more operations without bound.

The trace must include the operations that actually ran. Keep the
following evidence for every finite prefix, including suspended work.

* Each call has its actual successful head updates. A push has at most
  one installation, a detach one admission, and a pop one admission
  and at most one later successful physical removal. A counted pop can
  remove a tip installed **after** its admission. Count these two updates
  at their physical times. The first transition from an uninitialized
  head has a separate place.
* The selector log used for a call covers its observations through its
  last recorded loss. Each changed nonempty destination must match the
  physical selector and timestamp of the successful comparison or the
  initial transition. The initial load leaves the uninitialized word
  alone. The first successful installation is the first write after
  construction. The failed-walk confirmation proves that it read an
  initialized word. Include callers that won and paused before return.
* Each bitmap observation includes all earlier successful reservations
  on that inventory, including records and epochs already released.
  Match each reservation to its actual candidate position and birth
  revision. An immediate removal can precede the retained-pop loop.
  A live or winning attempt has its own position. A rejected proposal
  belongs to the selector loss that retired it.
* Include every failed iteration of the admission and candidate loops.
  Include the epoch scan prefix at each candidate position, even while
  waiting for an epoch. The counts measure back edges of the loops.
  Calling one attempt, or leaving on success, needs no retry charge.

The [invocation proof](../../src/pool/banked_lifo/cohort_admission/proof/verus/execution.rs)
projects the attempt, admission and epoch histories of each receipt
together. Each successful comparison records the two physical messages
and the thread views of the actual update. A record reservation names
its sponsor. For a first push the same candidate holds the epoch
reservation and scan history. While that push waits for an epoch,
each scan prefix is checked with one occupied execution slot and no
completed calls. This includes the point just after the epoch claim.

The omission flag checks two kinds of events. For each admission or
attempt prefix it checks changes to nonvacant selector destinations
through the last recorded loss, excluding initialization. A prefix
with no losses contributes no selector checks. For the flag to stay clear,
each change must match a successful comparison. In the retained allocator snapshots
the flag checks all valid record and epoch births, including claims
that have since been released. An unmatched birth also sets the flag. The candidate
must use the same inventory at that revision.

The [dispatch proof](../../src/pool/banked_lifo/dispatch/proof/verus/progress.rs)
projects returned operations, including empty results. The pair proof
reserves separate slots until both calls return, so its count also
works for overlapping invocations. With two entries the formula below
gives `L(2) = 1500`. Two private empty checkouts from a fresh free-index
stack establish the bound with the flag clear. For a publication and
a positive checkout, a clear flag implies the bound. A set flag gives
the caller an unmatched selector timestamp, record birth or epoch
birth. The bound may still hold in that case.

A clear flag does not rule out interference. For example, a winning
comparison can observe another caller's admission after the last
loss or without losing a comparison at all. The execution argument
supplies all actual invocations, their entry and return chronology
and their complete receipts at the cutoff. Verus checks the slot
constraints and the bound for that history. A caller-selected subset
cannot establish completeness. No scheduler trace is inferred from
a Rust execution.

## Physical sources of retry

A successful bitmap claim creates a fresh birth. Its return can remove
that occupation once. A newer claim at the same index cannot reuse the
old birth. In either allocator the [inventory history](../../src/pool/banked_lifo/free_ids/verus/inventory/history.rs)
satisfies `revision + occupied = 2 * births`. From the beginning of an
interval there are at most the initially occupied positions plus twice
the new claims in changes. A confirmation that writes back the same
bits contributes no revision.

A failed record sweep starts with the guarded
[allocation census](../../src/pool/banked_lifo/tagged/cohort/sample/proof/verus/census.rs).
The [quota proof](../../src/pool/banked_lifo/verus/quota.rs) checks
occupations in proposals, selected records, predecessor debt, payment
and retirement, and the remaining raw references. A stable miss in
the requested range contradicts this accounting. A failed attempt
identifies either a changed selector or a later bitmap change.
Reservations of a paused caller remain charged even when the payload
is not yet available. A first push retains its unused epoch position
through every [epoch retry](../../src/pool/banked_lifo/epoch_allocate/proof/verus/retry.rs).
A complete miss needs a later revision. The next scan starts at or
after that revision. Consecutive scans retain all earlier births,
including those released before the next scan. The first and last
snapshots therefore bound all the misses by the original occupations
plus twice the new claims. The checks at individual births use one
snapshot to recover its revision and count. The retry bound uses
both endpoints. After construction the proof does not depend on
another thread allocating or a suspended owner releasing a position.

[Retry prefixes](../../src/pool/banked_lifo/cohort_admission/proof/verus/progress.rs)
keep disjoint observation intervals on each physical clock. The
selector identity includes the word, occupation and publication. A
sample that writes the same word and preserves the same identity
cannot pay for a failed attempt. A failed strong comparison, a zero
pin, revalidation against a different selector, or a successful helper
clear supplies the corresponding observation. A successful clear can
force its own caller to retry. Each such clear needs a nonempty
predecessor. A change alone therefore need not complete a peer.

## A bound on unfinished work

For `n` total entries let `S = 4*n + 3`. For one selector there are at
most `2*n + 1` changes to nonempty destinations including initialization.
Clears alternate with those changes, allowing one more clear for a
nonempty starting state. This bounds selector edits by `S` even if
there are many current samples. Consequently one failed-attempt prefix
can charge at most `S` distinct selector losses.

Let `R = n*(S + 2)`. Per call there is room for one rejected candidate
per selector loss, one immediate removal attempt and one final or
pending candidate. A bitmap miss reserves no candidate. A first push
can additionally reserve one epoch per candidate. Matching the births
to these positions bounds each inventory by `R` claims and its
revision by `2*R`. In particular, a caller reserving and immediately
rejecting records cannot fund limitless retries with its own bitmap
traffic.

A call can use two selector prefixes, one sequence of record misses
and up to `S + 2` epoch loops. The bound on cohort retries is

```
L(n) = n * (2*S + (S + 3)*(2*R))
```

This intentionally loose polynomial counts work in the proof. It
does not change the executable cost of a call. For any proposed
number of completed calls `d`, more than `L(W + d)` measured retries
require more than `d` completions. With finitely many completions and
bounded width, an infinite sequence of those retries is impossible.
The conclusion depends on the complete physical history above.

## Other retry paths

The remaining loops have local bounds or interference witnesses. They use actual loads and strong comparisons. A historical read
can consume part of a finite prefix even after interference ends.

* [Tagged heads](../../src/pool/banked_lifo/banks.rs) use
  `guard_current` to acquire a bank reader and `current_tagged` to choose
  a head without a reader. A frozen word prompts a bank switch or the
  permanent fallback. Reader saturation prompts the fallback directly.
  A switch changes the word or observes a different word. Each
  comparison uses the timestamp from the earlier read, through the
  [physical selector history](../../src/pool/banked_lifo/tagged/selector.rs).
  A lost comparison witnesses a strictly later timestamp and a
  different value at that timestamp. A bank closure follows retirement
  or a lost attempt to activate a bank.
  A failed reader-count comparison advances the physical count
  observation. The initial selector load can be historical. Each
  outer retry then takes a current acquire sample. A closed gate seen
  from that sample cannot predate the opening that published the active
  bank. In an execution history containing that publication, the
  acquired floor rules out a closed observation during an open suffix.
  A mismatching refreshed head similarly requires a later change.
* `push_tagged`, `pop_tagged` and `detach_tagged` leave on a successful
  change or hand off to the cohort. A missed comparison reads a
  different word. An empty observation is confirmed by a current
  sample. A changed confirmation identifies a later write in the
  same history. With finitely many successful stack edits there are finitely many tag exhaustions,
  freezes and bank activations. A suspended reader can prevent reuse
  of a bank. The fallback does not wait for that reader. Once the
  selector stops changing, the active gate stays open. With bounded
  width and no further completions each caller can enter that bank
  once more. Each must then leave, pause, complete its own operation
  or witness a new selector change. Thus reader traffic alone cannot
  keep the count comparisons failing forever.
* [Pinning](../../src/pool/banked_lifo/pin.rs) retries a failed
  `try_pin_record` comparison. Each failure consumes a strictly later
  count observation. Once the count stops changing, only finitely many
  older timestamps remain. A zero-to-zero RMW can
  occupy a historical gap before a newer positive publication. The
  [root validation](banked-lifo-records.md) proves that the latest
  selector conflicts with the sampled occupation and publication.
  Otherwise its live structural reference would exclude that zero.
  Each candidate has finitely many pins, releases and predecessor
  payments outside these comparisons. The same finite-prefix argument
  for [claim_word](../../src/pool/banked_lifo/free_ids/proof/verus/progress.rs)
  charges failed bitmap operations to actual value changes. Once
  the number of candidates is bounded, each pin attempt either loses
  to a count change, takes a reference that can be released once,
  or sees zero. Other count changes come from the finite set
  of charges, releases and transitions of those candidates.
* The [cohort push](../../src/pool/banked_lifo/cohort_push/retry.rs),
  [pop](../../src/pool/banked_lifo/cohort_remove/retry.rs),
  [detach](../../src/pool/banked_lifo/cohort_detach/retry.rs) and
  [new_epoch](../../src/pool/banked_lifo/epoch_allocate.rs) loops use
  the cumulative bound. The detached cursor consumes a finite pending
  prefix. A last departure assigns a finite suffix to the drain.
* At the [size-class entry](size-class-pool.md), `reserve_with_progress`
  and `claim_from_word` charge strong comparison failures to strictly
  later count and word observations. `scan_after_miss` uses current
  samples of all words. The words are sampled
  at separate instants. If their initial values match a single legal
  state with the reservation, one initial word was nonzero and its
  failed claim must have seen a later zero. Otherwise no such state
  matches. For example, a free bit can move between words during a
  sweep so every sample reads zero. A stable bitmap rules out both
  explanations for a complete miss.

This last composition is an execution argument using the local
proofs. It presumes that the execution continues taking stack steps
and that the underlying atomic operations complete. It gives no
fairness, time bound, guarantee of successful input acceptance when
full, or termination of arbitrary callbacks. Initialization can fail
before an instance is available. A paused caller need never run again.
