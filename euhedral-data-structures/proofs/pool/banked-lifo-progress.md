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

## Tagged selector changes

The [selector history](../../src/pool/banked_lifo/banks/proof/verus/selectors.rs)
counts adjacent words with different values. An acquiring sample of
the same value adds no change. An edit from an active bank either
publishes another active word or freezes the head. A helper can
leave a frozen head by activating a bank or by installing permanent
fallback. Saturation can go directly from active to fallback. No
further change follows fallback.

Assign the head a potential of one while active, two while frozen
and zero in fallback. Every change plus the increase in potential
costs at most two per active edit and zero per helper transition.
The bound over an interval starting with potential `p` is therefore
`2 * (W + d) + p`, provided the invocation rows cover its active
edits. Each row names at most one successful edit. Its selector,
timestamp, comparison metadata and both messages must match the
physical change. For an incomplete list the proof identifies the
position of an actual unreported edit, even if the bound still holds.

An accepted [free-index push](../../src/pool/free_index_stack.rs)
exposes one such physical step. A tagged push identifies its own
edit inside the call. A cohort push identifies the switch to
permanent fallback seen on handoff. That switch may predate the
call. The checked interval for this client is just the identified
step. Its history contains one change and no unreported active edit.

The [retry count](../../src/pool/banked_lifo/banks/proof/verus/turns.rs)
starts at construction. Each changed word records its physical
history up to the new mark. A read or a same-word sample preserves
that mark. A later word with the same bits after intervening changes
has a different mark and a higher count. Each attempt carries its
previous observation into the next acquire. A failed comparison, a
changed empty confirmation and a switch attempt each spend at least
one change. A pop also spends one change for a closed gate or a
reader that fails validation. The pending prefix is checked on the
next attempt, before the caller needs to finish. This charges the
inner and outer loops against the same history.

The returned count for an accepted push is positive. The single-call
bounds for push and pop use just the caller's edit and report any
unmatched active edit by position. For a complete execution prefix
with width `W` and `d` returns, every such pending count is at most
`2 * (W + d) + 1`. Applying this bound requires an invocation row
for each active edit, including edits by paused callers. Repeated
help alone cannot pay for infinitely many retries.

## Reader traffic after a stable selector observation

A [guarded pop](../../src/pool/banked_lifo/banks.rs) chooses a bank from
a tagged word and compares the reader count with the value it just
read. Each failed strong comparison reads a different value at a
strictly later gate timestamp. The gate increments its own per-bank
failure count and records the compared and observed values, the
physical receipt and the memory orders. The returned trace must
match this record at every position. This order continues across
attempts that revisit the same bank. Both successful and failed
comparisons can occur before a call is suspended.

Consider one continuous opening of a bank beginning at gate timestamp
`p`. Bank zero opens at construction. For a later opening, the
[activation witness](../../src/pool/banked_lifo/banks/proof/verus/counts.rs)
includes the actual reopening from `CLOSED` to zero and the successful
selector update for that bank. If the caller's acquire sample includes
that installation for the selected generation, the count it reads
cannot predate `p`. The initial selector load may be historical. A
count comparison that still sees an older message can spend a
position in the prefix before `p`. On a closed bank only existing
readers can decrement the count until another physical reopening.

A [closed read](../../src/pool/banked_lifo/gate.rs) names the physical
gate and its exact message time. An active bank was either open at
construction or reopened after every such closed message. Entry and
departure preserve this fact. The selector publishes the opening
with the active generation. Even a historical acquire of that mark
orders the gate read after that opening. If this read finds the bank
closed, the next current selector sample must therefore have moved
on. A caller paused after closing a bank cannot leave peers retrying
a closed read on the same selector mark.

Take a proposed selector cutoff timestamp `c`. The
[reader entries](../../src/pool/banked_lifo/banks/proof/verus/readers.rs)
of each pop include one entry for every failed validation, followed
by at most one entry still under validation or used to finish. The gate
records the physical increment at each successful comparison and
counts that visit independently. A validation failure moves that same
entry into the prefix with the observed selector pair. Each pending
count failure and each returned report checks the complete ordered
prefix against the gate ledger. A completed tagged pop has one last
entry. A handoff to the cohort has none. A failed validation observes
two different selector words at increasing timestamps. After a lost
removal comparison, the reader keeps the earlier selector and the
word the comparison read, including the tag and slot. Both belong
to the same selector history. The next pair starts no earlier than
the preceding pair ended. Unless a pair
starts at or after `c`, there are at most `c + 1` entries per
invocation. Same-word selector samples do not justify a retry.

At any count observation `t` in the opening, the
[gate history](../../src/pool/banked_lifo/gate/proof/verus/traffic.rs)
gives `t - p + readers(t) = 2 * entries`. A stalled reader remains
in the count. Match each increment to its physical bank, timestamp
and messages in an invocation's row. With width `W` and `d` returns
the number of available positions is at most `(W + d) * (c + 1)`.
For a gate constructed at timestamp `f`, the number of failed count
comparisons by any one pop through this observation is at most

```
p - f + 2 * (W + d) * (c + 1).
```

This bound holds for the reported rows and the proposed opening
unless the history shows a closed count between `p` and `t`, a
validation mismatch starting at or after `c`, or an increment
without a matching entry. A bound that holds can still coexist
with one of these events. For one free-index checkout, bank zero's
constructor opening and cutoff zero, the
[public projection](../../src/pool/free_index_stack.rs) gives a
bound of two or identifies such an event. The comparison uses a
single occupied slot with no return yet. A closed count or unmatched
increment lies at or before the last failed gate comparison. A selector
mismatch can occur anywhere in the completed checkout, including
after that comparison. At a pending comparison only entries and
mismatches already observed are available to the proof.

Excluding omissions in the general argument requires covering all
entrants, including suspended ones.
The count bound does not establish that a selector eventually stops
changing.

## Reader retries across selector changes

The [dispatch cursor](../../src/pool/banked_lifo/verus/slot_actors.rs)
also bounds reader interference without an assumed stable suffix.
For a pool of capacity `C`, let `N` include every call entered in
the same catalog by the relevant read. At each tagged attempt the
[head guard](../../src/pool/banked_lifo/tagged.rs) compares the
observed selector rank with its current transfer count. At most
`C + N` publications and as many removals can have occurred. The
selector's rank is at most twice their sum plus one. A worker
can begin one attempt before any change. The cursor therefore
advances at most `4*(C + N) + 2` times per dispatch.

A visit can try to open up to two banks or try to enter one bank.
Repeated count failures within a visit keep the same permission.
A successful opening or increment spends it, even if the worker
then loses a selector comparison or pauses. Each gate retains
the payment through every later closure, departure and reopening.
From construction onward, the number of physical updates plus
the remaining readers plus one if open is at most one plus twice
the gate's payments. Closing or leaving uses a unit already held
there. The initial unit allows the first bank to start open.

The [ordered comparisons](../../src/pool/banked_lifo/banks/proof/verus/counts.rs)
of one checkout each require a different update of that gate.
A failed comparison may read an older value. Its timestamp still
fits the physical prefix at that gate's catalog read. Through each
failure the checkout's failed comparisons on this gate are at most

```
1 + 4*N*(4*(C + N) + 2)
```

For example, with capacity 70 and at most two unfinished calls at
the read, a prefix above 6,041 failures requires at least four
cumulative responses. Both banks use this bound independently.
Their observations need not describe the same moment.

The [shared caller](../../tests/unit/pool/free_index_stack/public_clients.rs)
uses an externally supplied stack with permission for other workers to
run. It checks the implications for either bank and for a selected pin
attempt on both operations. The physical comparison branches establish
the bounds even if the caller never gets this far. The example does
not require a schedule that forces a particular number of failures.

## Record pins across proposals

A [pin attempt](../../src/pool/banked_lifo/pin.rs) starts from a
relaxed count observation. A failed strong comparison supplies both
the expected positive count and a later, different count. The
[observation intervals](../../src/pool/banked_lifo/banks/proof/verus/intervals.rs)
of that attempt are ordered and can share only their endpoints.
The count history contains a change from a positive count inside
each interval. A zero-to-zero sample cannot pay for a failed
comparison. Timestamps can have gaps after a zero. A gap has weight
zero in the accounting, and the transition out of a positive count
has a physical successor.

Each proposal row can supply one new record generation and one
successful pin. A rejected proposal still supplies its count birth.
A pin that lost head validation still supplies its successful count
increment. For a stack with capacity `C`, a new generation supplies
between one and `C + 1` references. A successful pin adds one
reference. Every decrease consumes at least one. For each count
history through the comparison there are at most

```
(C + 1) * births + 2 * successful pins
```

changes from a positive count, including the pin increments
themselves. The [matching proof](../../src/pool/banked_lifo/pin/proof/verus.rs)
uses record identity, timestamp, stored count and message view for a
birth. A pin must match both messages and the strong update on that
same counter. One row cannot pay for two different rises of one
kind in that history. A paused owner keeps its reference and the
bound needs no eventual release.

A push waiting for a new epoch still reports every prior proposal
in retry order. On a pop the pin and publication steps record their
own observations before the caller reports the attempt. The last
proposal of a successful root removal must match the identity and
publication installed by its winning comparison. Immediate removal
uses an existing reference. A retained retry that replaces a record
must report its successful pin on that record. The winning branch
retains the whole sequence separately. An immediate win has one row.
A retained win has an admission row, a row for each retry and a
winning row. The successful pin uses the generation's publication
message and the same physical count. That count stays positive from
the generation's birth through the pin's load, so reuse of the index
cannot transfer a pin across generations.

[Across calls](../../src/pool/banked_lifo/pin/proof/verus/aggregate.rs),
let `P` be the number of supplied proposal rows. A cohort push
contributes its retries and its winning or pending row. Pop can also
contribute an immediate removal before retained retries. Tagged
completions, empty admissions and detach supply no pin rows.
Therefore `P` is at most the measured cohort retries plus two per
entry. With the complete cohort histories above and `d` returns,
`P <= L(W + d) + 2*(W + d)`. Across those rows there are at most
`(C + 3) * P * P` failed pin comparisons unless a row identifies a
physical rise with no matching birth or pin in the supplied rows.
An unmatched rise can coexist with the numerical bound.

A [public push and checkout](../../src/pool/free_index_stack.rs)
project both counts and any unmatched rise. The fallback push
identifies its own count store in the final proposal row. For a
live execution the supplied rows must include all heads sharing
the table, even proposals paused after publishing a count or
taking a pin. At each comparison failure the partial row can join
the enclosing operation's prefix without any later outcome. The
summed theorem counts the comparisons actually recorded in its
input rows. The caller must supply the full trace at the selected
cutoff.

There is also a bound for each pin loop that needs no supplied rows.
Let `N` be all calls entered in the same catalog by the read at that
loop's last failed comparison. The physical cohort bound below gives
at most

```
V(C, N) = 1 + (5*C + 2 + 4*N + 2*N*(5*C + 3 + 4*N))
```

visits per dispatched invocation. The extra visit allows an immediate
pop before retained attempts. A missing bitmap candidate can refund
a reservation. The visit that tried to obtain it still counts, so a
pin acquired before that miss remains covered.

[Each visit](../../src/pool/banked_lifo/verus/slot_actors.rs) permits
one count publication and one successful pin. The physical count
[retains those payments](../../src/pool/banked_lifo/verus/refs_history.rs)
through retirement and reuse. At every update, the number of changes
from a positive predecessor plus the current count is at most the
accumulated payments times `2*C + 2`. A successful increment adds two
to this sum. A decrement consumes at least one count unit and adds
one change. A zero confirmation in a historical gap adds nothing.

Each failed comparison in one loop needs a distinct change. The
catalog can have issued at most `2*N*V(C,N)` payments, so a single
loop has at most `2*N*V(C,N)*(2*C + 2)` failures. This holds at
each repeated attempt, even if its owner never returns. Different
workers can lose to the same change. For instance, at capacity 70
with at most two unfinished invocations at the read, more than
5,826,260 failures in one loop require at least four recorded
responses. Those responses can include older calls and other heads
in that catalog.

## Bitmap word retries

A call to [claim_word](../../src/pool/banked_lifo/free_ids/proof/verus/progress.rs)
first reads a bitmap word. It retries in two cases. A strong comparison
fails and returns different bits, or a current sample finds an available
bit that the preceding read missed. Each comparison uses the preceding
read as its expected word. Ordered reads of a single location place the
two observations in the same physical history, with at least one bit
change between them. The next retry starts at the new observation.
Those intervals can include stale reads, but cannot spend the same bit
change twice.

Each word counts the value changes through its physical timestamp.
A claim or a release advances that count and the inventory revision.
A zero-mask RMW advances only the timestamp. At each retry the count
is at most the revision sampled under the word permission. A terminal
miss still covers the retries. A winning claim strictly exceeds their
count because it includes the winning edit.

Both bitmaps check the actual sampled revision against the grants
held by that inventory on each of the two retry paths.
Let `N` count all invocations entered in the same catalog by the
read at the last checked loss, and let `C` be capacity. One scan
can retry that word at most `2*N*(5*C + 3 + 4*N)` times through
that loss, including when the call never returns. The count and
its catalog totals travel with the last physical conflict through
the rest of that word's scan. This bound needs no history supplied
by the caller.

Apply the [invocation bound](../../src/pool/banked_lifo/cohort_admission/proof/verus/execution.rs)
to each prefix with `n = W + d`. Even a worker waiting inside a scan can
spend at most `2*R` retries on that word unless there is an unmatched
event in the supplied rows or a birth in the sampled inventory with no
matching reservation. The sample may include a birth newer than all
the finished claims in the rows. Include reservations held by paused
workers through the cutoff. A returned push and checkout project the
record and epoch revisions of the publication. With two entries a
clear omission flag bounds both revisions by 52. An unused inventory
has revision zero in this projection.

There are finitely many words per sweep. With complete histories and
a fixed return count the cohort bounds give finitely many attempts
and sweeps, so this per-word bound also limits their total retries.
The per-word counts are separate from `L(n)`.

## Other retry paths

The remaining loops have local bounds or interference witnesses.
A historical read can consume part of a finite prefix even after
interference ends.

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
* `push_tagged`, `pop_tagged` and `detach_tagged` leave on a successful
  change or hand off to the cohort. A missed comparison reads a
  different word. An empty observation is confirmed by a current
  sample. A changed confirmation identifies a later write in the
  same history. The selector bound counts changes across freezes
  and activations using the active edits in the supplied prefix.
  A suspended reader can prevent reuse of a bank. The fallback
  does not wait for that reader. Stable-selector traffic gives
  a tighter bound within a continuous opening. The gate's physical
  payments also bound losses across changes and stale observations.
* [Pinning](../../src/pool/banked_lifo/pin.rs) retries a failed
  `try_pin_record` comparison. Each failure consumes a strictly later
  count observation. Once the count stops changing, only finitely many
  older timestamps remain. A zero-to-zero RMW can
  occupy a historical gap before a newer positive publication. The
  [root validation](banked-lifo-records.md) proves that the latest
  selector conflicts with the sampled occupation and publication.
  Otherwise its live structural reference would exclude that zero.
* The [cohort push](../../src/pool/banked_lifo/cohort_push/retry.rs),
  [pop](../../src/pool/banked_lifo/cohort_remove/retry.rs),
  [detach](../../src/pool/banked_lifo/cohort_detach/retry.rs) and
  [new_epoch](../../src/pool/banked_lifo/epoch_allocate.rs) loops use
  the cumulative bound. The detached cursor consumes a finite pending
  prefix. A last departure assigns a finite suffix to the drain.
* At the [size-class entry](size-class-pool.md), the three retry loops
  have per-call or per-word bounds. These include mixed sweeps where
  each current sample reads zero at a different instant.

## Public invocations

For the initialized [free-index stack](../../src/pool/free_index_stack.rs)
and [size-class pool](../../src/pool/size_class_pool/dispatch.rs), each
public invocation can reach at most one banked push, pop or detach.
A size-class push attempts at most one reservation. The
[execution projection](../../src/pool/banked_lifo/cohort_admission/proof/verus/execution.rs)
assigns each inner invocation its distinct public entry. Invocations
that stop before the inner call can retain their public slots.
Those that stop after the inner call can retain them too.

In particular a detach can complete while its drain is still running.
The [walk](../../src/pool/size_class_pool/settle.rs) restores each
slot before entering its callback. The checked handoff allows another
public entry on a second execution slot while the drain remains open.
A completed nested push frees only its own slot. No return by the
drain or completion of its callback is needed for another worker to
progress. A nested call counts against the width like any other call.

The [actor catalog](../../src/pool/banked_lifo/verus/slot_actors.rs)
also counts transfers directly at the public operations. Entry gives
each caller its own ordinal. A response records the item count and
closes that ordinal. A new observation can include work after an
earlier response. At that observation, `entered = unfinished + returned`.
A drain still inside a callback is unfinished even if a nested call
has already returned.

A push holds the slot's actor outside the head from the bitmap claim
through the start of publication. If it stops in that interval, it
keeps both the actor and its unfinished entry. Authorizing a push
consumes that entry's dispatch right and reserves its actor. A refused
push never reaches this step. A successful publication spends one
reserved actor. The full free-index stack can also spend one startup
credit per initial slot. Binding each head spends its unique unbound
right, so the startup allowance `S` is at most the fixed head count
times the slot capacity.

Two workers can overlap after the first has taken its slot. In the
[checked interleaving](../../tests/unit/pool/size_class_pool/admission.rs)
the second completes a public push. Its response clock strictly
exceeds its own ordinal, which is later than the first worker's.
The subsequent catalog read finds the first worker still holding
its original slot and records at least one publication. The first
worker resumes with that same checkout and installs above the
second. The two public pops take those installations in reverse
order, distinguishing the slots and stamps even for equal values.

Charge one withdrawal per actor leaving the available roster, including
each member of a detached batch. Publications equal withdrawals plus
the number of actors still parked. Publications are at most
`S + unfinished + returned`. With at most `W` pending calls, more than
`2 * (S + W + d)` transfers therefore imply more than `d` responses.
This bound needs no list of caller receipts. In the cohort it charges
the admission that reserves a quantity. The later tip removal is a
separate physical update. An intervening push can change which item
the successful pop removes.

## Physical changes on one head

At a read under the [head guard](../../src/pool/banked_lifo/tagged.rs),
let `T` be this head's publications plus withdrawals and `C` its
capacity. The head keeps its own transfer count beside its roster.
The catalog checks that `T` does not exceed its aggregate transfers.
The two physical histories count changes of value. A same-word
update still extends the history but spends no change allowance.

The selector changes at most `2 * T + 1` times. Each installation,
pop or positive detach pays for its own change. If the change
freezes the selector, one unit remains for reopening the bank.
A switch to permanent cohort mode can spend one extra unit.
A worker paused at the freeze does not need to run again.

The cohort word changes at most `C + 1 + 2 * T` times. Starting the
cohort spends at most one change and carries at most `C` physical
links. A push can pay for both a changed root and a new link.
An admission or drain can pay for a changed count and a closure.
Each successful physical removal spends a link. Clearing a root
spends a closure. Moving a detached chain out of the root preserves
the bound. The payment for admission does not identify a later tip.

Both [free-index](../../src/pool/free_index_stack.rs) and
[size-class](../../src/pool/size_class_pool/dispatch.rs) publications
carry the selector stamp through the guarded read. The read
recognizes the installing update or the switch observed on the way
to the cohort. It can include subsequent changes by peers while the
caller is still unfinished. The free-index receipt keeps the push
evidence and relates it to the selector retries. The size-class
receipt keeps the sample, including the rank and history. Its
`stamp()` identifies the value publication. A successful size-class
push separately reads the catalog after recording its response.

With at most `W` pending calls, more than
`C + 2 + 8 * (S + W + d)` changes across the two words of this head
imply more than `d` responses in the catalog. This implication uses
the histories at the guard and the actual catalog entries. Several
workers can lose to one change. They cannot independently count it
as several physical updates. This bound applies to one head at one
guarded read. Summing across heads or cumulative snapshots can
count the same work more than once.

Only the index stack can start full. Its constructor gives the initial
publication rights to head zero. Size classes all start empty. The
catalog permits one initial binding per head and bounds `S` by `C`.
Thus more than `9 * C + 2 + 8 * (W + d)` changes force more than `d`
responses without a separate startup parameter.

## Cohort losses in one invocation

A successful cohort root comparison for push, admission, drain, removal
or clear changes the encoded pair of available count and record index.
An empty drain and a pop returning an item from a detached chain can
finish without changing this word. A separate publication identity
distinguishes reuse of an index. An observation that writes the same
word preserves the root identity and publication.
The [loss count](../../src/pool/banked_lifo/tagged/cohort/sample/proof/verus/mod.rs)
checks the point history against the published messages at each
timestamp. This includes reuse of a record position. An interval
that starts and ends at the same word with different publications
must contain a physical change.

The admission loops check their disjoint intervals after each loss.
The retained pop checks each retry prefix. The push checks its prefix
before each attempt. With `W` pending invocations and `d` recorded responses
at that read, each such prefix has at most `5 * C + 1 + 4 * (W + d)`
losses charged to the cohort word. A newly failed push can pause
before the next prefix check. The completed push includes all losses
in the prefix checked before its final attempt.

## Record and epoch reservations

[Dispatch](../../src/pool/banked_lifo/verus/slot_actors.rs) assigns one
allocation position to each invocation entering the stack. The position
starts at zero and can advance once per attempted reservation. A retained
pop can already have spent one position immediately after its admission.
A bitmap miss inside a retry loop returns the grant before the
next attempt. Every retry that retains a charge must account for a distinct
cohort change. A pending or final attempt needs one more position.

At each catalog read, `N` is the sum of unfinished calls and
recorded responses. With width at most `W` and at most `d`
responses, `N <= W + d`. Each dispatched invocation can use at
most `5*C + 3 + 4*N` positions. Each [successful record claim](../../src/pool/banked_lifo/free_ids/verus/inventory/proposal_operations.rs)
moves one grant into the inventory. A worker paused before its comparison
can hold a grant without yet adding a claim. A miss can return that grant,
but a successful claim leaves it with the inventory even after rejection,
removal and reuse. The inventory starts empty. Its revision plus the
number of occupied positions equals twice the number of claims. Hence
the revision is at most `2*N*(5*C + 3 + 4*N)`.

The [prefix check](../../src/pool/banked_lifo/cohort_admission/proof/verus/progress.rs)
reads the roster under the cohort guard. If earlier retries include
bitmap misses, it checks their final sample against the current inventory
and reads the roster again there. The earlier entry and startup counts
cannot exceed the corresponding later counts. Both the root losses
and the disjoint scan intervals therefore fit the bound at that last
read. No caller-supplied record history is required.

A [free-index push](../../src/pool/free_index_stack.rs) that uses
the cohort exposes those totals before its successful attempt. Its
attempt count is at most `5*C + 2 + 4*N + 2*N*(5*C + 3 + 4*N)`.
For example, at capacity 70, with at most two pending calls, more
than 4,102 attempts imply more than three responses by the read.
The retained pop checks the same bound before each retry attempt.
Its earlier admission loop has a separate root-loss bound. These
bounds apply to one dispatched invocation at a time. Several calls
can all lose to a single successful comparison. A thread can make
many calls, including nested ones. The response thresholds here
and in the epoch example include earlier or unrelated responses in
the same catalog. They do not require four new completions during
the push.

A push that reads the empty encoding and reserves a record also
[claims an epoch](../../src/pool/banked_lifo/epoch_allocate.rs).
Its position supplies one grant for each inventory. If the record
scan misses, the worker can refund both grants. After claiming the
record it carries the epoch grant through every failed scan and
spends it once at the successful bitmap comparison. A push into a
nonempty cohort and a pop never spend their epoch grants. If a
second push wins the head comparison, the losing proposal still
counts in both inventories. A stalled worker can hold an unused
grant or leave an occupied position behind.

The epoch inventory therefore satisfies the same revision bound
as the record inventory. Consecutive failed scans cover disjoint
revision intervals, so one epoch loop can miss at most
`2*N*(5*C + 3 + 4*N)` times by its last checked loss. This prefix
bound holds before the push installs a head or returns. In the
[free-index client](../../tests/unit/pool/free_index_stack/public_clients.rs)
a completed push exposes each attempt's empty observation and
candidate publication. When both occurred, its receipt identifies
the epoch claim and whether that candidate won. At capacity 70,
more than 3,730 failed scans in one such attempt with at most two
outstanding calls require at least four responses at the last scan
check. The client checks this implication without requiring rollover
or contention on a fresh stack. The epoch observation and the
earlier record observation are separate. Never add measurements
from different reads or different heads.

## From changing words to completed operations

Consider ordinary control flow after successful construction. Let
`C` be capacity and `W` a finite limit on simultaneous public calls,
including nested calls. A worker may pause permanently. It keeps
one place until its call returns. Reentry uses another place even
on the same thread. Suppose at most `D` public calls have returned
since construction. Set `N = W + D`.

Each public mutation enters its catalog once and dispatches at most
once. Invalid inputs, unsuccessful checkouts and empty calls can use
fewer resources. Every catalog read sees at most `N` entries. The
[credit reads](size-class-pool.md) also see at most `N` decisions.
A returning call may already have recorded its answer, yet still be
paused before the caller receives it. It still occupies a place in
`W` and counts only once in the entry bound. No synchronized read
across heads, words or catalogs is required.

### Checked ranks

Use the same upper bounds for every read in this prefix. For one
execution of a retry loop the [common allowance](../../src/pool/banked_lifo/verus/slot_actors.rs)
is

```
A = 5*C + 2 + 4*N + 2*N*(5*C + 3 + 4*N)
G = 1 + 4*N*(4*(C + N) + 2)
P = 2*N*(1 + A)*(2*C + 2)
M = A + G + P
```

These are upper bounds. No measured changes from different observations
are added. Verus checks at a charged ordinal `i` that `i <= M` and, if
positive, `M - i < M - (i - 1)`. The bound is conditional on the entry
or decision count at that read fitting `W + D`. It applies to these
actual steps.

* Selecting a tagged bank spends a passage before trying an opening
  or a reader entry. The cursor increases across visits, including
  lost validations and outer retries. It can spend at most
  `4*(C + N) + 2 <= A` passages. Each lost strong entry comparison
  also advances the checkout's failure count for that bank, bounded
  by `G`. A stale initial read remains legal.
* A lost admission for a pop or detach advances the observed cohort
  loss count. A push or retained pop charges its next attempt using
  the combined prefix of cohort losses and missed reservations.
  Both ordinals fit `A`. A caller that pauses immediately after a
  loss spends no further attempt until it checks this prefix.
* A missed epoch scan or a failed bitmap word iteration advances
  the local ordinal bounded by that inventory's funded revision,
  at most `A`. A lost pin comparison advances the current pin
  loop's count, at most `P`.
* A lost class credit comparison, lost slot comparison or failed
  fallback sweep advances its local count by one. The upper bound
  `2*N` fits `A`, including confirmed full decisions and pending
  reservations.

### Finite nesting

The remaining step is a control-flow argument for ordinary returns. Verus checks the local
ranks and the loops with explicit decreases. It does not execute a
scheduler or prove a temporal property over all interleavings.

In one class push, at most one credit reservation precedes the read-only
scan and fallback. A fallback sweep visits finitely many preallocated
words. Each word claim can take at most `M` retries and a final attempt.
There are at most `M` failed sweeps before a last sweep or suspension.
The public operation can dispatch at most one banked mutation.

In a tagged mutation, a bank switch or retried tagged comparison
requires another passage before another attempt. A non-tagged
observation ends that path. A dispatch can enter the cohort at most
once. One admission loop and one candidate loop suffice, with at
most one immediate removal between them. Each proposal can try one
pin and one record allocation. A push against an empty encoding can
also try one epoch allocation, even if it later loses installation.
Each allocation scan visits finitely many words. Each word visit,
epoch scan sequence and pin attempt has its own decreasing rank.
A paused proposal needs no future release to keep these bounds.

A detached chain has at most `C` members. Returning the slots and
credits does not add another mutation to that dispatch. Any reentry
is a separate public invocation. Callback code can block forever.
It keeps the drain's place in `W` until that call returns. Code
running only in the callback contributes no pool steps. A particular
drain needs normal callback returns to finish normally. The separate
[unwind handoff](size-class-pool.md) remains outside this claim.
Construction can fail before the instance exists. Subsequent stack
operations use preallocated storage.

Consequently finitely many invocations can take only finitely many
pool steps under the fixed cap when the atomic primitives complete.
If continued pool execution with bounded overlap had only finitely
many returns, all its prefixes would have one common finite `M`.
The finite nesting above excludes that execution. This gives
system-wide progress. It gives no per-thread fairness, successful
acceptance on a full pool, deadline or guarantee that any particular
callback finishes.

### Separate aggregate bound

With complete histories, the four cohort loops also have the
cumulative bound `L(W+D)` above. That projection needs every relevant
public and inner entry, its owner, return clock and physical receipts
through the cutoff, including unfinished attempts. The per-loop ranks
use actual reads at the charged steps and require no supplied history.
