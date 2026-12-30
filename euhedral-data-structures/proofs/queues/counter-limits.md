# Counter limits for multi-producer queues

A queue and a single fill can each span many counter cycles. A successful
reservation or resize freeze must match a tail less than one cycle past
the tail the producer read. A successful epoch renewal must match an
epoch less than one cycle ahead of the observed head. Bounded refusal
has a separate [distance limit](#bounded-refusal). A failed comparison
requires no such bound.

Tail and epoch use signed 64-bit counters that advance by two per item
position. The tail's low bit marks resize. Starting from zero, the sign
changes after `2^62` item positions, and the same counter bits recur after
`2^63` positions (`2^64` counter units). The bound counts counter advances
for each observation independently of elapsed time, throughput, or total
queue lifetime. The [reservation proof](multi-producer-resize.md)
tracks logical positions across the signed boundary.

At a billion item positions per second on one queue, a full tail cycle
takes about 292 years. If a producer reads the current tail, ordinary
OS preemption is extremely unlikely to delay its CAS for centuries.
A read can already be stale, so the proof counts advances from the
observed write instead of timing the pause.

The [live reservation protocol](multi-producer-resize.md) uses
[shared samples](../../src/queues/sp_access/native/shared_sample.rs) and
[atomic updates](../../src/queues/sp_access/native/live_ops.rs). The
[trusted operations](../../src/queues/sp_access/native/counter_limits.rs)
apply these assumptions to the actual comparison or refusal. Each
consumes proof of the relevant loads. The proof checks the queue,
the order of the loads, and the write selected by a successful CAS.
It does not assume the producer read the latest head.

A [session](../../src/queues/queue/role_types/multi_producer/session.rs)
can keep an aggregate tail bound to prove facts such as the absence of
an intervening reservation. Its [counter budget](../../src/queues/sp_access/verus/multi_producer/cycle_budget.rs)
then establishes the distance limits. Giving up this bound permanently
switches the session to per-reservation limits, including for its other
producers. They can share that proof permission while the consumer runs.

A fresh queue can instead surrender the entire initial budget and the
exclusive floor authority to start a reservation meter. Its only source
of new budget is a pair of counter units issued through that authority.
After issuing `n` pairs, the logical tail plus all unspent units is at
most `2 * n`. This covers the two separate advances during resize.
An authenticated publication at position `p` requires a tail of at
least `2 * (p + 1)`, so every such position is below `n`. A consumer
can use this bound without waiting for the producer to return.

Reservation units do not suffice to publish. The
[cycle protocol](../../src/queues/sp_access/verus/multi_producer/cycle_budget.rs)
tracks a second set of units for slot releases. Ordinary budget operations
supply both. A counted partition surrenders both initial balances.
Only a deposit in its [escrow](../../src/queues/verus/partitioned/credits.rs)
supplies release units. Each release consumes two units and registers
one distinct position. The number of released positions never exceeds
the number of deposits.

The sole reader holds a separate redemption cursor per partition. A
[counted drain](../../src/queues/core/assembly/drain_guard.rs) checks the
slot receipt against this cursor and the advanced consumer head. It
moves one entry into the guard before calling the consumer. A rejected
front leaves both cursors unchanged. The callback check also
pins their order
because a normal return alone cannot distinguish an early guard update
from a late one.

The meter counts grants across the lifetime of the queue. It places
no limit on their total and cannot establish the distance from any
saved observation. The same per-observation limits apply.

The separate [stationary bounded protocol](../../src/queues/sp_access/native/bounded_mp.rs)
uses six [trusted wrappers](../../src/queues/sp_access/native/counter_limits.rs).
The loads of tail, epoch and head each return a linear observation token.
The tail CAS, epoch renewal CAS and refusal check consume the corresponding
tokens. Their contracts assume the distance limits at those operations
under the same queue's history conditions. Neither protocol adds a
runtime check for these limits. Behavior beyond them remains unproved.

## Signed wrap with a live predecessor

A [verified caller](../../tests/unit/mpmc_consumer_client.rs) starts with a
two-slot growing queue, a multi-producer handle and a single consumer.
Induction on successful offers and polls reaches the last even positive
head ticket. Each iteration leaves one published item in the queue.
The caller retains the remaining counter credit throughout.

The producer publishes a second copy of the same value. The two
positions together exceed the chunk window. A head renewal cannot grant
that much space while the original item remains first. The
[generation proof](../../src/queues/sp_access/verus/multi_producer/live.rs)
uses the actual publication records and the active epoch to establish
that the second generation is later. Peek leaves the first position
intact. The two polls authenticate their respective generation and
position as the signed head moves from `i64::MAX - 1` to `i64::MIN`
and then `i64::MIN + 2`. A final poll finds the next position empty.

## Filling through a full cycle

A second [caller](../../tests/unit/mpmc_consumer_client.rs) starts with an
empty two-slot growing queue. For each position `n` it fills the queue
with `n` and polls that same value. Each published head returns the credit
for the next reservation. The induction crosses the sign change and
reaches head ticket zero again after `2^63` removals.

The producer leaves value `2^63` at the front, fills with 5 and 8, then
offers 13. It holds the remaining credit, so no other producer can take
an intervening position. The poll returns `2^63`, even though the head
has the same bits it had for value zero. The drain calls its callback
with 5, 8 and 13 in order and publishes head ticket 8.

## A peer between fill reservations

A [checked schedule](../../tests/unit/queues/core/pending.rs) keeps the
first producer's input vector open. A two-slot chunk grants one item per
reservation. If the input contains at least two items, a second producer
can win the next reservation after the consumer polls the first item.
For an input of 11 and 44, an offer of 22 gives the order 11, 22, 44.
A fill of 22 and 33 gives 11, 22, 33, 44. Equal values still occupy
distinct positions.

The first producer uses the reservation and publication steps inside a
growing fill. The second calls the public offer or fill. In the two-item
case the producer publishes both items before either is polled. The consumer
polls each item before the first producer resumes. The observer advances
after both polls for the pair and after each individual poll otherwise.
Each fill reservation starts at or beyond that observer's lower bound.
The checks cover arbitrary first input lengths, including a signed
crossing and the recurrence of zero when reached. The public
[fill contract](multi-producer-resize.md) accounts for concurrent calls
separately.

## Observed head distance

For a successful renewal, let `E` be the logical epoch of the write the CAS
matched and `H` the logical head the producer observed. The
[live renewal proof](../../src/queues/sp_access/verus/multi_producer/head_cover.rs)
uses the matched write's position. The head publication covers a tail
reservation whose epoch the CAS must respect, so `H <= E`. The observation
bound gives `E - H < 2^64`. The matched bits equal the bits the producer
used for its unsigned subtraction. Its result is exactly `E - H`.

Only a result below the window leads to renewal. The grant `H + window`
therefore advances past the matched write, even when the producer sampled
a different write with the same bits. A failed CAS adds no grant.

## Installing the next chunk's epoch

A resize freezes the logical tail at `L` and installs an epoch at `L + W`,
where `W` is the window. The [live installation](../../src/queues/sp_access/native/live_ops.rs)
proves that the previous epoch has reached at most `L + W`. The new
[epoch write](../../src/queues/sp_access/verus/history/epoch.rs) becomes the
latest, even when a concurrent renewal granted the same amount. This step
uses the frozen tail and needs no additional head sample.

The separate [producer state lemma](../../src/queues/sp_access/verus/multi_producer/producer_state.rs)
`install_won` preserves a distance bound relative to an earlier head
observation `H`. It takes `L + W - H < P` as a premise for that result.

## Bounded refusal

Let `T` and `H` be the logical positions of the actual tail and head
writes read by the producer. The bounded check returns full when the
unsigned distance equals the configured window `W`. To exclude a head
that has advanced almost a full cycle past the sampled tail, the check
requires `H - T < P - W`, where `P = 2^64` counter units. The condition
uses the tail write even when the epoch sample has the same bits.

The sampled tail cannot exceed the observed head by more than the
window. The cached epoch grants at most that much room. Together with
the refusal limit, this makes `T - H = W` the only possible distance with
the observed bits. A distance above `W` in the unsigned check retries.
The [refusal path](../../src/queues/core/assembly/mp_reserve.rs)
keeps both sampled writes and their views. The
[public receipts](../../src/queues/queue/role_types/multi_producer/session.rs)
therefore give the exact distance `W` on a bounded offer refusal or the
stop that ends a short fill. This argument assumes the stated limits for
each observation. It gives no bound on the lifetime of the queue.

A producer can refuse while a consumer is publishing free space.
The consumer may also advance after the sample. The observations do
not establish that the queue remained full or when a head advance
became visible to another thread.

## Storage and head visibility

Unbounded queues have no configured item cap. With no consumer progress,
each resize can advance the logical epoch by a whole chunk window.
For a ring of 1024 slots the window is 2046 counter units. Let `P = 2^64`.
After `k` resizes with `k * 2046 = P - 16` and a final fill, both tail and
epoch are logically `P + 2030` while head is still zero. The unsigned check
evaluates to 2030 and permits another eight item positions in the already
full chunk. The `k + 1` retained slot arrays are separate allocations.
With one-byte slots for zero-sized items with byte alignment, the arrays
alone require about 9.23 EB. With two or more bytes per slot they exceed
the entire 64-bit address space. Eight-byte slots alone would require
about 73.86 EB. Ordinary 64-bit user address spaces are much smaller
than this even for one-byte slots. [Linux x86 address space](https://docs.kernel.org/arch/x86/x86_64/5level-paging.html#user-space-and-large-virtual-address-space)

The same storage constraints apply to the earlier
[idle-size cutoff](sizing-and-indexing.md#idle-queue-size). They address a
persistently undrained backlog. An old observed head can include already
retired positions that no longer occupy that storage.

Live storage can bound the gap from the actual consumer position. The
producer uses an observed head write, which can predate retirements.
A successful reuse-ring pop acquires a view of a chunk retirement
published after consumer head advancement. A resize that allocates a
fresh chunk can skip that handoff, including when reuse is disabled. A
proof from allocation or reuse would need both a bound on storage ahead
of a published head and a chain importing that publication into the
producer's view.
