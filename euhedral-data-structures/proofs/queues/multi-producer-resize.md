# Multi-producer reservation and resize

## Counter-cycle scope

The proof is conditional. For each tail and epoch observation used by a
dependent compare-and-exchange, the corresponding counter must advance
strictly less than one full cycle from the write the observation actually
read to that compare-and-exchange. A successful epoch renewal can supply its
exact new write to a later reservation.

Tail and epoch use signed 64-bit counters that advance by two per item
position. The tail's low bit marks resize. Starting from zero, the sign
changes after `2^62` item positions, and the same counter bits recur after
`2^63` positions (`2^64` counter units). The bound counts counter advances
for each observation independently of elapsed time, throughput, or total
queue lifetime. The [native wrap tests](../../tests/unit/queues/core.rs)
cross the signed boundary in ordinary reservation and resize.

At a billion item positions per second, a full tail cycle takes about 292 years.
It is physically implausible for the OS to preempt a producer that long between reading the current tail and attempting its CAS.

The checked [ticket receipt](../../src/queues/sp_access/verus/history.rs)
identifies the physical atomic word and the exact write stamp. The
[arithmetic lemma](../../src/queues/verus/ticket_period.rs) proves that equal
ticket bits denote the same logical position when the positions differ by
less than a full cycle. Both histories start at the constructor's actual
writes. Ordinary reservations, freezes, and reopening advance the encoded
tail strictly. The freeze contributes one counter unit, and reopening
contributes the second. A matching tail CAS within the bound therefore
reads exactly the stamp the producer sampled.

The epoch history is nondecreasing, with each write recorded at its actual
stamp. A renewal and a resize install can grant the same logical epoch.
The epoch CAS returns the actual read event and the successful write event.
A matching read within the bound denotes the sampled logical epoch, even
if its write stamp differs.

A [renewal carried across one resize install](../../src/queues/sp_access/verus/history/epoch.rs)
keeps its original observation. If that observation covers the
preceding install, consecutive stamps rule out inserting its CAS write
before any write in the old suffix. A delayed success can insert at the
old tip's successor. When the observed head is at or below the frozen
tail, its grant fits below or at the resize grant. Equal grants keep
both real stamps, leaving the resize install at the tip. The
[checked caller](../../tests/unit/queues/core/multi_producer_epoch.rs)
also covers failure when the CAS reads the installed epoch.

Once the delayed grant fits and is no greater than the epoch tip, a
later install preserves the bound. A competing renewal either fills a
candidate gap or inserts after an earlier write that already bounds
the delayed grant. Its new write cannot become another matching read
before the delayed producer's actual observation recurs. That follows
from the competing CAS's strict logical advance and the per-observation
counter bound. [Epoch history preservation](../../src/queues/sp_access/verus/history/epoch/preserve.rs)

## Observed head distance

For an epoch renewal that succeeds, let `E` be the logical position of
the epoch write read by the CAS, and `H` the logical position of the actual
head write the producer observed. The unsigned check needs
`0 <= E - H < 2^64` counter units. By the epoch recurrence bound, `E`
equals the sampled logical epoch. The producer's earlier tail sample can
have the same bits in another cycle. Subtracting the observed head from
those bits yields `E - H` under this condition. If the result is below the
window, the CAS grants `H + window`, strictly above `E`. If the physical
history permits only a failed CAS, there is no new grant and the head
distance condition is unnecessary.

## Bounded refusal

Let `T` and `H` be the logical positions of the actual tail and head
writes read by the producer. The bounded check returns full when the
unsigned distance equals the configured window `W`. To exclude a head
that has advanced almost a full cycle past the sampled tail, the check
requires `H - T < P - W`, where `P = 2^64` counter units. The condition
uses the tail write even when the epoch sample has the same bits.

The checked comparison establishes `T - H >= W` and a residue of `W`
modulo `P`. If the backward distance is below `P`, then `T - H = W`.
An observed distance above `W` retries. Refusal performs no CAS, so the
two CAS recurrence bounds cannot establish this read-distance condition.
The whole-queue proof also needs to bound the backward distance and
show that the two observations witness a full state during the call.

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

The queue-level proof still needs to establish these properties.

- **Coherence across words.** The observed epoch and head must justify credit
  at the sampled tail. Across intervening installs, the caller must connect
  its observed head to the relevant frozen tail or learn the install's view.
  A resize installs credit at or above prior epoch
  positions and must see the preceding install. CAS writes are consecutive
  after that install, so the next install follows the whole suffix, including
  renewals outside the resizer's view.
- **Chunk and slot custody.** Tie the sampled generation and reserved
  positions to the live chunk and its slots.

The counter conditions have no runtime enforcement. Safe-API behavior
outside them remains unresolved.

## Ordinary reservation

The producer acquires the tail and epoch before attempting a reservation.
The tail sample carries the message of the write it read. When the
sampled epoch is exhausted and the head has freed room, the producer can
acquire the head and advance the epoch with a strong AcqRel CAS. Its
successful update carries that head sample and records the new limit.
Both the sampled epoch and a successful renewal provide evidence tied
to the physical queue words assigned at initialization. Reservation
and freeze borrow the epoch authority from that same pair.

The strong AcqRel tail CAS claims the smaller of the requested count
and the available room for a current same-generation sample. Tail
history starts with one write and stays consecutive through reservation,
freeze, and reopening. A successful update cannot insert its write after
an earlier stamp, since that write stamp would already exist. A failed
CAS gives a Relaxed read and no claim. The producer retries from a new
tail sample.

An epoch update grants room for producers to compete for. A successful
tail CAS gives one producer the interval. The producer can publish its
items later through their slots. The consumer stops at the first empty
reserved slot, even if a later reserved slot is ready. The head stays
with that unready slot and the consumer keeps its chunk live.

## Resize publication

The [native queue core](../../src/queues/core.rs) freezes an exhausted
tail with a strong AcqRel compare-and-exchange that sets its low bit.
The checked access returns the exact read and write event on success.
Success establishes that the sampled epoch and tail have the same
logical position. Failure returns the value and event of a Relaxed
read, preserves both prior samples, and grants no resize claim.

The resizer installs the producer's new chunk pointer, stores the new
epoch with Release ordering, and publishes the old chunk's LINK. An
Acquire that reads this epoch write receives the resizer's view of the
head even if the tail is still frozen. A sealed resize claim ties the
epoch store to the physical queue words, the sampled tail ticket and
write stamp, and the configured window.
It records the LINK Release for the successor at that boundary. The
Release fetch-add that reopens the tail publishes a view covering both
the epoch store and the LINK Release. This update reads the frozen
write, clears the flag, and reserves the first slot of the successor.
The installed epoch and reopened tail preserve their logical positions
across signed wrap.

The caller ties the sampled generation to the predecessor's LINK slot and
staged successor cell. The caller supplies the view
covering the freeze through publication and establishes that the
frozen write remains current when it stores the epoch and reopens the
tail. It supplies LINK custody and the relation between the native
producer chunk pointer and the published successor. The epoch Release
carries the head floor the resizer has acquired. The caller establishes
that the floor is sufficient for the logical credit calculation.

A producer that acquires the reopened tail receives its publication
view. A successful ordinary reservation carries that view forward to
later readers.
