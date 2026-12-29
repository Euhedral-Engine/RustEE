# Multi-producer reservation and resize

The epoch tells producers how far they can reserve before checking the
head again. A successful tail CAS assigns a range to one producer. Each
slot then tells the consumer when its item is ready.

## Counter-cycle scope

The [counter limits](counter-limits.md) apply separately to the tail and
epoch writes a producer observes. Signed rollover is allowed. The proof
requires each observation to stay within one cycle until the CAS that
uses it. It also bounds the distance between the observed head and the
other counters. These conditions have no runtime checks.

The live proof uses a shared counter window to establish these limits.
It requires two units of available credit at entry to an offer. For a
fill it normally requires twice the input length, even for a bounded
queue. A bounded fill can instead hold the consumer and cover only the
area up to its fixed limit. This is a restriction of the current proof.
The queue takes the next reservation based on the space it observes.
A long fill can satisfy every individual observation limit while a
consumer frees space between reservations and the counters complete
a cycle. The shared window alone does not cover that call.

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
The recurrence bound identifies the sampled and matched logical epochs
even when their write stamps differ. The [live renewal proof](counter-limits.md#observed-head-distance)
uses the position of the matched write directly. It proves the new grant
advances beyond that position.

## A renewal racing a resize

A producer can read the epoch, pause, then try to renew it after a peer
has installed a new epoch. If the producer saw the previous install, the
writes since that install have consecutive timestamps. The only place
for a successful delayed CAS before the new install is immediately after
the last of those writes.

When the producer observed a head at or below the frozen tail, its
[renewal](../../src/queues/sp_access/verus/history/epoch.rs) grants at most
as much room as the resize. Even if both grant the same amount, each
write keeps its own timestamp. The resize remains the latest write.
The [checked example](../../tests/unit/queues/core/multi_producer_epoch.rs)
also covers a failed CAS that reads the newly installed epoch.

The [epoch history proof](../../src/queues/sp_access/verus/history/epoch/preserve.rs)
keeps this bound across later installs once the current epoch covers the
delayed grant. A competing renewal either fills a
candidate gap or inserts after an earlier write that already bounds
the delayed grant. Its new write cannot become another matching read
before the delayed producer's actual observation recurs. That follows
from the competing CAS's strict logical advance and the per-observation
counter bound. The [general callers](../../tests/unit/queues/core/multi_producer_epoch/induction.rs)
check both cases against the actual atomic operations.

## Ordinary reservation

The producer acquires the tail and epoch before attempting a reservation.
The tail sample carries the message of the write it read. When the
sampled epoch is exhausted, the producer acquires the head. If that
sample shows room, it can advance the epoch with a strong AcqRel CAS. Its
successful update carries that head sample and records the new limit.
Both the sampled epoch and a successful renewal provide evidence tied
to the physical queue words assigned at initialization. Reservation
and freeze borrow the epoch authority from that same pair.

The strong AcqRel tail CAS claims the smaller of the requested count
and the available room for a current same-generation sample. Tail
history starts with one write and stays consecutive through reservation,
freeze, and reopening. A successful update cannot insert its write after
an earlier stamp, since that write stamp would already exist. A failed
CAS gives a Relaxed read and no claim. That sample grants no right to
dereference the chunk. The producer retries from a new tail sample.

An epoch update grants room for producers to compete for. A successful
tail CAS gives one producer the interval. The producer can publish its
items later through their slots. The consumer stops at the first empty
reserved slot, even if a later reserved slot is ready. The head stays
with that unready slot and the consumer keeps its chunk live. Other
producers can link a successor and publish there while the winner is
paused. FIFO prevents retirement until the winner publishes and the
consumer reaches the link.

## Resize publication

When the sampled epoch equals the tail and the observed distance reaches
or exceeds the window, an unbounded producer may attempt to grow. The
[native reservation loop](../../src/queues/core/assembly/mp_reserve.rs) shared by `offer`
and `fill` checks the sampled tail with a strong AcqRel compare-and-exchange
that sets its low bit. It does not recheck the head. Space may already
exist or open before the successor is linked. The [source audit](../../../euhedral-hashing/tests/verus_trust/prefix_fill.rs)
checks this decision. The [resize race test](../../tests/unit/queues/core.rs)
drains the original chunk between the full observation and the freeze.
The checked access returns the exact read and write event on success.
A later epoch renewal alone does not invalidate a successful freeze.
The freeze checks the tail. Its proof needs the sampled epoch and tail
to have the same logical position if that tail is current. Failure returns the value and event of a Relaxed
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

The consumer acquires the old slot's LINK before releasing the head
at the chunk boundary. The boundary head write therefore carries the
epoch install for that LINK. A head write can already hold the same
ticket before the consumer crosses the boundary. The
[head-history proof](../../src/queues/sp_access/verus/multi_producer/head_boundary.rs)
uses the boundary's physical write stamp. Earlier observations are at or
below the frozen tail. Observations of that write or a later head write
receive the install, provided each later head writer keeps the previous
publication view. At the boundary, a consumer that has seen the current
vacancy can still read EMPTY after the producer releases LINK. It keeps
the staged successor and its current head cursor in that case. An Acquire that sees LINK authorizes the move.

The [consumer transition](../../src/queues/sp_access/verus/multi_producer/live_consumer_transitions.rs)
takes the successor recorded by the link and retires the predecessor.
It keeps the same item position and records the tail write immediately
before the freeze. The successor can still be staged. The
[consumer handoff](../../src/queues/core/assembly/growing_handoff.rs)
clears the old link and successor pointer, writes the successor cursor,
releases the boundary head and checks the successor's already-set entry marker.
The [separate traversal check](../../tests/unit/queues/chunk/multi_producer_head/traversal.rs)
illustrates the matching Acquire and the order of the boundary writes.
A single
producer needs the consumer's entry Release to renew credit in that
successor. It can [grow again](single-producer-credit.md) before entry.
In the [checked entry schedule](../../tests/unit/queues/chunk/growing_boundary.rs)
the consumer returns the predecessor before the producer updates its
chunk cursor. The [old-slot check](../../tests/unit/queues/chunk/multi_producer_head/pre_crossing.rs)
shows why a current-generation EMPTY or LINK at the frozen boundary
prevents a FULL observation from advancing past it. A head publication
after taking an earlier item preserves the bound.
The [head observer](../../tests/unit/queues/chunk/multi_producer_head.rs)
uses the native head Acquire to recover the corresponding install view.

The [delayed publication](../../tests/unit/queues/core/pending.rs)
starts with 7 in a two-slot chunk. One producer reserves position 1
in the successor and pauses. A peer publishes 22 at position 2.
A poll takes 7. A drain with room for all three also takes only 7 and
publishes the head at position 1. In either case the next peek and
poll see no item and another drain takes zero.
Its logical head stays at 1. Once the first producer publishes 11 and
hands off its view, peek borrows that publication in the reserved
generation. Drain removes it and delivers 11 then 22. These results
allow the physical cursor to cross the link before the item arrives.
They do not identify which read first observed the link.

## Live multi-generation invariant and reservation loop

The live multi-producer protocol assembles the pieces above into one shared
[objective invariant](../../src/queues/sp_access/verus/multi_producer/live.rs)
(`LiveShared<T, S>`, with transitions in
[live_transitions.rs](../../src/queues/sp_access/verus/multi_producer/live_transitions.rs)
and atomic wrappers in
[live_ops.rs](../../src/queues/sp_access/native/live_ops.rs)) covering both
growing and bounded queues across arbitrary epoch renewals, signed `i64`
ticket wraps, and chunk resizes.

- **Coherence and head coverage across words.** The
  [coherence lemmas](../../src/queues/sp_access/verus/multi_producer/coherence.rs)
  maintain the credit bounds across every tail and epoch update: every
  unfrozen tail write records the epoch write that authorized it, every epoch
  write sits at most one window above the latest tail write, and every tail
  write above a frozen resize boundary has seen that resize's epoch install
  (`installs_seen`, `tip_sees_install`).
  The [live head proof](../../src/queues/sp_access/verus/multi_producer/head_cover.rs)
  relates every published head to an unfrozen tail at or beyond it.
  The head's message has seen the timestamp of that tail write or
  a later one. It has also seen enough epoch credit for that tail
  and the required epoch installations. This is the condition checked
  by `head_covered_live`. It does not require the head to carry every
  fact known to the tail writer.
  The [renewal](../../src/queues/sp_access/native/live_ops.rs) uses
  `renewal_distance_live` and `renewal_fits_from_head_live` together
  with the counter limits to justify the distance and the new credit.
  At a [head release](../../src/queues/sp_access/verus/multi_producer/live_transitions.rs),
  `head_live_append_keeps` extends the history using the covering
  timestamp carried by the consumer.
  The [core caller](../../tests/unit/queues/core/mp_live.rs) takes a
  published item, crosses a link and publishes the new head through
  [the slot operation](../../src/queues/chunk/slot_link/mp_consume.rs),
  [the consumer assembly](../../src/queues/core/assembly/mp_consume.rs)
  and the release store in `QueueWord::mp_publish_head_shared`.
  The public [single-consumer](../../src/queues/queue/spsc.rs)
  and [multi-consumer](../../src/queues/queue/mpmc.rs) operations use the
  [consumer loop](../../src/queues/core/assembly/single_consumer.rs).
  An unpublished front prevents access to later items. Following a
  link may retire a chunk even when the next slot is empty. Peek leaves
  the logical head unchanged. Poll advances it by one on success. A
  drain releases each batch after the callbacks for that batch. See
  [consumer claims](concurrent-consumers.md) and
  [best-effort recycling](chunk-reuse.md).
- **Renewing the counter window.** The
  [counter budget](../../src/queues/sp_access/verus/multi_producer/cycle_budget.rs)
  keeps a shared floor at or below the tail and every producer's
  observed head. The floor can advance after a single observer or a pair
  accounting for all observer shares acquires the new head. The
  advance restores that many units of credit. A producer can bring
  in a peer at the new floor, retire its share and recover the share
  when they rejoin. The [session](../../src/queues/queue/role_types/multi_producer/session.rs)
  accepts a head observation returned by a successful public poll.
  Reading the head directly on a producer is internal to the crate.
- **FIFO across calls.** A successful reservation assigns a contiguous
  interval of positions. An offer uses one position. An accepted fill
  prefix can span several intervals, with other producers between
  them. At publication the queue records the generation, position,
  item and publication view. Two equal items at different positions
  remain distinct. Each position identifies one published occurrence.
  Shared state reachable through that item can still change.
  If the second call starts with the first call's completion visible,
  all positions accepted by the first precede every position accepted
  by the second. This holds for any two offers, two fills, or one of
  each in either order. Independent calls get disjoint positions and
  can interleave. A later position may be published first.
- **Removal order.** A successful consumer claim starts at the
  released head. The [retired prefix](../../src/queues/sp_access/verus/multi_producer/fifo.rs)
  contains the original publication for every position before the
  consumer cursor. Publishing a delayed item leaves that prefix intact.
  [Taking an item](../../src/queues/chunk/slot_link/mp_consumer_window.rs)
  extends it by one position and matches the value, generation and
  reservation mark at the old cursor. Crossing a link and restoring
  a refused transfer both keep the prefix unchanged. A clear retires
  items too. The order applies to removals within one queue. Calls
  can finish in a different order.
  Each shared drain visits increasing positions. Another consumer
  can take items between its batches. A failed claim can report busy.
  A reserved consumer has exclusive permission to consume across
  batches. It still releases the runtime claim after each batch.
  If it observes the entire published prefix, it drains that prefix
  in order up to the requested limit. An observed gap ends the drain.
- **Chunk retention and handoff.** The shared
  [generation ledger](../../src/queues/sp_access/verus/multi_producer/custody.rs)
  keeps earlier generations and their outstanding reservations.
  Freezing the tail gives the resizer exclusive use of the recycler's
  take endpoint. The [resize](../../src/queues/core/assembly/mp_resize.rs)
  prepares the successor, installs its epoch and separates the first
  consumer's entry permission from the live slots before publishing
  `LINK`. Publication makes the handoff available to the consumer.
  The consumer can cross while the tail is still frozen. Reopening
  reserves the first slot for the resizer and restores the recycler
  endpoint. The [transition](../../src/queues/sp_access/verus/multi_producer/live_transitions.rs)
  accounts for both possibilities at that point. The entry permission
  may still be waiting or the consumer may already hold it.
- **Checked reservation, offer, and fill.** The native multi-producer entry
  points live in
  [mp_reserve.rs](../../src/queues/core/assembly/mp_reserve.rs)
  (`Core::{mp_reserve, mp_offer, mp_fill}`) and the public role wrappers live
  in [multi_producer.rs](../../src/queues/queue/role_types/multi_producer.rs)
  and its proof-only
  [session module](../../src/queues/queue/role_types/multi_producer/session.rs)
  (`Producer<T, Multi, S>::{offer, fill}`):
  - `Core::mp_reserve` samples `(tail, epoch, chunk)` through
    [mp_sample.rs](../../src/queues/core/storage/mp_sample.rs) and
    [shared_sample.rs](../../src/queues/sp_access/native/shared_sample.rs),
    renews the epoch, resizes (on unbounded queues), or refuses (on bounded
    queues), and claims a contiguous interval through
    [shared_claim.rs](../../src/queues/sp_access/native/shared_claim.rs).
    A competing producer can win every retry. Verus checks the result
    when the reservation loop returns. It does not require the loop to
    terminate or the queue to remain full after a refusal. The separate
    bounded reservation loop for the object pools has its own
    [retry rule](../../../docs/verus/trust-checks.md).
  - `Core::mp_offer` and `Producer<T, Multi, S>::offer` publish a single item
    through [mp_publish.rs](../../src/queues/core/storage/mp_publish.rs) and
    [returned.rs](../../src/queues/chunk/slot_link/returned.rs), returning
    `Ok(())` on every normal return of an unbounded queue and untouched
    `Err(item)` on bounded refusal.
  - `Core::mp_fill` and `Producer<T, Multi, S>::fill` loop with a checked
    termination measure (`decreases incoming.len() - drain.cursor()`), consume
    contiguous prefixes through
    [vec_prefix.rs](../../src/queues/vec_prefix.rs) and
    [mp_batch.rs](../../src/queues/core/storage/mp_batch.rs), prove that the
    positions of the accepted input increase across batches and resizes
    (`slot_position(i) < slot_position(j)` for `i < j`), drain the entire
    input vector on normal return of an unbounded queue, and restore the exact
    unconsumed suffix with unchanged capacity on bounded refusal.
  - A bounded queue keeps the original chunk pointer and slot array.
    The [shared state](../../src/queues/sp_access/verus/multi_producer/live.rs)
    ties each accepted offer and each accepted fill item to that initial
    generation, including on later turns of the ring. The
    [session](../../src/queues/queue/role_types/multi_producer/session.rs)
    checks the generation again when the consumer takes the item.
    The ring can include padding beyond the requested capacity.
  - On a bounded refusal the sampled tail exceeds the sampled head by
    exactly twice the requested capacity. The tail observation precedes
    the head observation. Another consumer can free space before the call
    returns. A short fill records the same pair of observations after its
    accepted prefix. An empty input produces no refusal receipt.
  - For a growing queue or a bounded queue with concurrent consumption,
    the proof reserves enough credit for the whole input. A bounded caller can instead borrow the single consumer
    or hold its exclusive checkout for the entire fill. The published
    head then stays at counter position H. Every observed epoch, including
    a renewal, is at most H plus the requested capacity in counter units.
    An earlier reservation or the observer's floor gives a lower bound T
    on the tail. The producer needs credit only for the distance from T
    to that upper bound. Every successful claim spends two units per
    accepted item. Peer producers can take some of the same space first.
    A full refusal spends nothing, even after the last unit was used.
  - The [bounded client](../../tests/unit/mpmc_consumer_client.rs) holds
    the first item of a capacity-two queue through a peek. A fill accepts
    one more item, leaves the rest in order, and the next offer returns
    its item untouched. A poll and drain then deliver the two publications
    in reservation order.
- **Checked schedules and external callers.**
  - The [two-producer caller](../../tests/unit/mpmc_consumer_client.rs)
    fills a fresh growing queue from a vector of 64-bit values. One peer
    offers one more item. After acquiring both producers' publications,
    a drain takes exactly the vector with the peer's item inserted at
    its winning position. The claim order distinguishes equal values.
    An ordered handoff places the offer first or last. Without a handoff
    the position follows from the successful reservations. The vector's
    byte size leaves enough counter credit for these two calls.
  - A [second caller](../../tests/unit/mpmc_consumer_client.rs) gives
    each producer a separate vector of 64-bit values. They start with
    independent views. Each fill accepts its entire vector. Its positions
    increase and are disjoint from those of the other fill. Their combined
    length bounds every position, so the two fills cover the entire
    prefix. A reserved consumer that acquires both publications drains
    exactly that prefix. Each input appears at its own position, including
    equal values. The two vectors need no fixed order relative to each
    other.
  - [mp_live.rs](../../tests/unit/queues/core/mp_live.rs) checks generic
    `<T, S: SlotStorage<T>>` unbounded `offer`/`fill` growth with a peer
    observer, bounded refusal with suffix and capacity preservation, a paused
    older-generation winner publishing into generation `g` after peer growth,
    sole-consumer slot consumption with frozen-`LINK` generation crossing
    (`g0 -> g1`) and positive cycle-floor replenishment, and a bounded
    second-round ring wrap (`start_live_bounded`, `slots = 4`, `position = 4`)
    with positive floor slide and epoch renewal.
  - [mp_custody.rs](../../tests/unit/queues/core/mp_custody.rs) retains the
    single-generation custody, multi-entry batch, signed wrap, and serial
    resize checks.
  - The [handle callers](../../tests/unit/queue_checkout.rs) use two
    producers and a reserved consumer. On tagged slots, successive
    polls remove two equal values at distinct positions. A sole
    observer and then a pair recover exactly two counter units each.
    On compact slots a poll takes the first offer. Two fills with a
    third offer between them follow the second offer. The next drain
    delivers that second offer, both items of the first fill, the
    intervening offer and both items of the last fill. The released
    head is at position seven. Both callers check all four ordered
    pairs of producer operations.

## Status of producer and consumer obligations

| Obligation | Supplied by | State |
| --- | --- | --- |
| `producer_state` and `LiveShared` startup | `Core::start_mp` (`activation.rs`), `start_live_growing` / `start_live_bounded` (`live.rs`), `Queue::start_live_mp_*` (`session.rs`) | verified for growing and bounded construction and handle issuance |
| Window bounds (`0 < window <= 2 * (MAX_SIZE - 1)`, even) and `slots == ring_slots()` | `Config::valid_credit_window` (`core_config.rs`), `slots_are_power_of_two` (`queue_utils.rs`), `live_mp_ready` (`mp_reserve.rs`) | verified on `Core::{mp_reserve, mp_offer, mp_fill}` and `Producer<T, Multi, S>::{offer, fill}` |
| Generation ledger, active generation, and retained prior generations across loops and resizes | `LiveShared<T, S>` (`live.rs`, `live_transitions.rs`) | verified across arbitrary claims, renewals, and chunk resizes |
| Counter observations and renewal | [Counter budget](../../src/queues/sp_access/verus/multi_producer/cycle_budget.rs) and [handle callers](../../tests/unit/queue_checkout.rs) | A sole observer or a pair can recover credit. The live proof normally requires credit for the whole input. A held bounded head limits the required amount. |
| Allocation, pre-reopen successor split, LINK publication, resizer first-slot claim, and recycler `take` restoration | `Growing::mp_resize` (`mp_resize.rs`), `mp_freeze_shared` / `mp_install_shared` / `mp_finish_shared` (`live_ops.rs`) | verified end-to-end inside `Core::mp_reserve` |
| Producer results on normal return | [Reservation loop](../../src/queues/core/assembly/mp_reserve.rs) and [session](../../src/queues/queue/role_types/multi_producer/session.rs) | Positions increase within each fill. Handoffs order calls. Independent calls can interleave. Growing queues accept all input. A bounded refusal preserves the item or exact suffix and vector capacity. |
| Consumer order | [Public callers](../../tests/unit/mpmc_consumer_client.rs) and [core caller](../../tests/unit/queues/core/mp_live.rs) | Each occurrence can be removed once. A shared drain may have gaps between batches. A reserved drain with the next prefix visible delivers it in order up to its limit. The core caller also crosses a link and reuses a fixed ring. |
| `std::hint::spin_loop` changes no ghost state | trusted specification, `sp_access/verus/specifications.rs` | trusted |
