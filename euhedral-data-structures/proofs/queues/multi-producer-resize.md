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
the staged successor and its current head cursor in that case. A single
Acquire of LINK authorizes the move. The [traversal check](../../tests/unit/queues/chunk/multi_producer_head/traversal.rs)
uses the matched LINK Acquire to follow the exact successor, clears both
predecessor words, and calls the same
[head update](../../src/queues/core/storage/boundary.rs) as the queue.
That update stores the new head pointer and then releases the boundary
head. The [entry operation](../../src/queues/core/storage/boundary.rs)
uses the matching boundary and successor allocation. It reads the
marker and leaves a marker that is already set unchanged. A single
producer needs the consumer's entry Release to renew credit in that
successor. It can [grow again](single-producer-credit.md) before entry.
In the [checked entry schedule](../../tests/unit/queues/chunk/growing_boundary.rs)
the consumer returns the predecessor before the producer updates its
chunk cursor. The [old-slot check](../../tests/unit/queues/chunk/multi_producer_head/pre_crossing.rs)
shows why a current-generation EMPTY or LINK at the frozen boundary
prevents a FULL observation from advancing past it. A head publication
after taking an earlier item preserves the bound. The full queue still
needs to retain these rights and the boundary evidence across consumer
changes. The [head observer](../../tests/unit/queues/chunk/multi_producer_head.rs)
uses the native head Acquire to recover the corresponding install view.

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
  The [head cover](../../src/queues/sp_access/verus/multi_producer/head_cover.rs)
  maintains `head_covered`: the message view of every head write contains the
  view of an unfrozen tail write whose logical position is at least the head's.
  This justifies both delayed renewal distance (`renewal_distance`) and
  fit below later installs (`renewal_fits_from_head`), as well as the three
  `head_append_keeps` cases: unchanged head position, advancing after a `FULL`
  slot observation, and crossing a frozen boundary `LINK` via the unfrozen
  tail write `t_unfrozen` recorded in
  [boundary.rs](../../src/queues/core/storage/boundary.rs) and
  [growing_handoff.rs](../../src/queues/core/assembly/growing_handoff.rs).
  `QueueWord::mp_publish_head_shared` (`live_ops.rs`) executes the checked
  Release head store directly against `LiveShared<T, S>`. Sole-consumer slot
  consumption and frozen-`LINK` generation crossing run through
  [chunk/slot_link/mp_consume.rs](../../src/queues/chunk/slot_link/mp_consume.rs),
  [core/assembly/mp_consume.rs](../../src/queues/core/assembly/mp_consume.rs),
  and crate-internal `Consumer::mp_consume_and_publish_head`
  (`multi_producer.rs`), advancing `head_pos > 0` and retiring consumed slots
  without external producer `TailRead` scaffolding. In parallel, the stationary
  bounded multi-producer proof (`src/queues/verus/bounded_mp/`,
  `src/queues/core/{mp_reserve,sc_consume}.rs`,
  `src/queues/queue/role_types/{mpmc_ops,spsc_drain}.rs`, discharging
  `src/pool/queue_boundary.rs`) closes the pool-facing bounded multi-producer
  consumer and producer bridge under the per-observation bounds in the
  [trusted wrappers](../../src/queues/sp_access/native/counter_limits.rs).
  Public operations use the
  live protocol to follow LINK and retire the old generation. The
  [consumer proof](concurrent-consumers.md) distinguishes a busy consumer,
  an observed vacancy, and a publication at the current position. Returning
  the old chunk for [reuse](chunk-reuse.md) remains best effort.
- **Renewable sliding-floor cycle budget and crate-root session lifecycle.** The
  [cycle budget machine](../../src/queues/sp_access/verus/multi_producer/cycle_budget.rs)
  is a proven `tokenized_state_machine!` with no `axiom fn`s and no lifetime
  operation cap. It maintains a sliding logical floor below the tail and below
  every active observer's recorded head floor, granting reusable
  `CountToken` budget (`CycleBudgetTok`) whenever active observers advance
  (`advance_observer_with_head`) and the floor slides forward
  (`slide_cycle_floor_sole`, `slide_cycle_floor_pair`). Through the crate-root
  session types (`MpLiveSession`, `MpCycleBudget`, `MpCycleObserver`,
  `MpObserverShare`, `MpHeadObservation`, `MpConsumerHead`), external callers
  can sample heads (`observe_head_from_consumer`, `Producer::mp_observe_head`),
  advance observers, slide the floor with sole or pair quorum to mint positive
  replenished budget (`MpCycleBudget::join` / `join_for`), enter peers at any
  floor `>= 0` (`enter_peer_observer`, `enter_peer_observer_at_head`), and
  retire/reclaim peer observer shares (`leave_observer`,
  `reclaim_observer_share`) with zero runtime overhead.
- **Authenticated publication log and cross-call FIFO ordering.** `LiveShared<T, S>`
  maintains an append-only authenticated publication log (`PubLog<T>`) mapping
  each published logical slot position to `(pos, gen, mark_id, item, pub_view)`
  alongside linear per-position uniqueness tokens (`pub_slots`
  `UniqueElementToken`) and call-start tail lower bounds (`StartBound`) minted
  at each winning `commit_claim` / `commit_freeze`. `MpOfferReceipt` and
  `MpFillReceipt` carry these authenticated proofs without exposing internal
  `Published` custody and without adding call-site arguments to
  `Producer::{offer, fill}`. `MpLiveSession` exposes cross-call FIFO ordering
  (`fifo_order_offer_offer`, `fifo_order_offer_fill`, `fifo_order_fill_offer`,
  `fifo_order_fill_fill`), concurrent position distinctness
  (`distinct_offer_positions`), per-position payload agreement
  (`published_item_unique`), and budget/backlog upper bounds
  (`offer_position_budget_bound`).
- **Chunk retention and pre-reopen resize split.** `LiveShared<T, S>` retains
  every prior generation in its generation map (`generations`) alongside the
  [generation ledger](../../src/queues/sp_access/verus/multi_producer/custody.rs),
  and enforces `tail_is_frozen <==> take.is_none()`. In
  [mp_resize.rs](../../src/queues/core/assembly/mp_resize.rs),
  `Growing::mp_resize` allocates the successor chunk, stages its pointer,
  installs the new epoch, publishes `LINK`, splits the new generation's
  `LiveSlots` from `VacantChunk` BEFORE `mp_finish_shared`, claims the
  resizer's own one-item `LiveBatch` at the successor's first slot, restores
  recycler `take` custody, and deposits `FrozenLinkHandoff` and
  `ViewAt<ConsumerGenStart>` in the shared invariant for the consumer.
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
    [mp_batch.rs](../../src/queues/core/storage/mp_batch.rs), prove strict
    global FIFO ordering across batches and resizes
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
  - With concurrent consumers, the proof reserves enough credit for the
    whole input. A bounded caller can instead borrow the single consumer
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
  - [queue_checkout.rs](../../tests/unit/queue_checkout.rs) imports only the
    crate-root `crate::queues::*` surface and verifies `offer`, `fill`,
    cross-call FIFO ordering (`offer->offer`, `offer->fill`, `fill->offer`,
    `fill->fill`), concurrent position distinctness, payload uniqueness,
    positive budget replenishment via sole and pair quorum, post-slide peer
    observer entry, and observer share reclamation on both `MpmcQueue<u64>`
    and `PointerMpmcQueue<T>`.

## Status of producer and consumer obligations

| Obligation | Supplied by | State |
| --- | --- | --- |
| `producer_state` and `LiveShared` startup | `Core::start_mp` (`activation.rs`), `start_live_growing` / `start_live_bounded` (`live.rs`), `Queue::start_live_mp_*` (`session.rs`) | verified for growing and bounded construction and handle issuance |
| Window bounds (`0 < window <= 2 * (MAX_SIZE - 1)`, even) and `slots == ring_slots()` | `Config::valid_credit_window` (`core_config.rs`), `slots_are_power_of_two` (`queue_utils.rs`), `live_mp_ready` (`mp_reserve.rs`) | verified on `Core::{mp_reserve, mp_offer, mp_fill}` and `Producer<T, Multi, S>::{offer, fill}` |
| Generation ledger, active generation, and retained prior generations across loops and resizes | `LiveShared<T, S>` (`live.rs`, `live_transitions.rs`) | verified across arbitrary claims, renewals, and chunk resizes |
| Per-observation no-wrap bounds and positive replenishment across sole/pair quorum | Renewable sliding-floor `cycle_budget.rs`, `MpCycleObserver`, `MpCycleBudget::{join, join_for}`, `slide_cycle_floor_{sole,pair}` | verified across unbounded and bounded loops, including post-slide peer entry and share reclamation |
| Allocation, pre-reopen successor split, LINK publication, resizer first-slot claim, and recycler `take` restoration | `Growing::mp_resize` (`mp_resize.rs`), `mp_freeze_shared` / `mp_install_shared` / `mp_finish_shared` (`live_ops.rs`) | verified end-to-end inside `Core::mp_reserve` |
| Exact within-call and cross-call FIFO ordering, concurrent position distinctness, payload uniqueness, unbounded acceptance, bounded `Err(item)` and suffix/capacity preservation | `Core::{mp_offer, mp_fill}` (`mp_reserve.rs`), `Producer<T, Multi, S>::{offer, fill}` (`multi_producer.rs`), `PubLog` / `StartBound` (`live.rs`, `session.rs`) | verified for both `TaggedSlot<T>` and `PointerSlot<T>`, including external crate-root callers (`queue_checkout.rs`) |
| `head_append_keeps`, `mp_publish_head_shared`, sole-consumer slot consumption, frozen-`LINK` crossing, and second-round bounded ring wrap | `head_cover.rs`, `live_ops.rs`, `chunk/slot_link/mp_consume.rs`, `core/assembly/mp_consume.rs`, `Consumer::mp_consume_and_publish_head` | verified in `mp_live.rs` and `queue_checkout.rs`. [Public consumer clients](../../tests/unit/mpmc_consumer_client.rs) also check reads and ordered drains across LINK |
| `std::hint::spin_loop` changes no ghost state | trusted specification, `sp_access/verus/specifications.rs` | trusted |
