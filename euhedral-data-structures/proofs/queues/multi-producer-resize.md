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
[native reservation loop](../../src/queues/core.rs) shared by `offer`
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

## Remaining caller obligations

The queue-level proof still needs to establish these properties.

- **Coherence across words.** The observed epoch and head must justify credit
  at the sampled tail. The caller needs to retain the checked head
  boundary across the relevant installs and consumer handoffs.
  A resize installs credit at or above prior epoch
  positions and must see the preceding install. CAS writes are consecutive
  after that install, so the next install follows the whole suffix, including
  renewals outside the resizer's view.
  The [coherence lemmas](../../src/queues/sp_access/verus/multi_producer/coherence.rs)
  state the two facts the credit check needs. Every unfrozen tail write names
  an epoch write that authorized it, and a producer that acquires that tail
  write and then loads the epoch reads that epoch write or a later one, so its
  position is at least the tail's. Every epoch write sits at most one window
  above the latest tail write, so for the latest tail write the epoch lies
  within one window above it. The upper bound is the head floor and holds
  because a renewal is a sampled head plus the window, and the head never
  passes the tail. Each native tail and epoch write has a lemma that keeps
  these facts.
  The [head cover](../../src/queues/sp_access/verus/multi_producer/head_cover.rs)
  states the head-not-past-tail fact: the message view of every head write
  contains the view of an unfrozen tail write whose logical position is at least the
  head's (`head_covered`). With it, the epoch write that reads the
  renewal's `current` has a position at or above the sampled head, and the
  distance is within one period under the same no-wrap form, stated on the
  view floor of the head (`head_no_wrap`). That is the forall the renewal
  requires. The renewal is a delayed write into a free place, so it can land
  below an install that its renewer never saw. Two facts cover it, and neither
  needs the renewer to have seen the latest install.
  The head write is covered by an unfrozen tail write, and the renewer
  loaded the head, so its view contains that tail write's view. That tail
  write has seen the epoch write that authorized it, so the epoch write the
  renewer renews is at or above it, hence at or above the sampled head
  (`renewal_distance`).
  For the fit above later epoch writes (`renewal_fits_from_head`), take the
  first install above the free place. Every install has a frozen tail write
  one above the logical tail it follows (`F + 1`, with `F` the install position
  minus the window), and every tail write above that has seen the install
  (`installs_seen`, a conjunct of `coherent`). The first epoch write is seen
  by every tail write. If the sampled head is at or below `F`, the renewal
  position is at or below the install position. Otherwise the covering tail
  write is above `F`, so the renewer's view has seen the install, which
  contradicts its write landing below it.
  The latest install is tracked beside the ones that follow a gap, so a claim or
  freeze that acquires an unfrozen latest tail write has seen it
  (`tip_sees_install`), which is what the resize needs of its freezer. A claim
  or freeze takes over the view of the write it read, the install is a Release
  store by the thread that holds the frozen tail, and the finishing Release
  `fetch_add` publishes that view. The first state is built from the
  construction (`producer_state_start`): the three words are created in the
  order epoch, tail, head, each from the view of the one before it, so the
  initial tail write's view has seen the initial epoch write
  (`coherent_initial`) and the initial head write's view has seen the tail
  write (`head_covered_initial`). The creating view, which the first loop
  iteration starts from, has seen all three writes, which gives the three
  no-wrap premises; the window is below one ticket period because the
  configuration bounds it by twice the largest queue size.
  OPEN for growing queues, CLOSED for stationary bounded multi-producer queues:
  when the consumer publishes a head, its storing view contains the view of an
  unfrozen tail write whose logical position is at least the new head (the
  premise of `head_append_keeps`: the head store's message view contains
  `tail.hist().thread_view(covering)`). The stationary bounded multi-producer
  proof (`src/queues/verus/bounded_mp/`, `src/queues/core/{mp_reserve,sc_consume}.rs`,
  `src/queues/queue/role_types/{mpmc_ops,spsc_drain}.rs`, discharging
  `src/pool/queue_boundary.rs`) discharges this consumer head-cover obligation,
  coherence across tail/epoch/head, slot lifecycle, and `queue_ledger` ownership
  end-to-end under the four per-observation axioms in
  `src/queues/sp_access/verus/counter_limits.rs`. Growing-queue consumer proof
  and resize loop discharge remain open for subsequent milestones.
  The renewed epoch is above the tail position the renewer read and at most a
  window above it (`renewal_above_tail`), which is the credit bound the claim
  needs.
  The no-wrap premise is stated on the view floor, in the form the histories
  already use: a stamp the view can still load is within one ticket period of
  the latest write (`before_recurrence`). A successful claim cannot supply it,
  because success only shows the sampled write is the latest, which holds
  after a full wrap as well. The loop carries it as an invariant over the
  view. A load keeps it, a later view keeps it while the history is
  unchanged, and a view that sees the latest write has it.
  A renewal can write the epoch again with the same value and the same logical
  position while the tail is frozen, so a value does not fix a stamp. Within
  the no-wrap bound it does fix the logical position, which is what the renewal
  requires of the head distance. Tail positions of unfrozen writes and all
  epoch positions are even, which the claim needs; the history states this as
  part of its coherence.
- **Chunk and slot custody.** The [generation ledger](../../src/queues/sp_access/verus/multi_producer/custody.rs)
  maps each tail write to its generation's chunk write. Given a successful
  claim on the latest unfrozen tail, the relaxed pointer read names that
  generation and its initialization is visible. A resize sample names the
  slot at the frozen ticket and that chunk's successor cell. While a new
  pointer is staged, the tail is frozen. The reopening Release update
  carries the new chunk's initialization and floor to the next generation.
  The ledger keeps only historical identities.
- **Competing claims.** A source check connects the offer and fill loop to
  [sampling and claiming](../../src/queues/core/storage/mp_sample.rs).
  Verus checks those operations within the first pass through a chunk
  while the generation and credit limit stay fixed. Each producer
  acquires the tail and epoch and reads the chunk pointer with Relaxed
  ordering. Each load opens the invariant separately. A
  [receipt](../../src/queues/sp_access/verus/multi_producer/observations.rs)
  ties the tail stamp and logical position to this queue even if another
  producer wins before the next load. With credit remaining, the producer
  selects one item or a prefix within the observed limit. The
  [strong CAS](../../src/queues/sp_access/native/shared_claim.rs) grants
  [all positions](../../src/queues/sp_access/verus/multi_producer/shared.rs)
  in that interval in one atomic step. Each position has its own slot
  ticket, vacant cell and [allocation share](../../src/queues/verus/growing_physical/shares.rs).
  The native result retains the sampled pointer, start and exact count.
  A failed attempt leaves the rights unchanged and returns no grant.
- **Publishing a winning ticket.** Within that window, the
  [offer success branch](../../src/queues/core/storage/mp_publish.rs)
  consumes the one-item grant and the
  [batch success branch](../../src/queues/core/storage/mp_batch.rs)
  consumes a multi-item grant through
  [prefix consumption](../../src/queues/vec_prefix.rs).
  Each step checks the original tail word, allocation, generation and full
  signed ticket (including wrapping arithmetic across `i64::MAX`) before
  selecting the ring index.
  The [tagged and compact writes](../../src/queues/chunk/slot_link/returned.rs)
  keep each slot's share through the Release and return it to the shared
  ledger in the same atomic step. The receipts identify the winner,
  generation, grant offset, slot position, mark and exact input occurrence at
  publication, excluding unconsumed suffix positions. The consumer may already
  have removed an item by the time the producer returns.
  `VecPrefixDrain::take_batch` threads the erased grant and receipt state
  across the callback so consecutive reservations compose on the same drain
  and closing restores the exact unconsumed suffix without reallocating.
  Source checks cover `mp_fill`, `mp_publish_batch`, `publish_next` and
  `take_batch` on the native path.
- **A paused winner and multi-entry batches.**
  The [checked MP schedules](../../tests/unit/queues/core/mp_custody.rs)
  call `MpmcQueue::new(2)` and `MpmcQueue::new(4)`, then `producer()`,
  `clone()` and `consumer()`. All three handles share the original core.
  The consumer handle establishes that identity only. The receive step uses
  slot permissions from startup. The public consumer operation remains open.
  [Construction](../../src/queues/queue/construction.rs) passes the original
  permissions through Arc adoption, including the recycler for the selected
  producer role. On the producer's core,
  [startup](../../src/queues/core/assembly/activation.rs)
  consumes the initial counters and chunk cursors once. It returns
  the generation ledger, original allocation, cursors and consumer
  head. The caller retains the slot, entry and recycler permissions.
  With no exclusive observation, a tagged winner uses the original
  one-item grant (through either `mp_publish_offer` or `mp_publish_batch`)
  after the clone tries the stale ticket. The two producers cannot both win
  it. The caller checks the returned receipts and the original mark and value
  without taking the shared invariant apart.
  In the four-slot schedule with a cursor-only observer, the winner reserves
  multiple slots in one claim (or composes two consecutive reservations on
  the same `VecPrefixDrain`), rejects the clone's stale ticket, publishes
  each offset into its distinct occurrence (distinguishing equal values), and
  restores the exact unconsumed suffix with its original capacity. A generic
  `SlotStorage` check covers multi-entry publication across signed `i64`
  ticket wrap for both tagged and compact storage.
  To force the initial success in the separate serial resize case, the
  caller keeps an optional witness of the exact invariant contents.
  Either a single request or a fill can win the available slot. After
  the clone loses, a fresh sample in the winner's view sees the new
  tail at the credit limit. The caller then takes the invariant apart
  and freezes the sampled tail. The producer pointer changes while the first
  claimant still holds its slot. The winning ticket and the same share
  authorize a raw borrow before and after that change. The winner
  publishes through the original slot. On observing FULL the reader
  recovers that share and identifies the original mark, cell and value.
  These schedules cover a fixed generation and credit window; epoch renewal,
  chunk change during fill, the public reservation loop, LINK publication,
  reopening and [retirement](chunk-reuse.md) remain open.

## Premises of the reservation loop

The [checked steps](../../src/queues/sp_access/native/steps.rs) cover
loads, a claim, renewal, refusal, freeze, installation and reopening
under their individual preconditions. Renewal checks that the tail
sample belongs to the actual tail history. Installation preserves the
head identity from the resize claim. The [resize body](../../src/queues/core/assembly/mp_resize.rs)
composes [allocation](../../src/queues/core/assembly/chunk_allocation.rs),
pointer staging, epoch installation, [LINK](../../src/queues/core/assembly/chunk_link.rs)
and reopening. The successor lease moves into staged custody. The
resizer authenticates its own store with the shared LINK invariant.
The reopening Release carries that store's message, independent of
whether the consumer has acquired LINK.

The [reservation loop](../../src/queues/core.rs) still needs to supply
the active window and resize inputs. Retry control, renewal, slot
reuse and the successor's first grant still need to carry the shared
state through the loop. Staging currently transfers
the whole successor lease. Concurrent producer access needs the slot
shares before the consumer follows LINK. The loop must connect each
successful reservation to the matching publication and reader.
Public unbounded offer success on normal return and FIFO by reservation
across chunks remain open. No termination or global fullness premise
is needed for those guarantees.

An uncommitted trial used stand-ins for
allocation and LINK and assumed two counter bounds. It provides no
verification of the native loop.

| Premise | Supplied by | State |
| --- | --- | --- |
| `producer_state` at the first iteration | `Core::start_mp` applies `producer_state_start` to the original `new_tickets` results | checked through public construction and handle issuance in the tagged schedule. Transfer to the reservation loop remains open |
| Window is even, positive and at most `2 * (MAX_SIZE - 1)` | `Config::valid_credit_window` (`queues/core_config.rs`), stated by the loop as an invariant | open at the caller of `mp_reserve` |
| `0 < slots()` and `ledger.slots() == ring_slots()` | `slots_are_power_of_two` (`queues/queue_utils.rs`) and the construction of the ledger | open at the caller of `mp_reserve` |
| Ledger valid for the tail and chunk words, base view contained in the loop view, nothing staged | `Core::start_mp` | checked at startup. Preserving the state through the loop remains open |
| Words located at the `Core` counters (`tail_counter`, `epoch_counter`, `head_counter`, `tail_chunk_loc`) | `Core::start_mp` | checked for the initial histories and generation |
| `wanted` positive and even, equal to `INCREMENT` for one consumer | callers of `mp_reserve` (`core.rs`) | open |
| Resize head distance: frozen tail plus window minus the observed head is below one period (`counter-limits.md`, "Observed head distance at a resize") | no function: `head_no_wrap` bounds the head against the epoch tip, and the resize installs above it, so it needs a whole-queue bound on tail minus head | open, assumed in the trial |
| Bounded refusal: observed head minus observed tail is below one period minus the window (`counter-limits.md`, "Bounded refusal") | no function: the check needs the same whole-queue bound | open, assumed in the trial; premise of `mp_refuse_full` |
| A head store's message view contains the view of an unfrozen tail write at or above the new head (`head_append_keeps`) | consumer head publication, growing-slots work | open |
| `allocate_chunk` returns a chunk bound to a fresh lease with `slot_values().len() == slots()` and an initialization view the loop view contains | `core/assembly/chunk_allocation.rs` | verified for `Growing::allocate_chunk` under its recycler and view preconditions |
| The recycler matches the queue and the producer holds the take right and its view, with no single-producer tickets | the frozen resizer | required on entry to resize and checked at allocation |
| The installed resize claim records the LINK store for the staged successor before the tail reopens | `Growing::link` publishes the tag and returns the writer's receipt | verified in the resize body. The caller must supply the shared tag, vacant boundary slot, predecessor lease and successor word |
| Distinct slots within one grant, and a claim in the new generation | the schedule of the consumer and the epoch renewal | open in the reservation loop |
| `std::hint::spin_loop` changes no ghost state | trusted specification, `sp_access/verus/specifications.rs` | trusted |
