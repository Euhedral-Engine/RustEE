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
marker and leaves a marker that is already set unchanged. A growing
single producer instead waits for the consumer's entry Release. The
[single-producer schedule](../../tests/unit/queues/chunk/growing_boundary.rs)
follows that path and returns the predecessor before the producer
updates its chunk cursor. The [old-slot check](../../tests/unit/queues/chunk/multi_producer_head/pre_crossing.rs)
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
  OPEN, consumer side: when the consumer publishes a head, its storing view
  contains the view of an unfrozen tail write whose logical position is at least the new
  head (the premise of `head_append_keeps`: the head store's message view
  contains `tail.hist().thread_view(covering)`). The consumer proof has not
  discharged it yet.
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
  ties the sampled generation to the live chunk. It names, for every tail
  write, the chunk write that generation owns, and keeps one custody
  lease per chunk write. A reservation that wins its CAS at a tail write
  that is the latest and unfrozen reads exactly that generation's chunk
  through its relaxed chunk read, and the chunk is initialized in the
  reader's view. A resizer's chunk write while the tail is frozen lies
  above every earlier chunk write. A sampler that read before another
  producer moved the tail cannot win. The [schedule](../../tests/unit/queues/core/mp_custody.rs)
  runs the winning path through the native claim and the raw chunk borrow,
  and the freeze and chunk write through the native freeze and chunk
  store. It is a single-thread schedule with fixed counters: it shows the
  premises can be met together, not that the shipped loop meets them.
  The resize sample is built from the ledger. Its LINK slot is the slot of
  the sampled generation's chunk at the frozen ticket, and its successor
  cell is that chunk's own. While a chunk write is staged the tail's
  current write is frozen, so no peer's open update applies. The reopening
  Release update turns the staged chunk write into the next generation's
  chunk and carries its initialization and floor in the tail write's
  message. Still open: the distinctness of the reserved slots within one
  grant, LINK custody from the real link call, and a claim in the new
  generation, which needs an epoch renewal.

## Premises of the reservation loop

A trial loop built from the native steps (`native/steps.rs`: claim, load,
renew, freeze, install, finish, and the bounded refusal) verifies with no
assumption other than the rows marked open below. The trial replaces the
chunk allocation and the link call by stand-ins that state only the facts
the loop uses, and takes the two counter premises as assumptions. It is not
committed. The shipped functions are `Core::mp_reserve`, `mp_resize` and
`link` in `src/queues/core.rs`, which are not changed yet.

| Premise | Supplied by | State |
| --- | --- | --- |
| Producer state of the first iteration | `producer_state_start`, from `new_tickets` (`sp_access/native.rs`) | proven |
| Window is even and at most `2 * (MAX_SIZE - 1)` | `valid_credit_window` (configuration) | proven at construction |
| `0 < slots()` | construction and `slots_are_power_of_two` (`queues/queue_utils.rs`); the loop carries it as `ledger.slots()` | open at the caller of `mp_reserve` |
| Tail, epoch and head stay within one ticket period of the latest write | counter limits, `proofs/queues/counter-limits.md` | proven in the crate's no-wrap form |
| Resize head distance: logical tail plus window minus the observed head is below one period | `counter-limits.md`, "Observed head distance at a resize" | open: a premise of the resize, taken by `install_won` |
| Bounded refusal: head minus tail is below one period minus the window | `counter-limits.md`, bounded refusal | open: a premise of `mp_refuse_full` |
| A head store's message view contains the view of an unfrozen tail write at or above the new head (`head_append_keeps`) | the consumer publication, growing-slots work | open |
| `allocate_chunk` returns a chunk bound to a lease, with `slot_values().len() == slots()` and a view that contains `initialized_at()` | `core/assembly/chunk_allocation.rs`, live-vacancy work | open until that branch merges |
| `allocate_chunk` requires: ring, `take`, no tickets when `CONSUMER_ENTERED`, `mp`, `start` | the caller of `mp_reserve` | open |
| `S::link` leaves the new chunk bound to the same lease | live-vacancy work | open until that branch merges |
| Ledger valid with the tail and chunk words, and the base view contained in the loop view | the caller of `mp_reserve` | open |
| `spin_loop` has no effect on the ghost state | trusted specification, `sp_access/verus/specifications.rs` | trusted |
