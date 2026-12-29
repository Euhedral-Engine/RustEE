# Object pools

The [capacity check](../../src/pool/capacity.rs) returns the original
unsupported request. An admitted request rounds to the smallest fitting
power of two and reserves that many return-queue slots.

[SinglePool](../../src/pool/object.rs) has one checkout owner. A refill
transfers a prefix of published returns into its reserved local buffer.
The owner then serves that batch from the back. The return queue can
hold up to the configured capacity while the local batch holds up to
the smaller of that capacity and the maximum batch size. The checked
buffer transition accounts for the returned item and the remaining
buffered items by occurrence. Its receipt distinguishes a buffer hit from a
queue refill and records the ordered prefix moved by that refill.
[SharedPool](../../src/pool/object.rs) polls once. A miss can
observe contention or an unpublished head. Both pools return the
original item on a refused try-recycle. A factory receipt identifies the
checkout that preceded the factory decision. A hit moves the existing
occurrence. A miss calls the supplied factory and starts custody of its
result.

Dropping or consuming a pool with `close` closes its
[return gate](../../src/pool/return_gate.rs).
An operation that holds a temporary strong producer must still pass the
gate before publishing a return. The successful admission checks the
word at its compare-and-exchange. A refused admission carries the read it
made of the gate's history: the gate location and a timestamp at which the
recorded value is closed. An earlier admitted return can finish while holding
its strong producer. The checked [weak recycler](../../src/pool/recycler.rs)
reports a closed gate with that evidence, and records the producer, input
occurrence, and result of an actual offer. A missing producer rests on the
trusted weak upgrade, which says nothing when it returns none, so the absence
of a live producer is not evidenced. When the queue refuses an offer or the
recycler cannot enter the offer path, the caller keeps the original
occurrence. Checked
`close` gives the caller a witness for the gate transition. A retained
recycler with that witness refuses any new return with its original item.
Cloning a recycler preserves its producer identity, queue capacity, and gate.

## Following a return

Every accepted return has a queue identity and an unbounded reservation
position. The producer reserves the position before publishing the payload.
A later position can publish first. A consumer must start at the current
head and can remove only its published prefix. The proof receipt of a
successful offer binds the position to both the occurrence and its
value at publication. Two records created by that publication preserve
the binding. One stays with the history and one follows the item.

An observation through `locate` authenticates the publication in the
history and places the position either below the current head or at
the exact published slot in the live window. A position below the
head has already passed to a consumer. In a single-owner pool that
consumer may still hold the item in its buffer.

Each removal advances the head once and creates one permission for the
position it crossed. A refill keeps these permissions in buffer order.
Checkout transfers the permission with the occurrence. Clear records the
permissions and payloads it discarded, separating buffered items from
the batch removed by that call. Under shared checkout each successful
poll ties the item to the actual head it removed. Comparing a receipt
with a checkout or disposal for the same position proves the exact
occurrence and payload.
Returning that occurrence again uses a new position, even if its contents
have stayed the same.

The constructor supplies a fresh credential. Keeping it proves an empty
checkout. Sharing it permits overlapping writers. The caller can also
choose a sole writer, which carries the publication observations from
one call to the next. A shared pool can reserve the consumer at
construction. Its idle credential records the head between calls and
rules out a competing claimant. These two credentials make successful
returns, checkout and exhaustion provable directly. Each can be handed
off to unrestricted sharing. The usual shared calls still allow
contention, refusal and a miss. All credentials and records are erased.

The [boxed guard](../../src/pool/pooled.rs) keeps the occurrence selected
by checkout or factory creation, along with the originating queue,
capacity, gate, and reset callback. The guard keeps its own tracked
credential so automatic return can run after the caller's credential
goes out of scope. Mutable access preserves the callback, recycler, and
occurrence while the contents can change. Detaching hands the caller
custody of the same box. The return receipt carries the reset input,
output, and callback, along with the queue's reservation and publication
or refusal evidence, and any resulting disposal.
The destructor processes an occupied guard and offers the box following
a successful reset. After a reset panic it quietly drops the modified box
and resumes the reset payload when the thread was outside an existing unwind.
During an active unwind it quietly drops that payload. Disposal receipts
record the actual caught payload and any secondary payload relinquished
during cleanup. The panic disposal outcome is sealed at the catch and
contains the original payload identity and the exact secondary outcome.
Automatic return contains destructor panics when a successfully reset box
is refused. The
[automatic cleanup contract](../queues/automatic-cleanup.md) covers remaining
buffered and queued items.

## Dependencies and runtime coverage

The [bounded queue boundary](../../src/pool/queue_boundary.rs) is verified
(`// verus: proven`) against the real bounded multi-producer queue
implementation (`src/queues/verus/bounded_mp/`,
`src/queues/sp_access/native/bounded_mp.rs`,
`src/queues/chunk/bounded_mp_ops.rs`, `src/queues/core/mp_reserve.rs`,
`src/queues/core/sc_consume.rs`, and
`src/queues/queue/role_types/{mpmc_ops,spsc_drain}.rs`) and the shared
[ownership model](../../src/queues/verus/ownership.rs). The checked `offer`
boundary lives directly in `queue_boundary.rs`. The
[native recycler](../../src/pool/recycler/native.rs) retains only the standard `WeakReturn` handle wrappers (`downgrade`,
`clone_weak`, `upgrade`). The protocol starts with an empty tracked window and
a fresh right. A caller holding this right can prove a new pool uses its
factory. Obtaining a weak recycler keeps the fresh right available. Sharing
spends the fresh right and gives readers and recyclers a credential they can
duplicate. Guard construction requires this credential because automatic return
can offer an item to the queue. The objective queue ledger owns the occurrence
permissions and issues certificates for reservation, publication, removal,
observation, and empty-front observation (`LedgerEvent::ObservedEmpty`).
A reservation appends the transferred occurrence at the tail, and publication
marks that same reserved slot readable. A refusal keeps the original token and
records the head, tail, and epoch comparison. The head observation can precede
the current queue window. A read moves the token at the published head. A batch
records those transitions in order and accounts for intervening producer
reservations and publications. Every empty stop carries an `EmptyFrontRead`
witness backed by an `Acquire` load of the front slot observing `EMPTY` (which
implies `stopped.blocks_read()` whenever the consumer's view covers front
publication, and unconditionally under `QueueRead::Fresh`).

SharedPool clear attempts the actual multi-consumer lock once without blocking.
If the lock succeeds, the receipt names the consumer whose published prefix was
discarded until an empty-front observation and whose lock was released. A busy
consumer produces neither effect in that call. SinglePool clear also accounts
for the occurrences in its local buffer and preserves the queue, credential,
and capacity for later checkouts. The bounded multi-producer queue proof relies
on the per-observation
[counter-cycle limits](../queues/counter-limits.md) axiomatized in
`src/queues/sp_access/verus/counter_limits.rs` (`// verus: trusted`) and the
unwinding head-commit guard in `src/queues/core/trusted_drop.rs`
(`// verus: trusted`). No starvation-freedom or global-fullness guarantee is
claimed under concurrent mutation.

Shared checkout can open the pool's ledger namespace and the queue's
consumer claim namespace. During clear or close, releasing buffered items
or the last queue owner can run destructors that open invariants in any namespace.

The vector capacity contracts preserve the reserved local storage. An
object checkout and return need no steady allocation in that storage or
the bounded return queue. A factory, a reset callback, or a destructor
can have its own allocation effects. The native weak-handle contracts
carry the identity and temporary strong lifetime of the producer. Rust
dispatches the native destructor entries. The workspace source audit
checks their exact delegation and the pool's cleanup call sites. It also
checks that a factory runs only on a miss and that shared checkout polls
once. The audit pins the native box moves at checkout, at the raw reset
callback entry, and at destructor dispatch. The proof tracks logical
custody and the source checks preserve the native box allocation. The
[reset boundary](../../src/pool/return_drop/native.rs) supplies the native
function pointer call and the unwind state. The shared cleanup boundary
supplies the native destructor panic operations.

The [object pool tests](../../tests/object_pool.rs) cover live handle
handoff, contention, exact refusal, partial reset, and nested unwinding.
The [owner-drop regression](../../tests/unit/pool/recycler.rs) keeps one
admitted producer live while dropping the pool and verifies a subsequent
refusal for both pool kinds. The [public clients](../../tests/unit/pool/object/public_clients.rs) follow
repeated equal values through checkout and clear, transfer a reserved
consumer to ordinary sharing, and check detachment and explicit return
of buffered boxes. The [composition proofs](../../src/pool/verus/composition.rs)
check the release contracts for factory and buffered checkout, clear
followed by checkout, close and intact refusal, and the boxed guard's
return receipt. The [allocator test](../../tests/object_pool_alloc.rs)
checks steady-state reuse. Miri retains the owner-drop regression and
the existing native cases.
