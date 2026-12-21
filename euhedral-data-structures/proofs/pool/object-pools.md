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
buffered items. [SharedPool](../../src/pool/object.rs) polls once. A miss can
observe contention or an unpublished head. Both pools return the
original item on a refused try-recycle.

Dropping or consuming a pool with `close` closes its
[return gate](../../src/pool/return_gate.rs).
An operation that holds a temporary strong producer must still pass the
gate before publishing a return. The successful admission checks the
word at its compare-and-exchange. Closure permanently rejects later
admission. An earlier admitted return can finish while holding its
strong producer. The checked [weak recycler](../../src/pool/recycler.rs)
distinguishes absence of a live producer, a closed gate, and the actual
offer result. The offer receipt records the exact producer, input, and result.
Checked `close` gives the caller a witness for the gate transition. A retained
recycler with that witness refuses any new return with its original item.
Cloning a recycler preserves its producer identity, queue capacity, and gate.

The [boxed guard](../../src/pool/pooled.rs) detaches its box or consumes it
for reset and possible return. Its destructor processes only an occupied
guard. The checked return path offers the box following a successful
reset. After a reset panic it quietly drops the modified box, and resumes
the reset payload when the thread was outside an existing unwind.
During an active unwind it quietly drops that payload. Automatic return also
contains destructor panics when a successfully reset box is refused. The
[automatic cleanup contract](../queues/automatic-cleanup.md) covers remaining
buffered and queued items.

## Dependencies and runtime coverage

The [bounded queue contracts](../../src/pool/queue_boundary.rs) and the
[offer contract](../../src/pool/recycler/native.rs) are trusted pending
the concurrent queue proofs. They supply the matched roles and usable
capacity, call identity, bounded refill, and native outcomes. Proof of
per-occurrence transfer, reservation and publication, and the published
prefix seen by clear still depends on the concurrent queue ownership
model.

SharedPool clear records the consumer claim it actually attempts. If the
claim succeeds, the receipt names the consumer whose published items were
discarded and whose claim was released. A busy consumer produces neither
effect in that call.

The vector capacity contracts preserve the reserved local storage. An
object checkout and return need no steady allocation in that storage or
the bounded return queue. A factory, a reset callback, or a destructor
can have its own allocation effects. The native weak-handle contracts
carry the identity and temporary strong lifetime of the producer. Rust
dispatches the native destructor entries. The workspace source audit
checks their exact delegation and the pool's cleanup call sites. The
[reset boundary](../../src/pool/return_drop/native.rs) supplies the native
function pointer call and the unwind state. The shared cleanup boundary
supplies the native destructor panic operations.

The [object pool tests](../../tests/object_pool.rs) cover live handle
handoff, contention, exact refusal, partial reset, and nested unwinding.
The [owner-drop regression](../../tests/unit/pool/recycler.rs) keeps one
admitted producer live while dropping the pool and verifies a subsequent
refusal for both pool kinds. The [allocator test](../../tests/object_pool_alloc.rs)
checks steady-state reuse. Miri retains the owner-drop regression and
the existing native cases.
