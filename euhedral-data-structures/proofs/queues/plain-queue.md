# PlainQueue

The [single-owner queue](../../src/queues/plain_queue.rs) appends, moves batches, and
delivers items in FIFO order. A full queue returns a refused item unchanged.
Filling takes only the available room and leaves the remaining input in
order. A drain uses at most its limit, removes an item before handing it to
the consumer, and leaves the first item accepted by the stop predicate in
the queue. A zero limit leaves the contents untouched. The ghost trace
records the items delivered and the stop predicate's state, input, and actual
result at each invocation.

Each fixed-size ring reserves a spare slot to distinguish full from empty.
An unbounded queue links another ring when its tail ring fills. A bounded
queue admits exactly its requested capacity. A drain releases an exhausted
ring when another one follows it and retains the last ring for reuse. The
[ring proof](../../src/queues/plain_queue/ring.rs) ties the head and tail positions
to occupied slots and the FIFO sequence across wraparound.

A [verified caller](../../tests/unit/plain_queue_client.rs) fills a bounded
queue, checks its refused suffix and reuses the slot freed by a poll.
A growing queue constructed with a zero chunk size starts with two slots
including the spare. With items `3, 5, 8, 8`, a predicate that stops at
`8` receives the first three values. The consumer receives `3, 5` and the
two equal items remain queued. The bounded constructor requires a positive
capacity and room for the spare slot.

The [standard-library boundary](../../src/queues/plain_queue/std_glue.rs)
specifies linked-list endpoints and node updates, fixed slot storage, and
the prefix yielded by `Vec::drain`. Finishing an exhausted iterator restores
the source suffix in order. The verified queue chooses the prefix length,
every ring transition, and every item handed to each callback. The cleanup
routine also runs from a Rust destructor if a payload destructor unwinds.
Runtime tests in [plain_queue.rs](../../tests/plain_queue.rs) and
[plain_queue_alloc.rs](../../tests/plain_queue_alloc.rs) exercise destructor
dispatch, unwind recovery, the zero-capacity panic and steady-state
allocation bounds. Miri runs the destructor and unwind cases.

Verified PlainQueue callers can import `prepare_callbacks` with
`broadcast use`. Its lemmas establish the
sealed readiness conditions for the supplied closures. The drain driver
ties every recorded input and decision to the supplied callbacks, including
later invocations. The proof tracks callback identity and call contracts.
It makes no claim that the callback's external state stays unchanged. The invocation helpers update that history directly and the
source trust check requires one executable call in each helper. The
callback owner consumes the history to return its receipt. Its checked
source pin covers the executable guarantee that the original closures
stay with their history through finalization. Both unconditional drains
prove that the supplied consumer received exactly the removed
FIFO prefix. A zero limit requires no callable callback and produces an
empty history. The rounded
unbounded ring size and the bounded queue's single ring remain stable
across mutations.
