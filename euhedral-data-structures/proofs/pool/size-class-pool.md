# Size-class pool admission and slot ownership

The capacity check includes entries reserved by in-flight pushes. A push can
reserve an entry before the entry is visible to a pop. A return publishes the
slot to the allocation bitmap before restoring its capacity credit. Capacity
credits and bitmap bits are fungible. An earlier reservation can claim a
newly returned bit while the corresponding credit is still pending.

The [accounting model](../../src/pool/size_class_pool/available_slots/credits/verus/model.rs)
partitions capacity among available credits, unclaimed reservations, pending
credits, and held slots. The [count proof](../../src/pool/size_class_pool/available_slots/credits.rs)
connects acquisition and return receipts to a fresh call right and one
read-modify-write. A zero-to-zero CAS confirms exhaustion in the count's
modification order. Returning a credit consumes the pending return for the
same slot. [Class admission](../../src/pool/size_class_pool/available_slots.rs)
checks the class before taking a credit and passes the rejected value back
unchanged. A valid class without capacity returns the full receipt. Successful
admission carries both the reservation receipt and ownership of the claimed slot.

In the [bitmap word proof](../../src/pool/size_class_pool/available_slots/credits/physical_word.rs),
return publishes the previous owner's view. The bitmap remembers the latest
publication for each slot. The next claimant acquires at least that view through
the word's RMW chain and receives an exclusive, proof-only slot lease. This
handoff depends on the word and works even before the count reflects the return.
The [bit operations](../../src/pool/size_class_pool/available_slots/bits.rs)
exclude the unused tail bits from the initial bitmap.

A read-only sweep can miss a word. A fallback sweep samples each word at its
actual latest RMW point. Verus checks the visited range and the contradiction
between a stable missed sweep and the reservation's free-bit obligation.
Per-location observation receipts tie failed strong CAS results to strictly
later observations, even when a failed CAS may read a historical entry.
The three retry loops use the [audited partial-correctness exceptions](../../../docs/verus/trust-checks.md).
The progress argument uses those observations and the scheduling condition
that an executing operation takes steps. In a stable interval a word retry
cannot keep failing and a complete fallback sweep finds a free slot. Under
interference the retry evidence establishes other operations changing the
count or bitmap. Verus checks the safety contracts and the evidence used by
this argument. The argument from that evidence to lock-free progress is manual.

The class list still needs a proof that publication takes the lease from
admission and that pop and drain produce it exactly once. That proof must cover
indefinitely delayed readers and callback unwinding.
