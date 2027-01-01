# Key ownership and pacing

## Recommendation for polling

Let the polling key be the sole writer of its pacing state. The proof
does not establish which callers update that state.

## Ownership

The [key home](../../src/generics/key_slot/home.rs) owns a pointer word.
A nonzero pointer carries the initialized permission for that exact pointer,
including its provenance. A null word carries none. The invariant keeps the
permission behind its publication view. The constructor returns the view a
caller must cover when sharing the slot. `retain_access` preserves that
precondition as the view grows.

An Acquire swap removes the key and writes null. An AcqRel swap installs an
incoming key and returns any displaced key. A replacement compares against
null with a strong AcqRel compare-exchange. On Relaxed failure the caller
retains its own key and gains no access to the observed occupant. On
success the slot takes the incoming permission. The history has no gaps
between modifications, so a successful update removes only the latest
occupant. Exclusive teardown consumes the history authority, recovers the
last occupant and leaves the proof handle detached.

Verus clients use `generic_ordering::key`. `Home` takes a tracked
`PointsTo` for each incoming key. An `Exchange` records the prior and
updated histories, update details and transferred permission. The
[pointer bridge](../../../euhedral-weak-memory/PROOFS.md) compares
addresses and returns the actual pointer read.

The [native adapter](../../src/generics/key_slot.rs) owns the conversion
between a typed frame and its raw head, disarming a refused replacement,
destructor calls and the debug assertion after dropping a displaced key.
The caller must provide a valid allocation and exclusive access to the
whole frame. The proof covers custody of its head. It does not establish
the allocation layout, the behavior of a disarm callback or the absence
of separately created keys.

## Pacing

The [pacing operations](../../src/generics/key_slot/pacing.rs) check positive
ordered windows, compare event counts and select the shifted window or its
cap. Only an uncapped window advances the step. Converting nanoseconds and
adding the wait and one-based origin saturate at the largest representable
timestamp. Zero leaves polling immediately eligible.

Verus clients use `generic_ordering::pacing`. `Pacing::new` supplies three
independent histories. Pass the history of each accessed word and the
current thread view to the checked operation. The `Backoff` receipt records
the sampled step, optional increment and deadline write. A `Reset` records
whether the current samples required both fields to be cleared.
All accesses are Relaxed. Each observation describes a sample, with no
freshness or simultaneous snapshot guarantee.

Clock reads, conversion from durations to input nanoseconds, default
bounds, and the decision to reset on a fresh event remain native. The
proof covers the encoded arithmetic and atomic operations. It gives no
elapsed-time, scheduling or event-counter wrap guarantee.
