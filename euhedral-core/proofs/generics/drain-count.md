# Admission and drain

The [counter](../../src/generics/drain_count/state.rs) packs a closed bit and
a count in one word. The Acquire load and AcqRel compare-exchange loop
return the previous word on success. A failed attempt acquires its actual
sample and retries from that value, including on spurious failure. Progress
under contention is outside the proof.

An admission adds one without changing the closed bit or exceeding capacity.
Top-level admission requires an open counter. A follow-up may also enter a
closed counter with live units. Retirement requires a live unit and subtracts
one without changing the closed bit. Refusal reports a sample that failed
the operation's guard. It does not write the word.

Close uses AcqRel fetch-or and preserves the count. It wins the drain only
from zero. Retirement wins only from a closed count of one. The invariant
holds one tracked permission until the first transition to closed and empty.
No update leaves that state.

## Ordering

Verus clients use `generic_ordering::drain`. The proof versions of
`State::change`, `State::read` and `State::close` take a thread view.
A `Decision` distinguishes a refused sample from a successful `Change`.
The change records both histories, the actual read and write, the pre-update
view and the memory orders. The second result carries the drain permission
only for the winner.

The [history](../../src/generics/drain_count/verus/history.rs) has no gaps
between modifications. Each update reads its predecessor and forwards the
predecessor's message. Given a stamped message in the prior history,
`acquires` proves that the updating thread sees it. A caller must establish
which retirements belong to its work and provide the history membership.
The [native adapter](../../src/generics/drain_count.rs) selects the operation
and maps the previous word to the public return value.
