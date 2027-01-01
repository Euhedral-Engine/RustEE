# Dead letters

A successful [send](../../src/ingest/dead_letter/dispatch.rs) requires a
live frame and an accepted wrapper. A refusal returns the original frame,
assuming the sink returns a rejected wrapper intact and recovery inverts
wrapping. Execution empties the letter and hands the original frame and
reason to the handler on a positive liveness check. Giving up a frame passes
it to disposal unless a live send succeeds.

## Cleanup and execution

The [cleanup proof](../../src/ingest/verus/dead_letter.rs) connects
the send inside disposal to a counted queue offer. Acceptance gives
a publication receipt for the wrapped frame. The queue returns the
same wrapper on refusal. The proof requires that recovery from that
wrapper returns the frame it contains.

For a wrapper delivered to a default executor, a negative wrapper
liveness check selects normal finalization with the letter intact.
An executed wrapper is empty before recycling. The payload's own
liveness check determines whether the handler gets the original frame
and reason. The wrapper and payload checks are independent. Native
allocation, type recovery and delivery of a particular accepted wrapper
to a worker remain outside the proof.
