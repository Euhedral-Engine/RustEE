# Dead letters

A successful [send](../../src/ingest/dead_letter/dispatch.rs) requires a
live frame and an accepted wrapper. A refusal returns the original frame,
assuming the sink returns a rejected wrapper intact and recovery inverts
wrapping. Execution empties the letter and hands the original frame and
reason to the handler on a positive liveness check. Giving up a frame passes
it to disposal unless a live send succeeds.

## Cleanup and handling

The [cleanup proof](../../src/ingest/verus/dead_letter.rs) follows
a live send to a counted offer. Acceptance gives a publication receipt
for the wrapped frame on the selected session. Refusal returns the
same wrapper. Recovery must invert wrapping so disposal gets the
original frame.

For a nonempty letter, the payload liveness callback uses the
[frame switch](../frames/ownership.md) observation. On normal return
the letter is empty. A positive observation hands the original frame
and reason to the handler. Native allocation, type recovery, header
selection and delivery of a particular wrapper remain outside the proof.
