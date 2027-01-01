# Dead letters

A successful [send](../../src/ingest/dead_letter/dispatch.rs) requires a
live frame and an accepted wrapper. A refusal returns the original frame,
assuming the sink returns a rejected wrapper intact and recovery inverts
wrapping. Execution empties the letter and hands the original frame and
reason to the handler on a positive liveness check. Giving up a frame passes
it to disposal unless a live send succeeds.

## Cleanup and handling

The [cleanup proof](../../src/ingest/verus/dead_letter.rs) follows
a live send to a counted offer. The caller identifies the observations
at both liveness checks and the selected wrapper, reply and counted
attempt for that invocation. A missing handle or a negative check
needs no queue receipt. The two checks can differ.

Acceptance records the selected session and publication view for that
wrapper. Refusal returns the same wrapper without publishing it.
Recovery must invert wrapping so disposal gets the original frame.
Native code identifies the selected attempt even when two wrappers
compare equal.

For a nonempty letter, the payload liveness callback uses the
[frame switch](../frames/ownership.md) observation. On normal return
the letter is empty. A positive observation hands the original frame
and reason to the handler. Native allocation, type recovery, header
selection and delivery of a particular wrapper remain outside the proof.
