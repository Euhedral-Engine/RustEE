# Dead letters

A successful [send](../../src/ingest/dead_letter/dispatch.rs) requires a
live frame and an accepted wrapper. A refusal returns the original frame,
assuming the sink returns a rejected wrapper intact and recovery inverts
wrapping. Execution empties the letter and hands the original frame and
reason to the handler on a positive liveness check. Giving up a frame passes
it to disposal unless a live send succeeds.
