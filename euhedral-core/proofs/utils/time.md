# Sampling and waiting

## StopWatch

A fresh watch has no measurement and no pairs to skip. Its default
period is 256. For every nonzero period, the [watch](../../src/utils/stop_watch.rs)
has the following transitions.

- Starting an idle watch with no skips left starts a measurement.
  Starting a running watch preserves its original start.
- Starting an idle watch with skips left uses one skip. The fast
  `try_skip` path returns true exactly when it uses that same skip.
- Stopping an idle watch returns no duration and changes nothing.
  Stopping a running watch returns elapsed time from its saved start,
  clears that start and sets the skip count to the period minus one.

The [interval adapter](../../src/utils/interval.rs) relies on the standard
nonzero constructor and getter. The [clock](../../src/utils/verus/clock.rs)
supplies observations. No lower bound on elapsed time is assumed.

## Waiting

[Deadline selection](../../src/utils/spin_wait.rs) tries the requested
duration first. If that addition fails, it tries 100 years of 365 days
from the same reading. If both additions fail, the deadline is the reading.

A wait returns only after the condition reports false. For consecutive
true results it selects spin for the first 128 checks, yield through
check 512 and a ten-microsecond park thereafter. The check counter
saturates, so a long wait stays in the park phase. Termination depends
on the callback eventually returning false. The proof assumes the
callback meets its call contract. The thread primitives provide no
progress guarantee.
