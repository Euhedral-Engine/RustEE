use std::hint;
use std::thread;
use std::time::Duration;

/// Busy-spins this many checks before yielding.
const SPINS: u32 = 128;
/// Yields until this many checks before parking.
const YIELDS: u32 = 512;
/// How long each park lasts once spinning and yielding have not been enough.
const PARK: Duration = Duration::from_micros(10);

/// Waits while `condition` is true: spins briefly, then yields, then parks in short naps.
pub fn await_while(mut condition: impl FnMut() -> bool) {
    let mut checks: u32 = 0;
    while condition() {
        if checks < SPINS {
            #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
            hint::spin_loop();
        } else if checks < YIELDS {
            #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
            thread::yield_now();
        } else {
            #[allow(clippy::disallowed_methods, reason = "JAVA-BACKOFF")]
            thread::park_timeout(PARK);
        }
        checks = checks.saturating_add(1);
    }
}

#[cfg(test)]
#[path = "../../tests/unit/utils/spin_wait/tests.rs"]
mod tests;
