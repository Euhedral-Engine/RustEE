//! Native formatting of an out-of-range sample.

use super::average_flow::{ACQUIRE_CONTENTION_SCALE, SampleOutOfRange};
use std::error::Error;
use std::fmt;

impl fmt::Display for SampleOutOfRange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "acquisition contention sample {} is outside 0..={ACQUIRE_CONTENTION_SCALE}",
            self.0
        )
    }
}

impl Error for SampleOutOfRange {}
