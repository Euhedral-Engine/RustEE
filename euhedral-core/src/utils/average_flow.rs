use std::error::Error;
use std::fmt;

/// The fixed-point scale of an acquisition-contention sample: `SCALE` is full contention.
pub const ACQUIRE_CONTENTION_SCALE: u64 = 1_000_000;

/// A fixed-point EWMA of samples in `0..=`[`ACQUIRE_CONTENTION_SCALE`], with no clock reads or
/// floating-point work.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AverageFlow {
    value: Option<u64>,
}

impl AverageFlow {
    /// Each sample moves the average by `1 / DIVISOR` of its distance from the sample.
    pub const DIVISOR: u64 = 16;

    pub const fn new() -> Self {
        Self { value: None }
    }

    /// Folds in one sample; the first sample since a reset is taken as is.
    pub fn record(&mut self, sample: u64) -> Result<(), SampleOutOfRange> {
        if sample > ACQUIRE_CONTENTION_SCALE {
            return Err(SampleOutOfRange(sample));
        }
        self.value = Some(match self.value {
            None => sample,
            Some(value) if sample >= value => value + (sample - value) / Self::DIVISOR,
            Some(value) => value - (value - sample) / Self::DIVISOR,
        });
        Ok(())
    }

    /// The average, once at least one sample has been recorded since the last reset.
    pub fn value(&self) -> Option<u64> {
        self.value
    }

    pub fn reset(&mut self) {
        self.value = None;
    }
}

/// A sample above [`ACQUIRE_CONTENTION_SCALE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SampleOutOfRange(pub u64);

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

#[cfg(test)]
#[path = "../../tests/unit/utils/average_flow/tests.rs"]
mod tests;
