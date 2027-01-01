// verus: proven

use std::error::Error;
use std::fmt;
use vstd::prelude::*;

verus! {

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

    pub closed spec fn average(&self) -> Option<u64> {
        self.value
    }

    pub const fn new() -> (out: Self)
        ensures out.average() == None,
    {
        Self { value: None }
    }

    /// Folds in one sample; the first sample since a reset is taken as is.
    pub fn record(&mut self, sample: u64) -> (out: Result<(), SampleOutOfRange>)
        ensures
            sample > ACQUIRE_CONTENTION_SCALE ==>
                out == Err(SampleOutOfRange(sample)) && *final(self) == *old(self),
            sample <= ACQUIRE_CONTENTION_SCALE ==> out == Ok(()) &&
                (final(self).average() matches Some(next) && match old(self).average() {
                    None => next == sample,
                    Some(previous) => if sample >= previous {
                        previous <= next <= sample &&
                        next == previous + (sample - previous) / 16
                    } else {
                        sample <= next <= previous &&
                        next == previous - (previous - sample) / 16
                    },
                }),
            (old(self).average() matches Some(n) ==> n <= ACQUIRE_CONTENTION_SCALE) ==>
                (final(self).average() matches Some(n) ==> n <= ACQUIRE_CONTENTION_SCALE),
    {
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
    pub fn value(&self) -> (out: Option<u64>)
        ensures out == self.average(),
    {
        self.value
    }

    pub fn reset(&mut self)
        ensures final(self).average() == None,
    {
        self.value = None;
    }
}

/// A sample above [`ACQUIRE_CONTENTION_SCALE`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SampleOutOfRange(pub u64);

} // verus!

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
#[path = "../../tests/unit/utils/average_flow.rs"]
mod tests;
