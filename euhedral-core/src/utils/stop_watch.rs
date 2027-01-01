// verus: proven
#[cfg(verus_keep_ghost)]
use super::clock::elapsed;
use super::interval;
#[cfg(verus_keep_ghost)]
use interval::count;
use std::num::NonZeroU64;
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

/// A sampling timer: of every `interval` start/stop pairs, only the first is timed, which keeps the
/// clock reads off the hot path.
///
/// One thread uses a watch, start and stop in turn, so its state is plain and the calls take
/// `&mut self`.
#[derive(Clone, Debug)]
pub struct StopWatch {
    interval: NonZeroU64,
    /// The start of the running measurement, if one is running.
    started: Option<Instant>,
    /// Pairs to skip before the next timed one: counted down, so the common start is a compare and a decrement and
    /// not a division.
    skip: u64,
}

impl StopWatch {
    pub closed spec fn period(&self) -> NonZeroU64 { self.interval }
    pub closed spec fn measurement(&self) -> Option<Instant> { self.started }
    pub closed spec fn remaining(&self) -> u64 { self.skip }

    /// The default number of start/stop pairs per measurement.
    pub exec const DEFAULT_INTERVAL: NonZeroU64
        ensures count(Self::DEFAULT_INTERVAL) == 256,
    { interval::new(256).unwrap() }

    /// Times one in every [`DEFAULT_INTERVAL`](Self::DEFAULT_INTERVAL) pairs.
    pub fn new() -> (watch: Self)
        ensures count(watch.period()) == 256, watch.measurement().is_none(), watch.remaining() == 0,
    {
        Self::with_interval(Self::DEFAULT_INTERVAL)
    }

    /// Times one in every `interval` pairs.
    pub fn with_interval(interval: NonZeroU64) -> (watch: Self)
        ensures watch.period() == interval, watch.measurement().is_none(), watch.remaining() == 0,
    {
        Self {
            interval,
            started: None,
            skip: 0,
        }
    }

    pub fn interval(&self) -> (out: NonZeroU64)
        ensures out == self.period(),
    {
        self.interval
    }

    /// Consumes one skipped pair without starting the clock; returns `true` when this pair is
    /// skipped and `false` when it must be timed (or a measurement is already running).
    #[inline]
    pub fn try_skip(&mut self) -> (skipped: bool)
        ensures
            skipped == (old(self).measurement().is_none() && old(self).remaining() > 0),
            final(self).period() == old(self).period(),
            final(self).measurement() == old(self).measurement(),
            final(self).remaining() == if skipped { old(self).remaining() - 1 } else { old(self).remaining() as int },
    {
        if self.started.is_none() && self.skip > 0 {
            self.skip -= 1;
            true
        } else {
            false
        }
    }

    /// Starts the clock if this pair is the one to time; otherwise only counts the pair. Does
    /// nothing while the clock is running.
    #[inline]
    pub fn start(&mut self)
        ensures
            final(self).period() == old(self).period(),
            old(self).measurement().is_some() ==> *final(self) == *old(self),
            old(self).measurement().is_none() ==> {
                &&& final(self).measurement().is_some() == (old(self).remaining() == 0)
                &&& final(self).remaining() == if old(self).remaining() == 0 { 0 } else { old(self).remaining() - 1 }
            },
    {
        if self.started.is_some() {
            return;
        }
        if self.skip == 0 {
            self.started = Some(Instant::now());
        } else {
            self.skip -= 1;
        }
    }

    /// The time since the matching [`start`](Self::start), if that start began a measurement.
    #[inline]
    pub fn stop(&mut self) -> (duration: Option<Duration>)
        ensures
            final(self).period() == old(self).period(),
            final(self).measurement().is_none(),
            duration.is_some() == old(self).measurement().is_some(),
            duration.is_none() ==> *final(self) == *old(self),
            duration.is_some() ==> {
                &&& final(self).remaining() == count(old(self).period()) - 1
                &&& exists|now: Instant| #![auto] duration == Some(elapsed(now, old(self).measurement().unwrap()))
            },
    {
        let started = self.started.take()?;
        self.skip = interval::get(self.interval) - 1;
        Some(started.elapsed())
    }
}

impl Default for StopWatch {
    fn default() -> (watch: Self)
        ensures count(watch.period()) == 256, watch.measurement().is_none(), watch.remaining() == 0,
    {
        Self::new()
    }
}

} // verus!

#[cfg(test)]
#[path = "../../tests/unit/utils/stop_watch.rs"]
mod tests;
