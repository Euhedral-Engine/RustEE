use std::num::NonZeroU64;
use std::time::{Duration, Instant};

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
    /// The default number of start/stop pairs per measurement.
    pub const DEFAULT_INTERVAL: NonZeroU64 = NonZeroU64::new(256).unwrap();

    /// Times one in every [`DEFAULT_INTERVAL`](Self::DEFAULT_INTERVAL) pairs.
    pub fn new() -> Self {
        Self::with_interval(Self::DEFAULT_INTERVAL)
    }

    /// Times one in every `interval` pairs.
    pub fn with_interval(interval: NonZeroU64) -> Self {
        Self {
            interval,
            started: None,
            skip: 0,
        }
    }

    pub fn interval(&self) -> NonZeroU64 {
        self.interval
    }

    /// Consumes one skipped pair without starting the clock; returns `true` when this pair is
    /// skipped and `false` when it must be timed (or a measurement is already running).
    #[inline]
    pub(crate) fn try_skip(&mut self) -> bool {
        if self.started.is_none() && self.skip > 0 {
            self.skip -= 1;
            true
        } else {
            false
        }
    }

    /// Consumes `count` skipped pairs without starting the clock; returns `true` when all `count`
    /// pairs fall inside the skip window and `false` when at least one pair must be timed (or a
    /// measurement is already running).
    #[inline]
    pub(crate) fn try_skip_n(&mut self, count: u64) -> bool {
        if self.started.is_none() && self.skip >= count {
            self.skip -= count;
            true
        } else {
            false
        }
    }

    /// Starts the clock if this pair is the one to time; otherwise only counts the pair. Does
    /// nothing while the clock is running.
    #[inline]
    pub fn start(&mut self) {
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
    pub fn stop(&mut self) -> Option<Duration> {
        let started = self.started.take()?;
        self.skip = self.interval.get() - 1;
        Some(started.elapsed())
    }
}

impl Default for StopWatch {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::thread;

    fn every(interval: u64) -> StopWatch {
        StopWatch::with_interval(NonZeroU64::new(interval).unwrap())
    }

    #[test]
    fn stop_without_start_measures_nothing() {
        assert_eq!(every(1).stop(), None);
    }

    #[test]
    fn an_interval_of_one_times_every_pair() {
        let mut watch = every(1);
        for _ in 0..3 {
            watch.start();
            assert!(watch.stop().is_some());
        }
    }

    #[test]
    fn only_the_first_of_each_interval_is_timed() {
        let mut watch = every(4);
        let timed: Vec<bool> = (0..9)
            .map(|_| {
                watch.start();
                watch.stop().is_some()
            })
            .collect();
        assert_eq!(
            timed,
            [true, false, false, false, true, false, false, false, true]
        );
    }

    #[test]
    fn intervals_need_not_be_powers_of_two() {
        let mut watch = every(3);
        let timed: Vec<bool> = (0..7)
            .map(|_| {
                watch.start();
                watch.stop().is_some()
            })
            .collect();
        assert_eq!(timed, [true, false, false, true, false, false, true]);
    }

    #[test]
    fn a_second_start_does_not_restart_the_clock() {
        let mut watch = every(1);
        watch.start();
        thread::sleep(Duration::from_millis(5));
        watch.start();
        assert!(watch.stop().unwrap() >= Duration::from_millis(5));
        assert_eq!(watch.stop(), None);
    }

    #[test]
    fn a_stop_watch_times_one_call_in_256() {
        let mut watch = StopWatch::new();
        let timed = (0..1024)
            .filter(|_| {
                watch.start();
                watch.stop().is_some()
            })
            .count();
        assert_eq!(timed, 4);
    }

    #[test]
    fn a_clone_keeps_the_count_and_the_running_clock() {
        let mut watch = every(2);
        watch.start();
        let mut copy = watch.clone();
        assert!(copy.stop().is_some());
        assert!(watch.stop().is_some());
        watch.start();
        assert_eq!(watch.stop(), None);
    }

    #[test]
    fn the_default_interval_is_256() {
        assert_eq!(StopWatch::new().interval().get(), 256);
        assert_eq!(StopWatch::default().interval(), StopWatch::DEFAULT_INTERVAL);
    }

    #[test]
    fn try_skip_matches_start_stop_sampling_cadence() {
        let mut via_skip = every(4);
        let mut via_start = every(4);
        let skipped_pattern: Vec<bool> = (0..10)
            .map(|_| {
                if via_skip.try_skip() {
                    false
                } else {
                    via_skip.start();
                    via_skip.stop().is_some()
                }
            })
            .collect();
        let start_pattern: Vec<bool> = (0..10)
            .map(|_| {
                via_start.start();
                via_start.stop().is_some()
            })
            .collect();
        assert_eq!(skipped_pattern, start_pattern);
        assert_eq!(
            skipped_pattern,
            [
                true, false, false, false, true, false, false, false, true, false
            ]
        );
    }

    #[test]
    fn try_skip_returns_false_while_clock_is_running() {
        let mut watch = every(4);
        assert!(!watch.try_skip());
        watch.start();
        assert!(!watch.try_skip());
        assert!(watch.stop().is_some());
        assert!(watch.try_skip());
    }

    #[test]
    fn try_skip_n_matches_single_step_cadence() {
        let mut batched = every(5);
        let mut single = every(5);
        let mut batched_pattern = Vec::new();
        let mut single_pattern = Vec::new();

        for chunk in [1_u64, 2, 3, 4, 2, 5, 1] {
            if batched.try_skip_n(chunk) {
                batched_pattern.extend(std::iter::repeat_n(false, chunk as usize));
            } else {
                for _ in 0..chunk {
                    if batched.try_skip() {
                        batched_pattern.push(false);
                    } else {
                        batched.start();
                        batched_pattern.push(batched.stop().is_some());
                    }
                }
            }
            for _ in 0..chunk {
                if single.try_skip() {
                    single_pattern.push(false);
                } else {
                    single.start();
                    single_pattern.push(single.stop().is_some());
                }
            }
        }
        assert_eq!(batched_pattern, single_pattern);
    }
}
