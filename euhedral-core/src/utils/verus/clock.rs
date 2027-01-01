// verus: trusted
//! Standard clock observations and duration comparisons. The clock can stall or regress.

use std::cmp::Ordering;
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

pub uninterp spec fn tick(time: Instant) -> int;
pub uninterp spec fn nanos(duration: Duration) -> nat;
pub uninterp spec fn elapsed(now: Instant, start: Instant) -> Duration;

pub assume_specification[Instant::now]() -> Instant;

pub assume_specification[Instant::elapsed](start: &Instant) -> (out: Duration)
    ensures exists|now: Instant| out == elapsed(now, *start),
;

pub assume_specification[Instant::saturating_duration_since](now: &Instant, start: Instant)
    -> (out: Duration)
    ensures
        out == elapsed(*now, start),
        tick(*now) <= tick(start) ==> nanos(out) == 0,
;

pub assume_specification[Duration::from_nanos](value: u64) -> (out: Duration)
    ensures nanos(out) == value,
;

pub assume_specification[Duration::from_millis](value: u64) -> (out: Duration)
    ensures nanos(out) == value * 1_000_000,
;

pub assume_specification[Duration::from_micros](value: u64) -> (out: Duration)
    ensures nanos(out) == value * 1_000,
;

pub assume_specification[Duration::from_secs](value: u64) -> (out: Duration)
    ensures nanos(out) == value * 1_000_000_000,
;

pub uninterp spec fn seconds(duration: Duration) -> f64;

pub assume_specification[Duration::as_secs_f64](duration: &Duration) -> (out: f64)
    ensures out == seconds(*duration),
;

pub uninterp spec fn added(start: Instant, duration: Duration) -> Option<Instant>;

pub assume_specification[Instant::checked_add](start: &Instant, duration: Duration)
    -> (out: Option<Instant>)
    ensures out == added(*start, duration),
;

pub open spec fn compare(left: int, right: int) -> Option<Ordering> {
    if left < right { Some(Ordering::Less) }
    else if left > right { Some(Ordering::Greater) }
    else { Some(Ordering::Equal) }
}

pub assume_specification[<Instant as PartialOrd>::partial_cmp](left: &Instant, right: &Instant)
    -> (out: Option<Ordering>)
    ensures out == compare(tick(*left), tick(*right)),
;

pub assume_specification[<Duration as PartialOrd>::partial_cmp](left: &Duration, right: &Duration)
    -> (out: Option<Ordering>)
    ensures out == compare(nanos(*left) as int, nanos(*right) as int),
;

pub assume_specification[Duration::as_nanos](duration: &Duration) -> (out: u128)
    ensures out == nanos(*duration),
;

pub assume_specification[Duration::is_zero](duration: &Duration) -> (out: bool)
    ensures out == (nanos(*duration) == 0),
;

} // verus!
