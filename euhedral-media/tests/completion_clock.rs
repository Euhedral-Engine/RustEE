use std::time::Duration;

use euhedral_graph::Clock;
use euhedral_graph::testing::StepClock;
use euhedral_media::{CompletionClock, CompletionClockConfig, MediaError};

#[test]
fn single_queue_chain_and_idle_start() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());
    let mut cc = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(4),
        margin: Duration::from_millis(1),
        floor: Duration::from_millis(1),
        slow_threshold: Duration::from_micros(200),
        fall_alpha: 0.25,
        interval: None,
    })
    .expect("valid config");

    let t0 = clock.now();
    // Idle start: finishes at t0 + 4ms, due at t0 + 5ms.
    let due1 = cc.submitted(t0);
    assert_eq!(due1.duration_since(t0), Duration::from_millis(5));

    // Back-to-back submission at t0 + 1ms chains behind t0 + 4ms -> finishes at t0 + 8ms, due at t0 + 9ms.
    step.advance_by(Duration::from_millis(1));
    let due2 = cc.submitted(clock.now());
    assert_eq!(due2.duration_since(t0), Duration::from_millis(9));

    // Idle start after queue drains (t0 + 20ms > t0 + 8ms) -> finishes at t0 + 24ms, due at t0 + 25ms.
    step.advance_by(Duration::from_millis(19));
    let t20 = clock.now();
    let due3 = cc.submitted(t20);
    assert_eq!(due3.duration_since(t20), Duration::from_millis(5));
}

#[test]
fn shared_device_idr_and_p_chain_via_submitted_after() {
    let step = StepClock::new();
    let clock = Clock::stepped(step.clone());

    let mut idr = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(10),
        margin: Duration::from_millis(1),
        floor: Duration::from_millis(2),
        slow_threshold: Duration::from_micros(250),
        fall_alpha: 0.2,
        interval: None,
    })
    .expect("valid idr clock");

    let mut p = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(2),
        margin: Duration::from_micros(500),
        floor: Duration::from_micros(500),
        slow_threshold: Duration::from_micros(250),
        fall_alpha: 0.2,
        interval: None,
    })
    .expect("valid p clock");

    let t0 = clock.now();
    let (idr_due, device_free) = idr.submitted_after(t0, None);
    assert_eq!(device_free.duration_since(t0), Duration::from_millis(10));
    assert_eq!(idr_due.duration_since(t0), Duration::from_millis(11));

    // P frame submitted at t0 + 1ms chains behind IDR's device_free (t0 + 10ms).
    step.advance_by(Duration::from_millis(1));
    let (p_due, device_free) = p.submitted_after(clock.now(), Some(device_free));
    assert_eq!(device_free.duration_since(t0), Duration::from_millis(12));
    assert_eq!(
        p_due.duration_since(t0),
        Duration::from_millis(12) + Duration::from_micros(500)
    );
}

#[test]
fn overshoot_rises_immediately_and_fast_locks_decay_toward_floor() {
    let mut cc = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(4),
        margin: Duration::from_micros(500),
        floor: Duration::from_millis(1),
        slow_threshold: Duration::from_micros(300),
        fall_alpha: 0.5,
        interval: None,
    })
    .expect("valid config");

    // Overshoot (>= slow_threshold) rises immediately.
    cc.observed(Duration::from_millis(2));
    assert_eq!(cc.estimate(), Duration::from_millis(6));

    // Fast lock (< slow_threshold) decays via EWMA(6ms, 1ms, 0.5) = 3.5ms.
    cc.observed(Duration::from_micros(50));
    assert_eq!(cc.estimate(), Duration::from_micros(3500));

    // Repeated fast locks converge toward floor and never drop below it.
    let mut prev = cc.estimate();
    for _ in 0..32 {
        cc.observed(Duration::ZERO);
        let cur = cc.estimate();
        assert!(cur <= prev, "estimate must not increase during decay");
        assert!(
            cur >= Duration::from_millis(1),
            "estimate must stay >= floor"
        );
        prev = cur;
    }
    assert!(
        prev <= Duration::from_millis(1) + Duration::from_micros(1),
        "estimate should converge near floor, got {prev:?}"
    );

    // Restart returns to seed.
    cc.restart();
    assert_eq!(cc.estimate(), Duration::from_millis(4));
}

#[test]
fn interval_ceiling_clamps_seed_overshoot_and_set_interval() {
    let mut cc = CompletionClock::new(CompletionClockConfig {
        seed: Duration::from_millis(20),
        margin: Duration::from_micros(500),
        floor: Duration::from_millis(1),
        slow_threshold: Duration::from_micros(100),
        fall_alpha: 0.25,
        interval: Some(Duration::from_millis(16)),
    })
    .expect("valid config");

    // Seed above interval is clamped immediately.
    assert_eq!(cc.estimate(), Duration::from_millis(16));

    // Overshoot cannot exceed interval ceiling.
    cc.observed(Duration::from_millis(10));
    assert_eq!(cc.estimate(), Duration::from_millis(16));

    // Lowering interval via set_interval clamps existing estimate.
    cc.set_interval(Duration::from_millis(8));
    assert_eq!(cc.estimate(), Duration::from_millis(8));
}

#[test]
fn invalid_configs_are_refused() {
    for bad_alpha in [0.0, -0.5, 1.01, f64::NAN, f64::INFINITY] {
        let cfg = CompletionClockConfig {
            fall_alpha: bad_alpha,
            ..CompletionClockConfig::default()
        };
        assert!(
            matches!(CompletionClock::new(cfg), Err(MediaError::InvalidConfig(_))),
            "expected InvalidConfig for fall_alpha={bad_alpha}"
        );
    }

    // Zero interval refused.
    assert!(matches!(
        CompletionClock::new(CompletionClockConfig {
            interval: Some(Duration::ZERO),
            ..CompletionClockConfig::default()
        }),
        Err(MediaError::InvalidConfig(_))
    ));

    // Floor exceeding interval refused.
    assert!(matches!(
        CompletionClock::new(CompletionClockConfig {
            floor: Duration::from_millis(10),
            interval: Some(Duration::from_millis(5)),
            ..CompletionClockConfig::default()
        }),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[test]
fn extreme_durations_saturate_without_panicking() {
    let step = StepClock::new();
    let clock = Clock::stepped(step);
    let t0 = clock.now();

    // Overshoot to Duration::MAX followed by submitted / submitted_after must never panic.
    let mut cc = CompletionClock::new(CompletionClockConfig {
        seed: Duration::MAX,
        margin: Duration::MAX,
        floor: Duration::MAX,
        slow_threshold: Duration::MAX,
        fall_alpha: 0.5,
        interval: None,
    })
    .expect("valid extreme config");

    // Fast path (took < slow_threshold) with Duration::MAX estimate and floor must not panic.
    cc.observed(Duration::ZERO);
    assert_eq!(cc.estimate(), Duration::MAX);

    // Slow path (took >= slow_threshold) saturates cleanly.
    cc.observed(Duration::MAX);
    assert_eq!(cc.estimate(), Duration::MAX);

    let (due, free) = cc.submitted_after(t0, Some(t0));
    assert!(free >= t0);
    assert!(due >= free);
    assert!(cc.submitted(t0) >= t0);
}
