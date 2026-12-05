use super::*;

#[test]
fn defaults() {
    let policy = IdlePolicy::default();
    assert_eq!(policy.idle_park(), Duration::from_nanos(15_000));
    assert_eq!(policy.unproductive_park(), Duration::from_nanos(15_000));
    assert_eq!(
        policy.contention_half_life(),
        Duration::from_nanos(1_000_000)
    );
    assert_eq!(policy.probe_interval(), Duration::from_millis(1));
    let park = policy
        .function()
        .park(0.5, 2.0, 8f64.exp_m1(), Duration::ZERO);
    let built_in = IdleTimingFunction::cache_local_bounded();
    assert_eq!(park, built_in.park(0.5, 2.0, 8f64.exp_m1(), Duration::ZERO));
}

#[test]
fn a_fixed_policy_answers_with_its_own_timing() {
    let policy = IdlePolicy::fixed(Duration::from_micros(3), Duration::from_micros(40)).unwrap();
    assert_eq!(policy.idle_park(), Duration::from_micros(3));
    assert_eq!(policy.contention_half_life(), Duration::from_micros(40));
    assert_eq!(
        policy.unproductive_park(),
        IdlePolicy::DEFAULT_UNPRODUCTIVE_PARK
    );
    let fallback = Duration::from_nanos(9);
    assert_eq!(policy.function().park(0.5, 1.0, 10.0, fallback), fallback);
    assert_eq!(
        policy.function().half_life(0.5, 1.0, 10.0, fallback),
        fallback
    );
}

#[test]
fn the_half_life_must_be_positive() {
    assert_eq!(
        IdlePolicy::fixed(Duration::ZERO, Duration::ZERO).unwrap_err(),
        ZeroHalfLife
    );
    assert_eq!(
        IdlePolicy::new(
            Duration::ZERO,
            Duration::ZERO,
            Arc::new(IdleTimingFunction::default())
        )
        .unwrap_err()
        .to_string(),
        "the contention half-life must be positive"
    );
    assert!(IdlePolicy::fixed(Duration::ZERO, Duration::from_nanos(1)).is_ok());
}

#[test]
fn the_unproductive_park_can_be_changed_or_disabled() {
    let policy = IdlePolicy::default().with_unproductive_park(Duration::ZERO);
    assert_eq!(policy.unproductive_park(), Duration::ZERO);
    assert_eq!(policy.idle_park(), IdlePolicy::DEFAULT_IDLE_PARK);
}

#[test]
fn the_probe_interval_can_be_changed_and_leaves_the_rest() {
    let policy = IdlePolicy::default().with_probe_interval(Duration::from_millis(7));
    assert_eq!(policy.probe_interval(), Duration::from_millis(7));
    assert_eq!(policy.idle_park(), IdlePolicy::DEFAULT_IDLE_PARK);
    assert_eq!(
        policy.unproductive_park(),
        IdlePolicy::DEFAULT_UNPRODUCTIVE_PARK
    );
    let fixed = IdlePolicy::fixed(Duration::from_micros(3), Duration::from_micros(40))
        .unwrap()
        .with_probe_interval(Duration::ZERO);
    assert_eq!(fixed.probe_interval(), Duration::ZERO);
}
