use super::*;

const MS: Rational = Rational::new(1, 1000);
const TICK_90K: Rational = Rational::new(1, 90_000);

#[test]
fn rescale_converts_between_time_bases() {
    assert_eq!(
        rescale(Timestamp::new(1000), MS, TICK_90K).unwrap(),
        Timestamp::new(90_000)
    );
    assert_eq!(
        rescale(Timestamp::new(90_000), TICK_90K, MS).unwrap(),
        Timestamp::new(1000)
    );
    assert_eq!(
        rescale(Timestamp::new(7), MS, MS).unwrap(),
        Timestamp::new(7)
    );
    assert_eq!(
        rescale(Timestamp::new(3), Rational::new(2, 3), Rational::new(1, 3)).unwrap(),
        Timestamp::new(6)
    );
}

#[test]
fn rescale_rounds_halves_away_from_zero() {
    let to_ms = |ticks: i64| rescale(Timestamp::new(ticks), Rational::new(1, 2000), MS).unwrap();
    assert_eq!(to_ms(1), Timestamp::new(1));
    assert_eq!(to_ms(3), Timestamp::new(2));
    assert_eq!(to_ms(-1), Timestamp::new(-1));
    assert_eq!(to_ms(-3), Timestamp::new(-2));
    assert_eq!(to_ms(0), Timestamp::new(0));
}

#[test]
fn rescale_refuses_invalid_bases_and_overflow() {
    for bad in [Rational::new(0, 1), Rational::new(1, 0)] {
        assert!(matches!(
            rescale(Timestamp::new(1), bad, MS),
            Err(MediaError::InvalidConfig(_))
        ));
        assert!(matches!(
            rescale(Timestamp::new(1), MS, bad),
            Err(MediaError::InvalidConfig(_))
        ));
    }
    let err = rescale(
        Timestamp::new(i64::MAX),
        Rational::new(u32::MAX, 1),
        Rational::new(1, u32::MAX),
    );
    assert!(matches!(err, Err(MediaError::InvalidConfig(_))), "{err:?}");
}

#[test]
fn frames_to_ticks_counts_the_duration_of_frames() {
    assert_eq!(frames_to_ticks(48_000, 48_000, TICK_90K).unwrap(), 90_000);
    assert_eq!(frames_to_ticks(1024, 48_000, MS).unwrap(), 21);
    assert_eq!(frames_to_ticks(0, 44_100, MS).unwrap(), 0);
    assert!(frames_to_ticks(1, 0, MS).is_err());
    assert!(frames_to_ticks(1, 48_000, Rational::new(0, 1)).is_err());
}
