use super::*;

#[test]
fn the_first_sample_is_taken_exactly() {
    let mut average = AverageFlow::new();
    assert_eq!(average.value(), None);
    average.record(375_000).unwrap();
    assert_eq!(average.value(), Some(375_000));
}

#[test]
fn repeated_equal_samples_stay_put() {
    let mut average = AverageFlow::new();
    for _ in 0..1_000 {
        average.record(625_000).unwrap();
    }
    assert_eq!(average.value(), Some(625_000));
}

#[test]
fn a_step_moves_one_sixteenth_of_the_distance() {
    let mut average = AverageFlow::new();
    average.record(0).unwrap();
    average.record(160).unwrap();
    assert_eq!(average.value(), Some(10));
    average.record(1_000_000).unwrap();
    assert_eq!(average.value(), Some(10 + 999_990 / 16));
    average.record(0).unwrap();
    assert_eq!(average.value(), Some(62_509 - 62_509 / 16));
}

#[test]
fn steps_shorter_than_the_divisor_do_not_move_the_average() {
    let mut average = AverageFlow::new();
    average.record(100).unwrap();
    average.record(115).unwrap();
    average.record(85).unwrap();
    assert_eq!(average.value(), Some(100));
}

#[test]
fn low_high_low_steps_move_monotonically_and_stay_bounded() {
    let mut average = AverageFlow::new();
    average.record(0).unwrap();
    let mut previous = average.value().unwrap();
    for _ in 0..256 {
        average.record(ACQUIRE_CONTENTION_SCALE).unwrap();
        let value = average.value().unwrap();
        assert!(value >= previous && value <= ACQUIRE_CONTENTION_SCALE);
        previous = value;
    }
    assert!(previous >= ACQUIRE_CONTENTION_SCALE - AverageFlow::DIVISOR);

    for _ in 0..256 {
        average.record(0).unwrap();
        let value = average.value().unwrap();
        assert!(value <= previous);
        previous = value;
    }
    assert!(previous < AverageFlow::DIVISOR);
}

#[test]
fn reset_forgets_the_average() {
    let mut average = AverageFlow::new();
    average.record(500_000).unwrap();
    average.reset();
    assert_eq!(average.value(), None);
    average.record(7).unwrap();
    assert_eq!(average.value(), Some(7));
}

#[test]
fn samples_above_the_scale_are_rejected() {
    let mut average = AverageFlow::new();
    assert_eq!(
        average.record(ACQUIRE_CONTENTION_SCALE + 1),
        Err(SampleOutOfRange(ACQUIRE_CONTENTION_SCALE + 1))
    );
    assert_eq!(average.value(), None);
    assert!(average.record(ACQUIRE_CONTENTION_SCALE).is_ok());
    assert!(
        SampleOutOfRange(2_000_000)
            .to_string()
            .contains("outside 0..=1000000")
    );
}
