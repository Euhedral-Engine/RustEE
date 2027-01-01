use super::*;

#[test]
fn more_work_takes_longer() {
    let small = benchmark(100);
    let large = benchmark(100_000);
    assert!(large > small, "{large:?} should exceed {small:?}");
}
