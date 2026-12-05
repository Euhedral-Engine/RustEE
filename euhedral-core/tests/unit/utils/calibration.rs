use super::*;

#[test]
fn cpu_work_is_a_fixed_function() {
    assert_eq!(cpu_work(0x9e37_79b9_7f4a_7c15, 3), 0x1980_fcfa_62af_c03d);
    assert_eq!(cpu_work(0, 1), 0x2388_d90c_e85b_ace8);
    assert_eq!(cpu_work(42, 1000), 0x4240_3635_b1dc_bc7a);
}

#[test]
fn no_cycles_is_no_work() {
    assert_eq!(cpu_work(1234, 0), 1234);
    assert_eq!(benchmark(0), Duration::ZERO);
}

#[test]
fn more_work_takes_longer() {
    let small = benchmark(100);
    let large = benchmark(100_000);
    assert!(large > small, "{large:?} should exceed {small:?}");
}
