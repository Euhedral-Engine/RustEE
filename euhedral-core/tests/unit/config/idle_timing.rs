use super::*;

const FALLBACK: Duration = Duration::from_nanos(7);

/// An affine model over unit features with a reference of 1000 ns in `[10, 100_000]`.
fn affine(park: [f64; 4]) -> TimingModel {
    TimingModel {
        normalization_version: "test".to_string(),
        means: [0.0; 3],
        scales: [1.0; 3],
        support_min: [0.0; 3],
        support_max: [1.0, 10.0, 20.0],
        park: TimingCoefficients::Affine(park),
        half_life: TimingCoefficients::Affine([0.0; 4]),
        park_reference_ns: 1000,
        half_life_reference_ns: 1000,
        park_min_ns: 10,
        park_max_ns: 100_000,
        half_life_min_ns: 10,
        half_life_max_ns: 100_000,
    }
}

fn park(model: TimingModel, contention: f64, ratio: f64, body: f64) -> Duration {
    IdleTimingFunction::new(model)
        .unwrap()
        .park(contention, ratio, body, FALLBACK)
}

#[test]
fn the_built_in_model_answers_at_its_means() {
    let function = IdleTimingFunction::default();
    assert_eq!(function, IdleTimingFunction::cache_local_bounded());
    assert_eq!(
        function.model().normalization_version,
        "cache-local-bounded-v1"
    );
    // At the means every normalized feature is zero, leaving the intercepts.
    let body = 8f64.exp_m1();
    let park = (15_000.0 * 1.8063635377779264f64.exp()).round() as u64;
    let half_life = (1_000_000.0 * (-0.7202320591072836f64).exp()).round() as u64;
    assert_eq!(
        function.park(0.5, 2.0, body, FALLBACK).as_nanos() as u64,
        park
    );
    assert_eq!(
        function.half_life(0.5, 2.0, body, FALLBACK).as_nanos() as u64,
        half_life
    );
}

#[test]
fn the_built_in_model_parks_less_as_productive_handles_grow() {
    let function = IdleTimingFunction::default();
    let scarce = function.park(0.5, 0.0, 1000.0, FALLBACK);
    let plenty = function.park(0.5, 4.0, 1000.0, FALLBACK);
    assert!(scarce > plenty, "{scarce:?} should exceed {plenty:?}");
    assert!(plenty >= Duration::from_nanos(15_000));
    assert!(scarce <= Duration::from_nanos(814_375));
}

#[test]
fn affine_terms_weigh_each_feature() {
    assert_eq!(
        park(affine([0.0; 4]), 0.0, 0.0, 0.0),
        Duration::from_nanos(1000)
    );
    let weighted = |weights, c, p, b| park(affine(weights), c, p, b).as_nanos() as f64;
    let ln2 = std::f64::consts::LN_2;
    assert_eq!(weighted([ln2, 0.0, 0.0, 0.0], 0.0, 0.0, 0.0), 2000.0);
    assert_eq!(weighted([0.0, ln2, 0.0, 0.0], 1.0, 0.0, 0.0), 2000.0);
    assert_eq!(weighted([0.0, 0.0, ln2, 0.0], 0.0, 2.0, 0.0), 4000.0);
    let body = 3f64.exp_m1();
    assert_eq!(weighted([0.0, 0.0, 0.0, ln2], 0.0, 0.0, body), 8000.0);
}

#[test]
fn features_are_normalized_by_mean_and_scale() {
    let mut model = affine([0.0, std::f64::consts::LN_2, 0.0, 0.0]);
    model.means = [0.5, 0.0, 0.0];
    model.scales = [0.25, 1.0, 1.0];
    // (1 - 0.5) / 0.25 = 2 halvings' worth of doubling.
    assert_eq!(park(model, 1.0, 0.0, 0.0), Duration::from_nanos(4000));
}

#[test]
fn pairwise_terms_weigh_each_product() {
    let ln2 = std::f64::consts::LN_2;
    let pairwise = |weight_index: usize, c, p, b| {
        let mut weights = [0.0; 7];
        weights[weight_index] = ln2;
        let mut model = affine([0.0; 4]);
        model.park = TimingCoefficients::Pairwise(weights);
        model.half_life = TimingCoefficients::Pairwise([0.0; 7]);
        park(model, c, p, b).as_nanos()
    };
    let body = 3f64.exp_m1();
    assert_eq!(pairwise(4, 1.0, 2.0, 0.0), 4000);
    assert_eq!(pairwise(4, 1.0, 0.0, body), 1000);
    assert_eq!(pairwise(5, 1.0, 0.0, body), 8000);
    assert_eq!(pairwise(5, 0.0, 2.0, body), 1000);
    assert_eq!(pairwise(6, 0.0, 2.0, body), 64_000);
    assert_eq!(pairwise(6, 1.0, 2.0, 0.0), 1000);
}

#[test]
fn outputs_are_clamped_to_their_bounds() {
    assert_eq!(
        park(affine([20.0, 0.0, 0.0, 0.0]), 0.0, 0.0, 0.0),
        Duration::from_nanos(100_000)
    );
    assert_eq!(
        park(affine([-20.0, 0.0, 0.0, 0.0]), 0.0, 0.0, 0.0),
        Duration::from_nanos(10)
    );
    let mut model = affine([0.0; 4]);
    model.half_life = TimingCoefficients::Affine([-20.0, 0.0, 0.0, 0.0]);
    let function = IdleTimingFunction::new(model).unwrap();
    assert_eq!(
        function.half_life(0.0, 0.0, 0.0, FALLBACK),
        Duration::from_nanos(10)
    );
}

#[test]
fn inputs_outside_the_support_fall_back() {
    let function = IdleTimingFunction::new(affine([0.0; 4])).unwrap();
    let answer = |c, p, b| function.park(c, p, b, FALLBACK);
    assert_eq!(
        answer(1.0, 10.0, 19.5f64.exp_m1()),
        Duration::from_nanos(1000)
    );
    assert_eq!(answer(0.0, 0.0, -0.0), Duration::from_nanos(1000));
    for (c, p, b) in [
        (1.01, 0.0, 0.0),
        (-0.01, 0.0, 0.0),
        (0.0, 10.01, 0.0),
        (0.0, -0.01, 0.0),
        (0.0, 0.0, 21f64.exp_m1()),
        (0.0, 0.0, -0.5),
        (0.0, 0.0, -2.0),
        (f64::NAN, 0.0, 0.0),
        (0.0, f64::NAN, 0.0),
        (0.0, f64::INFINITY, 0.0),
        (0.0, 0.0, f64::NAN),
        (0.0, 0.0, f64::INFINITY),
    ] {
        assert_eq!(answer(c, p, b), FALLBACK, "{c} {p} {b}");
        assert_eq!(function.half_life(c, p, b, FALLBACK), FALLBACK);
    }
}

#[test]
fn invalid_models_are_rejected() {
    let reject = |change: &dyn Fn(&mut TimingModel)| {
        let mut model = affine([0.0; 4]);
        change(&mut model);
        IdleTimingFunction::new(model).unwrap_err()
    };
    use InvalidTimingModel::*;
    assert_eq!(
        reject(&|m| m.normalization_version = " ".into()),
        UnnamedVersion
    );
    assert_eq!(reject(&|m| m.means[1] = f64::NAN), NonFinite);
    assert_eq!(reject(&|m| m.scales[2] = f64::INFINITY), NonFinite);
    assert_eq!(reject(&|m| m.support_min[0] = f64::NAN), NonFinite);
    assert_eq!(reject(&|m| m.support_max[1] = f64::INFINITY), NonFinite);
    assert_eq!(
        reject(&|m| m.park = TimingCoefficients::Affine([0.0, f64::NAN, 0.0, 0.0])),
        NonFinite
    );
    assert_eq!(
        reject(&|m| m.half_life = TimingCoefficients::Affine([0.0, 0.0, 0.0, f64::INFINITY])),
        NonFinite
    );
    assert_eq!(
        reject(&|m| m.half_life = TimingCoefficients::Pairwise([0.0; 7])),
        MixedBases
    );
    assert_eq!(reject(&|m| m.scales[0] = 0.0), InvalidSupport);
    assert_eq!(reject(&|m| m.scales[1] = -1.0), InvalidSupport);
    assert_eq!(reject(&|m| m.support_min[2] = -0.5), InvalidSupport);
    assert_eq!(
        reject(&|m| {
            m.support_min[1] = 5.0;
            m.support_max[1] = 4.0;
        }),
        InvalidSupport
    );
    assert_eq!(
        reject(&|m| {
            m.scales[2] = 1e-308;
            m.support_max[2] = 1e10;
        }),
        InvalidSupport
    );
    assert_eq!(reject(&|m| m.support_max[0] = 1.5), InvalidSupport);
    assert_eq!(reject(&|m| m.half_life_min_ns = 0), InvalidBounds);
    assert_eq!(
        reject(&|m| {
            m.park_min_ns = 0;
            m.park_reference_ns = 0;
        }),
        InvalidBounds
    );
    assert_eq!(reject(&|m| m.half_life_reference_ns = 0), InvalidBounds);
    assert_eq!(reject(&|m| m.park_reference_ns = 5), InvalidBounds);
    assert_eq!(reject(&|m| m.park_reference_ns = 100_001), InvalidBounds);
    assert_eq!(reject(&|m| m.half_life_reference_ns = 9), InvalidBounds);
    assert_eq!(
        reject(&|m| m.half_life_reference_ns = 100_001),
        InvalidBounds
    );
    assert_eq!(
        reject(&|m| m.park = TimingCoefficients::Affine([0.0, f64::MAX, f64::MAX, 0.0])),
        UnboundedEffect
    );
    assert_eq!(
        reject(&|m| {
            m.park = TimingCoefficients::Pairwise([0.0, 0.0, 0.0, 0.0, 0.0, 0.0, f64::MAX]);
            m.half_life = TimingCoefficients::Pairwise([0.0; 7]);
        }),
        UnboundedEffect
    );
    assert_eq!(
        reject(&|m| m.half_life = TimingCoefficients::Affine([f64::MAX, f64::MAX, 0.0, 0.0])),
        UnboundedEffect
    );
    // The support's far end from the mean bounds the effect, on either side.
    assert_eq!(
        reject(&|m| {
            m.means[1] = 10.0;
            m.park = TimingCoefficients::Affine([0.0, 0.0, f64::MAX / 5.0, 0.0]);
        }),
        UnboundedEffect
    );
    for product in 4..7 {
        assert_eq!(
            reject(&|m| {
                let mut weights = [0.0; 7];
                weights[product] = f64::MAX / 2.0;
                m.park = TimingCoefficients::Pairwise(weights);
                m.half_life = TimingCoefficients::Pairwise([0.0; 7]);
            }),
            UnboundedEffect,
            "product {product}"
        );
    }
    assert_eq!(
        reject(&|m| {
            m.means[1] = 1e300;
            m.scales[1] = 1e-10;
            m.support_max[1] = 1e300;
        }),
        InvalidSupport
    );
    assert_eq!(
        UnboundedEffect.to_string(),
        "the log-time effect over the support is not finite"
    );
}

#[test]
fn a_point_support_and_a_reference_at_its_bounds_are_valid() {
    let mut model = affine([0.0; 4]);
    model.support_min = [0.5, 1.0, 0.0];
    model.support_max = [0.5, 1.0, 0.0];
    model.park_min_ns = 1000;
    model.half_life_max_ns = 1000;
    let function = IdleTimingFunction::new(model).unwrap();
    assert_eq!(
        function.park(0.5, 1.0, 0.0, FALLBACK),
        Duration::from_nanos(1000)
    );
}

#[test]
fn fixed_timing_always_falls_back() {
    assert_eq!(FixedTiming.park(0.5, 1.0, 100.0, FALLBACK), FALLBACK);
    assert_eq!(FixedTiming.half_life(0.5, 1.0, 100.0, FALLBACK), FALLBACK);
}
