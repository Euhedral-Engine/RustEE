use std::error::Error;
use std::fmt;
use std::time::Duration;

/// Picks how long an idle worker parks and how fast its contention history fades, from what the
/// worker sees: the acquisition contention of its upstreams in `[0, 1]`, its productive upstream
/// handles per registered worker, and the smoothed cost of a frame body in nanoseconds.
pub trait TimingProvider: Send + Sync + fmt::Debug {
    /// How long to park, or `fallback` where the provider has no answer.
    fn park(
        &self,
        contention: f64,
        productive_ratio: f64,
        body_nanos: f64,
        fallback: Duration,
    ) -> Duration;

    /// The contention half-life to install, or `fallback` where the provider has no answer. Never
    /// zero.
    fn half_life(
        &self,
        contention: f64,
        productive_ratio: f64,
        body_nanos: f64,
        fallback: Duration,
    ) -> Duration;
}

/// Always answers with the fallback: the policy's own idle park and contention half-life.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FixedTiming;

impl TimingProvider for FixedTiming {
    fn park(&self, _: f64, _: f64, _: f64, fallback: Duration) -> Duration {
        fallback
    }

    fn half_life(&self, _: f64, _: f64, _: f64, fallback: Duration) -> Duration {
        fallback
    }
}

/// The coefficients of one output of a [`TimingModel`], over the normalized features: contention,
/// productive ratio and `ln(1 + body nanoseconds)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum TimingCoefficients {
    /// The intercept, then one weight per feature.
    Affine([f64; 4]),
    /// The affine terms, then the pairwise products: contention x ratio, contention x body, and
    /// ratio x body.
    Pairwise([f64; 7]),
}

impl TimingCoefficients {
    fn as_slice(&self) -> &[f64] {
        match self {
            Self::Affine(coefficients) => coefficients,
            Self::Pairwise(coefficients) => coefficients,
        }
    }
}

/// A fitted model of idle timing: each output is `reference * exp(linear model of the normalized
/// features)`, clamped to its bounds. Features are normalized as `(x - mean) / scale` and must lie
/// within `[support_min, support_max]`; outside it the model answers with the fallback.
///
/// Feature order in every array: contention, productive ratio, `ln(1 + body nanoseconds)`.
#[derive(Clone, Debug, PartialEq)]
pub struct TimingModel {
    /// Names the coordinate system the coefficients were fitted in.
    pub normalization_version: String,
    pub means: [f64; 3],
    pub scales: [f64; 3],
    pub support_min: [f64; 3],
    pub support_max: [f64; 3],
    pub park: TimingCoefficients,
    pub half_life: TimingCoefficients,
    pub park_reference_ns: u64,
    pub half_life_reference_ns: u64,
    pub park_min_ns: u64,
    pub park_max_ns: u64,
    pub half_life_min_ns: u64,
    pub half_life_max_ns: u64,
}

/// Why a [`TimingModel`] was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvalidTimingModel {
    /// The normalization version is blank.
    UnnamedVersion,
    /// A mean, scale, support bound or coefficient is not finite.
    NonFinite,
    /// One output is affine and the other pairwise.
    MixedBases,
    /// A scale is not positive, a support is negative or inverted, a normalized support bound is
    /// not finite, or contention may exceed one.
    InvalidSupport,
    /// The minimum half-life or the park reference is zero, or a reference lies outside its
    /// bounds.
    InvalidBounds,
    /// Some input within the support could overflow the exponent.
    UnboundedEffect,
}

impl fmt::Display for InvalidTimingModel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::UnnamedVersion => "the normalization version must be named",
            Self::NonFinite => "means, scales, supports and coefficients must be finite",
            Self::MixedBases => "both outputs must use the same basis",
            Self::InvalidSupport => "invalid normalization or support",
            Self::InvalidBounds => "invalid timing references or bounds",
            Self::UnboundedEffect => "the log-time effect over the support is not finite",
        })
    }
}

impl Error for InvalidTimingModel {}

/// A [`TimingProvider`] backed by a validated [`TimingModel`].
#[derive(Clone, Debug, PartialEq)]
pub struct IdleTimingFunction {
    model: TimingModel,
}

impl IdleTimingFunction {
    /// Validates `model` bounds, normalization scales, and finite log-time reach, returning an
    /// [`IdleTimingFunction`] or [`Err(InvalidTimingModel)`](InvalidTimingModel).
    pub fn new(model: TimingModel) -> Result<Self, InvalidTimingModel> {
        if model.normalization_version.trim().is_empty() {
            return Err(InvalidTimingModel::UnnamedVersion);
        }
        let features = [
            model.means,
            model.scales,
            model.support_min,
            model.support_max,
        ];
        let coefficients = [model.park.as_slice(), model.half_life.as_slice()];
        if !features.iter().flatten().all(|value| value.is_finite())
            || !coefficients
                .iter()
                .copied()
                .flatten()
                .all(|c| c.is_finite())
        {
            return Err(InvalidTimingModel::NonFinite);
        }
        if coefficients[0].len() != coefficients[1].len() {
            return Err(InvalidTimingModel::MixedBases);
        }
        for i in 0..3 {
            let (min, max) = (model.support_min[i], model.support_max[i]);
            let normalized = |x: f64| (x - model.means[i]) / model.scales[i];
            if model.scales[i] <= 0.0
                || min < 0.0
                || max < min
                || !normalized(min).is_finite()
                || !normalized(max).is_finite()
            {
                return Err(InvalidTimingModel::InvalidSupport);
            }
        }
        if model.support_max[0] > 1.0 {
            return Err(InvalidTimingModel::InvalidSupport);
        }
        if model.half_life_min_ns == 0
            || model.park_reference_ns == 0
            || !(model.park_min_ns..=model.park_max_ns).contains(&model.park_reference_ns)
            || !(model.half_life_min_ns..=model.half_life_max_ns)
                .contains(&model.half_life_reference_ns)
        {
            return Err(InvalidTimingModel::InvalidBounds);
        }
        let function = Self { model };
        if !function.max_effect(&function.model.park).is_finite()
            || !function.max_effect(&function.model.half_life).is_finite()
        {
            return Err(InvalidTimingModel::UnboundedEffect);
        }
        Ok(function)
    }

    /// The `cache-local-bounded-v1` model, calibrated on scarce sources.
    pub fn cache_local_bounded() -> Self {
        Self::new(TimingModel {
            normalization_version: "cache-local-bounded-v1".to_string(),
            means: [0.5, 2.0, 8.0],
            scales: [0.5, 2.0, 8.0],
            support_min: [0.0, 0.0, 0.0],
            support_max: [1.0, 4.0, 16.0],
            park: TimingCoefficients::Pairwise([
                1.8063635377779264,
                -5.551115123125783e-16,
                -1.1782901489929007,
                -0.0885253008972973,
                -3.2959746043559335e-17,
                -1.0787811616230769e-16,
                -1.3530843112619095e-16,
            ]),
            half_life: TimingCoefficients::Pairwise([
                -0.7202320591072836,
                2.220446049250313e-16,
                0.4005695409857165,
                3.642919299551295e-17,
                -8.239936510889834e-18,
                -2.888721163316066e-17,
                -4.0766001685454967e-17,
            ]),
            park_reference_ns: 15_000,
            half_life_reference_ns: 1_000_000,
            park_min_ns: 15_000,
            park_max_ns: 814_375,
            half_life_min_ns: 250_000,
            half_life_max_ns: 2_000_000,
        })
        .expect("the built-in model is valid")
    }

    /// Returns the validated [`TimingModel`] backing this function.
    pub fn model(&self) -> &TimingModel {
        &self.model
    }

    /// The largest the exponent's terms can add up to over the support.
    fn max_effect(&self, coefficients: &TimingCoefficients) -> f64 {
        let reach: [f64; 3] = std::array::from_fn(|i| {
            let normalized = |x: f64| ((x - self.model.means[i]) / self.model.scales[i]).abs();
            normalized(self.model.support_min[i]).max(normalized(self.model.support_max[i]))
        });
        let weights = coefficients.as_slice();
        let mut effect =
            weights[0].abs() + (0..3).map(|i| weights[i + 1].abs() * reach[i]).sum::<f64>();
        if let TimingCoefficients::Pairwise(_) = coefficients {
            effect += weights[4].abs() * reach[0] * reach[1]
                + weights[5].abs() * reach[0] * reach[2]
                + weights[6].abs() * reach[1] * reach[2];
        }
        effect
    }

    #[allow(clippy::too_many_arguments)]
    fn output(
        &self,
        coefficients: &TimingCoefficients,
        reference_ns: u64,
        min_ns: u64,
        max_ns: u64,
        contention: f64,
        productive_ratio: f64,
        body_nanos: f64,
        fallback: Duration,
    ) -> Duration {
        let features = [contention, productive_ratio, body_nanos.ln_1p()];
        let model = &self.model;
        let supported = (0..3)
            .all(|i| features[i] >= model.support_min[i] && features[i] <= model.support_max[i]);
        if !supported {
            return fallback;
        }
        let z: [f64; 3] = std::array::from_fn(|i| (features[i] - model.means[i]) / model.scales[i]);
        let weights = coefficients.as_slice();
        let mut exponent = weights[0] + weights[1] * z[0] + weights[2] * z[1] + weights[3] * z[2];
        if let TimingCoefficients::Pairwise(_) = coefficients {
            exponent += weights[4] * (z[0] * z[1])
                + weights[5] * (z[0] * z[2])
                + weights[6] * (z[1] * z[2]);
        }
        let bounded = (reference_ns as f64 * exponent.exp()).clamp(min_ns as f64, max_ns as f64);
        Duration::from_nanos((bounded.round() as u64).clamp(min_ns, max_ns))
    }
}

impl Default for IdleTimingFunction {
    /// [`cache_local_bounded`](Self::cache_local_bounded).
    fn default() -> Self {
        Self::cache_local_bounded()
    }
}

impl TimingProvider for IdleTimingFunction {
    fn park(
        &self,
        contention: f64,
        productive_ratio: f64,
        body_nanos: f64,
        fallback: Duration,
    ) -> Duration {
        let model = &self.model;
        self.output(
            &model.park,
            model.park_reference_ns,
            model.park_min_ns,
            model.park_max_ns,
            contention,
            productive_ratio,
            body_nanos,
            fallback,
        )
    }

    fn half_life(
        &self,
        contention: f64,
        productive_ratio: f64,
        body_nanos: f64,
        fallback: Duration,
    ) -> Duration {
        let model = &self.model;
        self.output(
            &model.half_life,
            model.half_life_reference_ns,
            model.half_life_min_ns,
            model.half_life_max_ns,
            contention,
            productive_ratio,
            body_nanos,
            fallback,
        )
    }
}

#[cfg(test)]
#[path = "../../tests/unit/config/idle_timing/tests.rs"]
mod tests;
