//! Speaker-layout downmix: a coefficient matrix applied to [`PcmBlock`]s.
//!
//! [`Downmix::itu`] builds the matrix from the channel roles of the input layout for a mono or stereo output with
//! the ITU-R BS.775 coefficients (the defaults of [`DownmixSettings`]). Any other output, and any ambisonic or opaque
//! input, needs a matrix from the caller through [`Downmix::with_matrix`]: there is no built-in ambisonic decoding.
//!
//! Thread safety: [`Downmix`] and [`DownmixSettings`] are `Send + Sync`; [`Downmix::apply`] takes `&self`.

use std::f32::consts::FRAC_1_SQRT_2;

use crate::audio::{AudioLayout, ChannelRole, PcmBlock};
use crate::error::MediaError;
use crate::pcm::{pack, unpack};

/// Largest accepted magnitude of a caller-supplied matrix coefficient.
pub const MAX_COEFFICIENT: f32 = 8.0;

/// Gains of the ITU downmix to stereo. Each is in `0.0..=2.0`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DownmixSettings {
    /// Gain of the front center into both outputs. Default `1/sqrt(2)`.
    pub center_gain: f32,
    /// Gain of back and side channels into their own side (a back center goes to both sides at this gain times
    /// `1/sqrt(2)`). Default `1/sqrt(2)`.
    pub surround_gain: f32,
    /// Gain of the LFE into both outputs. Default `0.0`: the LFE is dropped, as in the ITU recommendation.
    pub lfe_gain: f32,
}

impl Default for DownmixSettings {
    fn default() -> Self {
        Self {
            center_gain: FRAC_1_SQRT_2,
            surround_gain: FRAC_1_SQRT_2,
            lfe_gain: 0.0,
        }
    }
}

impl DownmixSettings {
    /// Checks every gain is finite and in `0.0..=2.0`.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] naming the gain and its value.
    pub fn validate(&self) -> Result<(), MediaError> {
        for (name, gain) in [
            ("center_gain", self.center_gain),
            ("surround_gain", self.surround_gain),
            ("lfe_gain", self.lfe_gain),
        ] {
            if !(0.0..=2.0).contains(&gain) {
                return Err(MediaError::InvalidConfig(format!(
                    "downmix {name} must be in 0.0..=2.0, got {gain}"
                )));
            }
        }
        Ok(())
    }
}

/// A matrix from an input layout to an output layout with fewer channels.
///
/// Output samples keep the input block's format, rate, frame count and timestamp.
#[derive(Clone, Debug, PartialEq)]
pub struct Downmix {
    input: AudioLayout,
    output: AudioLayout,
    /// Row-major: `coefficients[out * input_channels + in]`.
    coefficients: Vec<f32>,
}

impl Downmix {
    /// The ITU downmix of the speaker layout `input` to `output`, which must be mono (`[FrontCenter]`) or stereo
    /// (`[FrontLeft, FrontRight]`). Stereo takes left and right fronts at gain 1, the center, surround and LFE
    /// channels at the gains of `settings`; mono is the mean of that stereo pair.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] for invalid settings, an empty input, an output that is not mono or
    /// stereo or not smaller than the input; [`MediaError::Unsupported`] when `input` holds an ambisonic or opaque
    /// channel (use [`with_matrix`](Self::with_matrix)).
    pub fn itu(
        input: &AudioLayout,
        output: &AudioLayout,
        settings: &DownmixSettings,
    ) -> Result<Self, MediaError> {
        settings.validate()?;
        check_shapes(input, output)?;
        let stereo = output == &AudioLayout::stereo();
        if !stereo && output != &AudioLayout::mono() {
            return Err(MediaError::InvalidConfig(format!(
                "the ITU downmix outputs mono or stereo, got {} channels: use Downmix::with_matrix",
                output.channels()
            )));
        }
        let channels = input.channels();
        let mut left = Vec::with_capacity(channels);
        let mut right = Vec::with_capacity(channels);
        for role in &input.roles {
            let (l, r) = role_gains(*role, settings)?;
            left.push(l);
            right.push(r);
        }
        let coefficients = if stereo {
            [left, right].concat()
        } else {
            left.iter()
                .zip(&right)
                .map(|(l, r)| 0.5 * (l + r))
                .collect()
        };
        Ok(Self {
            input: input.clone(),
            output: output.clone(),
            coefficients,
        })
    }

    /// A downmix by the caller's matrix: `coefficients[out * input_channels + in]`, each finite with a magnitude of
    /// at most [`MAX_COEFFICIENT`].
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] for an empty layout, an output not smaller than the input, a matrix of
    /// the wrong length or a coefficient out of range.
    pub fn with_matrix(
        input: &AudioLayout,
        output: &AudioLayout,
        coefficients: Vec<f32>,
    ) -> Result<Self, MediaError> {
        check_shapes(input, output)?;
        let expected = input.channels() * output.channels();
        if coefficients.len() != expected {
            return Err(MediaError::InvalidConfig(format!(
                "downmix matrix needs {} x {} = {expected} coefficients, got {}",
                output.channels(),
                input.channels(),
                coefficients.len()
            )));
        }
        if let Some(bad) = coefficients
            .iter()
            .find(|c| !c.is_finite() || c.abs() > MAX_COEFFICIENT)
        {
            return Err(MediaError::InvalidConfig(format!(
                "downmix coefficient must be finite with magnitude at most {MAX_COEFFICIENT}, got {bad}"
            )));
        }
        Ok(Self {
            input: input.clone(),
            output: output.clone(),
            coefficients,
        })
    }

    /// The layout this downmix reads.
    pub fn input_layout(&self) -> &AudioLayout {
        &self.input
    }

    /// The layout this downmix writes.
    pub fn output_layout(&self) -> &AudioLayout {
        &self.output
    }

    /// The matrix, row-major `[out * input_channels + in]`.
    pub fn coefficients(&self) -> &[f32] {
        &self.coefficients
    }

    /// Mixes `block` down. A block that does not match the input layout (channel count) or whose byte length does
    /// not match its frame count comes back untouched with the error.
    pub fn apply(&self, block: PcmBlock) -> Result<PcmBlock, (PcmBlock, MediaError)> {
        let in_channels = self.input.channels();
        if usize::from(block.channels) != in_channels {
            let err = MediaError::InvalidConfig(format!(
                "downmix reads {in_channels} channels, block has {}",
                block.channels
            ));
            return Err((block, err));
        }
        let planar = match unpack(&block) {
            Ok(planar) => planar,
            Err(err) => return Err((block, err)),
        };
        let frames = block.frames as usize;
        let out_channels = self.output.channels();
        let mut mixed = vec![0.0f32; out_channels * frames];
        for (o, row) in self.coefficients.chunks_exact(in_channels).enumerate() {
            let dst = &mut mixed[o * frames..(o + 1) * frames];
            for (i, coefficient) in row.iter().enumerate() {
                if *coefficient == 0.0 {
                    continue;
                }
                let src = &planar[i * frames..(i + 1) * frames];
                for (d, s) in dst.iter_mut().zip(src) {
                    *d += coefficient * s;
                }
            }
        }
        Ok(PcmBlock {
            pts: block.pts,
            sample_rate: block.sample_rate,
            channels: out_channels as u8,
            frames: block.frames,
            format: block.format,
            data: pack(block.format, &mixed, out_channels, frames),
        })
    }
}

/// Non-empty layouts, the input within 255 channels, the output strictly smaller.
fn check_shapes(input: &AudioLayout, output: &AudioLayout) -> Result<(), MediaError> {
    if input.channels() == 0 || output.channels() == 0 {
        return Err(MediaError::InvalidConfig(
            "downmix layouts must not be empty".into(),
        ));
    }
    if input.channels() > usize::from(u8::MAX) {
        return Err(MediaError::InvalidConfig(format!(
            "downmix input has {} channels, at most 255 are supported",
            input.channels()
        )));
    }
    if output.channels() >= input.channels() {
        return Err(MediaError::InvalidConfig(format!(
            "a downmix needs fewer output channels than input channels, got {} -> {}",
            input.channels(),
            output.channels()
        )));
    }
    Ok(())
}

/// The (left, right) gains of one speaker role in the stereo downmix.
fn role_gains(role: ChannelRole, s: &DownmixSettings) -> Result<(f32, f32), MediaError> {
    Ok(match role {
        ChannelRole::FrontLeft | ChannelRole::FrontLeftOfCenter => (1.0, 0.0),
        ChannelRole::FrontRight | ChannelRole::FrontRightOfCenter => (0.0, 1.0),
        ChannelRole::FrontCenter => (s.center_gain, s.center_gain),
        ChannelRole::Lfe => (s.lfe_gain, s.lfe_gain),
        ChannelRole::BackLeft | ChannelRole::SideLeft => (s.surround_gain, 0.0),
        ChannelRole::BackRight | ChannelRole::SideRight => (0.0, s.surround_gain),
        ChannelRole::BackCenter => {
            let g = s.surround_gain * FRAC_1_SQRT_2;
            (g, g)
        }
        ChannelRole::Ambisonic(_) | ChannelRole::Other => {
            return Err(MediaError::Unsupported(
                "no built-in downmix for ambisonic or opaque channels: supply a matrix with Downmix::with_matrix".into(),
            ));
        }
    })
}

#[cfg(test)]
#[path = "../tests/unit/downmix.rs"]
mod tests;
