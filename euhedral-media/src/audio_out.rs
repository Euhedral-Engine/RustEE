//! What every audio decoder does to its native output: the timestamp conversion and the optional downmix.
//!
//! Thread safety: plain state owned by one decoder.

use crate::audio::{AudioLayout, PcmBlock};
use crate::downmix::{Downmix, DownmixSettings};
use crate::error::MediaError;
use crate::timebase::{rescale, validate_time_base};
use crate::types::{Rational, Timestamp};

/// The caller's choice of output layout.
#[derive(Debug)]
enum Plan {
    Native,
    Layout(AudioLayout),
    Matrix(Downmix),
}

/// Timestamp conversion, native layout and downmix of one decoder.
#[derive(Debug)]
pub(crate) struct OutputStage {
    settings: DownmixSettings,
    input_time_base: Rational,
    output_time_base: Rational,
    /// Empty until the stream says (an ADTS stream before its first packet).
    native: AudioLayout,
    plan: Plan,
    active: Option<Downmix>,
    output: AudioLayout,
}

impl OutputStage {
    pub(crate) fn new(
        settings: DownmixSettings,
        input_time_base: Rational,
        output_time_base: Rational,
        native: AudioLayout,
    ) -> Result<Self, MediaError> {
        settings.validate()?;
        validate_time_base(input_time_base, "input")?;
        validate_time_base(output_time_base, "output")?;
        Ok(Self {
            settings,
            input_time_base,
            output_time_base,
            output: native.clone(),
            native,
            plan: Plan::Native,
            active: None,
        })
    }

    pub(crate) fn output_time_base(&self) -> Rational {
        self.output_time_base
    }

    pub(crate) fn native(&self) -> &AudioLayout {
        &self.native
    }

    /// The layout of the blocks this stage emits.
    pub(crate) fn layout(&self) -> &AudioLayout {
        &self.output
    }

    /// A packet timestamp in the output time base: the one conversion of the decoder boundary.
    pub(crate) fn convert_pts(&self, pts: Timestamp) -> Result<Timestamp, MediaError> {
        rescale(pts, self.input_time_base, self.output_time_base)
    }

    /// Sets the stream's own layout (known at construction, or at the first packet of an ADTS stream).
    pub(crate) fn set_native(&mut self, native: AudioLayout) -> Result<(), MediaError> {
        if native == self.native {
            return Ok(());
        }
        let (active, output) = self.resolve(&native, &self.plan)?;
        self.native = native;
        self.active = active;
        self.output = output;
        Ok(())
    }

    /// Chooses the output layout: the native layout (no downmix) or an ITU downmix to it.
    pub(crate) fn set_output_layout(&mut self, layout: AudioLayout) -> Result<(), MediaError> {
        if layout.channels() == 0 || layout.channels() > usize::from(u8::MAX) {
            return Err(MediaError::InvalidConfig(format!(
                "output audio layout channel count {} must be in 1..=255",
                layout.channels()
            )));
        }
        let plan = Plan::Layout(layout);
        let (active, output) = self.resolve(&self.native, &plan)?;
        self.plan = plan;
        self.active = active;
        self.output = output;
        Ok(())
    }

    /// Chooses a downmix by the caller's matrix; its input layout must be the native layout.
    pub(crate) fn set_downmix(&mut self, downmix: Downmix) -> Result<(), MediaError> {
        let plan = Plan::Matrix(downmix);
        let (active, output) = self.resolve(&self.native, &plan)?;
        self.plan = plan;
        self.active = active;
        self.output = output;
        Ok(())
    }

    /// The downmix and output layout `plan` gives for `native`; nothing is changed.
    fn resolve(
        &self,
        native: &AudioLayout,
        plan: &Plan,
    ) -> Result<(Option<Downmix>, AudioLayout), MediaError> {
        match plan {
            Plan::Native => Ok((None, native.clone())),
            Plan::Layout(target) if native.channels() == 0 || target == native => {
                Ok((None, target.clone()))
            }
            Plan::Layout(target) => {
                let downmix = Downmix::itu(native, target, &self.settings)?;
                Ok((Some(downmix), target.clone()))
            }
            Plan::Matrix(downmix) => {
                if native.channels() != 0 && downmix.input_layout() != native {
                    return Err(MediaError::InvalidConfig(format!(
                        "downmix reads {} channels, the stream has {}",
                        downmix.input_layout().channels(),
                        native.channels()
                    )));
                }
                Ok((Some(downmix.clone()), downmix.output_layout().clone()))
            }
        }
    }

    /// Applies the downmix, when one is set, to a block of the native layout.
    pub(crate) fn finish(&self, block: PcmBlock) -> Result<PcmBlock, MediaError> {
        match &self.active {
            Some(downmix) => downmix.apply(block).map_err(|(_, err)| err),
            None => Ok(block),
        }
    }
}
