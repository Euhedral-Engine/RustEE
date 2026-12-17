//! Deterministic [`FakeAudioDecoder`] and [`FakeAudioEncoder`] for tests.

use crate::audio::{AudioDecoder, AudioEncoder, AudioFormat, AudioLayout, PcmBlock};
use crate::error::MediaError;
use crate::types::EncodedPacket;

/// Deterministic pass-through [`AudioDecoder`] translating packet bytes into [`PcmBlock`]s.
///
/// Thread safety: `Send`, driven by one owner at a time via `&mut self`.
#[derive(Debug, Default)]
pub struct FakeAudioDecoder {
    format: Option<AudioFormat>,
    output_layout: AudioLayout,
    force_busy: bool,
}

impl FakeAudioDecoder {
    /// Creates an unconfigured fake audio decoder.
    pub fn new() -> Self {
        Self::default()
    }

    /// Forces subsequent [`AudioDecoder::decode`] calls to refuse with [`MediaError::Busy`] when
    /// `busy` is `true`.
    pub fn set_busy(&mut self, busy: bool) {
        self.force_busy = busy;
    }
}

impl AudioDecoder for FakeAudioDecoder {
    fn configure(&mut self, format: &AudioFormat) -> Result<(), MediaError> {
        format.validate()?;
        self.output_layout = format.layout.clone();
        self.format = Some(format.clone());
        Ok(())
    }

    fn decode(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<PcmBlock>,
    ) -> Result<(), (EncodedPacket, MediaError)> {
        let Some(fmt) = &self.format else {
            return Err((
                packet,
                MediaError::InvalidConfig("fake audio decoder is not configured".into()),
            ));
        };
        if self.force_busy {
            return Err((packet, MediaError::Busy));
        }
        let channels = if self.output_layout.roles.is_empty() {
            fmt.channels
        } else {
            self.output_layout.roles.len() as u8
        };
        let frame_bytes = usize::from(channels) * fmt.format.bytes_per_sample();
        let frames = if frame_bytes == 0 {
            0
        } else {
            (packet.data.len() / frame_bytes) as u32
        };
        out.push(PcmBlock {
            pts: packet.pts,
            sample_rate: fmt.sample_rate,
            channels,
            frames,
            format: fmt.format,
            data: packet.data,
        });
        Ok(())
    }

    fn flush(&mut self, _out: &mut Vec<PcmBlock>) -> Result<(), MediaError> {
        Ok(())
    }

    fn layout(&self) -> &AudioLayout {
        &self.output_layout
    }

    fn set_output_layout(&mut self, layout: AudioLayout) -> Result<(), MediaError> {
        if layout.roles.is_empty() || layout.roles.len() > usize::from(u8::MAX) {
            return Err(MediaError::InvalidConfig(format!(
                "output audio layout channel count {} must be in 1..=255",
                layout.roles.len()
            )));
        }
        self.output_layout = layout;
        Ok(())
    }
}

/// Deterministic pass-through [`AudioEncoder`] wrapping [`PcmBlock`] payloads into
/// [`EncodedPacket`]s.
///
/// Thread safety: `Send`, driven by one owner at a time via `&mut self`.
#[derive(Debug, Default)]
pub struct FakeAudioEncoder {
    format: Option<AudioFormat>,
    output_layout: AudioLayout,
    force_busy: bool,
}

impl FakeAudioEncoder {
    /// Creates an unconfigured fake audio encoder.
    pub fn new() -> Self {
        Self::default()
    }

    /// Forces subsequent [`AudioEncoder::encode`] calls to refuse with [`MediaError::Busy`] when
    /// `busy` is `true`.
    pub fn set_busy(&mut self, busy: bool) {
        self.force_busy = busy;
    }
}

impl AudioEncoder for FakeAudioEncoder {
    fn configure(&mut self, format: &AudioFormat) -> Result<(), MediaError> {
        format.validate()?;
        self.output_layout = format.layout.clone();
        self.format = Some(format.clone());
        Ok(())
    }

    fn encode(
        &mut self,
        block: PcmBlock,
        out: &mut Vec<EncodedPacket>,
    ) -> Result<(), (PcmBlock, MediaError)> {
        if self.format.is_none() {
            return Err((
                block,
                MediaError::InvalidConfig("fake audio encoder is not configured".into()),
            ));
        }
        if self.force_busy {
            return Err((block, MediaError::Busy));
        }
        out.push(EncodedPacket {
            pts: block.pts,
            dts: block.pts,
            key: true,
            data: block.data,
        });
        Ok(())
    }

    fn flush(&mut self, _out: &mut Vec<EncodedPacket>) -> Result<(), MediaError> {
        Ok(())
    }

    fn layout(&self) -> &AudioLayout {
        &self.output_layout
    }

    fn set_output_layout(&mut self, layout: AudioLayout) -> Result<(), MediaError> {
        if layout.roles.is_empty() || layout.roles.len() > usize::from(u8::MAX) {
            return Err(MediaError::InvalidConfig(format!(
                "output audio layout channel count {} must be in 1..=255",
                layout.roles.len()
            )));
        }
        self.output_layout = layout;
        Ok(())
    }
}
