//! AAC-LC setup parsing: the AudioSpecificConfig of raw AAC and the ADTS frame header.
//!
//! Thread safety: value types, `Send + Sync`.

use crate::audio::{AudioLayout, ChannelRole};
use crate::error::MediaError;

const SAMPLE_RATES: [u32; 13] = [
    96_000, 88_200, 64_000, 48_000, 44_100, 32_000, 24_000, 22_050, 16_000, 12_000, 11_025, 8_000,
    7_350,
];

/// Length in bytes of an ADTS header without a CRC.
pub const ADTS_HEADER_LEN: usize = 7;

/// The channel configurations decoded: `1` mono, `2` stereo, `6` 5.1.
fn layout_of(channel_config: u8) -> Result<AudioLayout, MediaError> {
    match channel_config {
        1 => Ok(AudioLayout::mono()),
        2 => Ok(AudioLayout::stereo()),
        6 => Ok(AudioLayout::new(vec![
            ChannelRole::FrontLeft,
            ChannelRole::FrontRight,
            ChannelRole::FrontCenter,
            ChannelRole::Lfe,
            ChannelRole::BackLeft,
            ChannelRole::BackRight,
        ])),
        other => Err(MediaError::Unsupported(format!(
            "AAC channel configuration {other}: only 1 (mono), 2 (stereo) and 6 (5.1) are decoded"
        ))),
    }
}

/// The stream parameters of an AAC-LC AudioSpecificConfig.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AudioSpecificConfig {
    /// Sampling rate of the coded stream in hertz.
    pub sample_rate: u32,
    /// MPEG-4 channel configuration: `1` mono, `2` stereo, `6` 5.1.
    pub channel_config: u8,
}

impl AudioSpecificConfig {
    /// Parses the bytes of an AudioSpecificConfig (the `esds` decoder-specific info of an MP4 track). Bytes after the
    /// basic fields (an SBR or PS extension) are not read.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] for a truncated or reserved field; [`MediaError::Unsupported`] for an
    /// object type other than AAC-LC, a 960-sample frame, a core coder, or a channel configuration other than
    /// mono, stereo and 5.1.
    pub fn parse(bytes: &[u8]) -> Result<Self, MediaError> {
        let mut bits = Bits { bytes, at: 0 };
        let mut object = bits.take(5)?;
        if object == 31 {
            object = 32 + bits.take(6)?;
        }
        if object != 2 {
            return Err(MediaError::Unsupported(format!(
                "AAC audio object type {object}: only AAC-LC (2) is decoded"
            )));
        }
        let index = bits.take(4)?;
        let sample_rate = if index == 15 {
            bits.take(24)?
        } else {
            *SAMPLE_RATES.get(index as usize).ok_or_else(|| {
                MediaError::InvalidConfig(format!(
                    "AAC sampling frequency index {index} is reserved"
                ))
            })?
        };
        let channel_config = bits.take(4)? as u8;
        if bits.take(1)? == 1 {
            return Err(MediaError::Unsupported(
                "AAC frames of 960 samples are not decoded".into(),
            ));
        }
        if bits.take(1)? == 1 {
            return Err(MediaError::Unsupported(
                "AAC with a core coder is not decoded".into(),
            ));
        }
        layout_of(channel_config)?;
        Ok(Self {
            sample_rate,
            channel_config,
        })
    }

    /// The speaker layout of the decoded stream.
    pub fn layout(&self) -> AudioLayout {
        layout_of(self.channel_config).expect("channel_config was validated by parse")
    }
}

/// The fields of one ADTS frame header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdtsHeader {
    pub sample_rate: u32,
    pub channel_config: u8,
    /// Header length in bytes: 7, or 9 with a CRC.
    pub header_len: usize,
    /// Frame length in bytes, header included.
    pub frame_len: usize,
    /// Raw data blocks the frame holds (the header's count plus one); the decoder emits one block of audio for each.
    pub raw_blocks: usize,
}

impl AdtsHeader {
    /// Parses the ADTS header at the start of `bytes`, which must hold the whole first frame.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::Corrupt`] for a missing sync word, a reserved field or a frame longer than `bytes`;
    /// [`MediaError::Unsupported`] for a profile other than LC or a channel configuration other than mono, stereo
    /// and 5.1.
    pub fn parse(bytes: &[u8]) -> Result<Self, MediaError> {
        if bytes.len() < ADTS_HEADER_LEN {
            return Err(MediaError::Corrupt(format!(
                "ADTS header needs {ADTS_HEADER_LEN} bytes, packet has {}",
                bytes.len()
            )));
        }
        if bytes[0] != 0xFF || bytes[1] & 0xF6 != 0xF0 {
            return Err(MediaError::Corrupt("missing ADTS sync word".into()));
        }
        let header_len = if bytes[1] & 1 == 1 { 7 } else { 9 };
        let profile = bytes[2] >> 6;
        if profile != 1 {
            return Err(MediaError::Unsupported(format!(
                "ADTS profile {profile}: only AAC-LC (1) is decoded"
            )));
        }
        let index = usize::from((bytes[2] >> 2) & 0xF);
        let sample_rate = *SAMPLE_RATES.get(index).ok_or_else(|| {
            MediaError::Corrupt(format!("ADTS sampling frequency index {index} is reserved"))
        })?;
        let channel_config = ((bytes[2] & 1) << 2) | (bytes[3] >> 6);
        layout_of(channel_config)?;
        let frame_len = (usize::from(bytes[3] & 3) << 11)
            | (usize::from(bytes[4]) << 3)
            | usize::from(bytes[5] >> 5);
        if frame_len < header_len || frame_len > bytes.len() {
            return Err(MediaError::Corrupt(format!(
                "ADTS frame length {frame_len} does not fit a {} byte packet with a {header_len} byte header",
                bytes.len()
            )));
        }
        Ok(Self {
            sample_rate,
            channel_config,
            header_len,
            frame_len,
            raw_blocks: usize::from(bytes[6] & 3) + 1,
        })
    }

    /// The speaker layout of the decoded stream.
    pub fn layout(&self) -> AudioLayout {
        layout_of(self.channel_config).expect("channel_config was validated by parse")
    }
}

struct Bits<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Bits<'_> {
    fn take(&mut self, count: usize) -> Result<u32, MediaError> {
        let mut value = 0u32;
        for _ in 0..count {
            let byte = self.bytes.get(self.at / 8).ok_or_else(|| {
                MediaError::InvalidConfig("AudioSpecificConfig is truncated".into())
            })?;
            value = (value << 1) | u32::from((byte >> (7 - self.at % 8)) & 1);
            self.at += 1;
        }
        Ok(value)
    }
}

#[cfg(test)]
#[path = "../../tests/unit/aac/config.rs"]
mod tests;
