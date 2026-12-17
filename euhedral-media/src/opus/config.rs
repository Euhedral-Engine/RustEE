//! The Opus identification header (`OpusHead`, RFC 7845) and the channel layouts its mapping families give.
//!
//! Thread safety: value types, `Send + Sync`.

use crate::audio::{AudioLayout, ChannelRole};
use crate::error::MediaError;

const MAGIC: &[u8; 8] = b"OpusHead";
/// Fixed part of the header: magic, version, channels, pre-skip, rate, gain, family.
const FIXED_LEN: usize = 19;

/// The decoder parameters of an `OpusHead`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpusHead {
    pub channels: u8,
    /// Samples at 48 kHz to discard from the start of the decoded stream.
    pub pre_skip: u16,
    /// Sample rate of the original input in hertz; informational, decoding is at 48 kHz.
    pub input_sample_rate: u32,
    /// Gain to apply to the output in Q7.8 decibels.
    pub output_gain: i16,
    /// Channel mapping family: `0` mono or stereo, `1` Vorbis order up to eight channels, `2` ambisonics in ACN
    /// order, `255` undefined channels.
    pub family: u8,
    /// Coded streams (the decoder's `streams`).
    pub streams: u8,
    /// Streams coded as stereo pairs.
    pub coupled: u8,
    /// For each output channel, the decoded channel it takes (`255` for silence).
    pub mapping: Vec<u8>,
}

impl OpusHead {
    /// Parses an `OpusHead` packet.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] for a wrong magic, a truncated header, zero channels, a channel count
    /// the family does not allow, or an inconsistent mapping table; [`MediaError::Unsupported`] for a version
    /// other than 0 or a mapping family other than 0, 1, 2 and 255.
    pub fn parse(bytes: &[u8]) -> Result<Self, MediaError> {
        if bytes.len() < FIXED_LEN || &bytes[..8] != MAGIC {
            return Err(MediaError::InvalidConfig(format!(
                "OpusHead needs the magic and {FIXED_LEN} bytes, got {} bytes",
                bytes.len()
            )));
        }
        if bytes[8] >> 4 != 0 {
            return Err(MediaError::Unsupported(format!(
                "OpusHead version {}: only version 0 is decoded",
                bytes[8]
            )));
        }
        let channels = bytes[9];
        let pre_skip = u16::from_le_bytes([bytes[10], bytes[11]]);
        let input_sample_rate = u32::from_le_bytes([bytes[12], bytes[13], bytes[14], bytes[15]]);
        let output_gain = i16::from_le_bytes([bytes[16], bytes[17]]);
        let family = bytes[18];
        if channels == 0 {
            return Err(MediaError::InvalidConfig("OpusHead has 0 channels".into()));
        }
        let head = match family {
            0 => {
                if channels > 2 {
                    return Err(MediaError::InvalidConfig(format!(
                        "OpusHead family 0 holds 1 or 2 channels, got {channels}"
                    )));
                }
                Self {
                    channels,
                    pre_skip,
                    input_sample_rate,
                    output_gain,
                    family,
                    streams: 1,
                    coupled: channels - 1,
                    mapping: (0..channels).collect(),
                }
            }
            1 | 2 | 255 => {
                let table = &bytes[FIXED_LEN..];
                let expected = 2 + usize::from(channels);
                if table.len() < expected {
                    return Err(MediaError::InvalidConfig(format!(
                        "OpusHead family {family} needs a {expected} byte channel mapping table, got {} bytes",
                        table.len()
                    )));
                }
                Self {
                    channels,
                    pre_skip,
                    input_sample_rate,
                    output_gain,
                    family,
                    streams: table[0],
                    coupled: table[1],
                    mapping: table[2..expected].to_vec(),
                }
            }
            other => {
                return Err(MediaError::Unsupported(format!(
                    "OpusHead mapping family {other}: only 0, 1, 2 and 255 are decoded"
                )));
            }
        };
        head.validate()?;
        Ok(head)
    }

    /// The channel roles of the decoded output: Vorbis order for family 1, ACN ambisonics for family 2 (followed by
    /// a front left and right pair when the count is a square plus two), [`ChannelRole::Other`] for family 255.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] for a channel count the family does not allow.
    pub fn layout(&self) -> Result<AudioLayout, MediaError> {
        use ChannelRole::*;
        let channels = usize::from(self.channels);
        let speakers = |roles: &[ChannelRole]| Ok(AudioLayout::new(roles.to_vec()));
        match (self.family, channels) {
            (0 | 1, 1) => speakers(&[FrontCenter]),
            (0 | 1, 2) => speakers(&[FrontLeft, FrontRight]),
            (1, 3) => speakers(&[FrontLeft, FrontCenter, FrontRight]),
            (1, 4) => speakers(&[FrontLeft, FrontRight, BackLeft, BackRight]),
            (1, 5) => speakers(&[FrontLeft, FrontCenter, FrontRight, BackLeft, BackRight]),
            (1, 6) => speakers(&[FrontLeft, FrontCenter, FrontRight, BackLeft, BackRight, Lfe]),
            (1, 7) => speakers(&[
                FrontLeft,
                FrontCenter,
                FrontRight,
                SideLeft,
                SideRight,
                BackCenter,
                Lfe,
            ]),
            (1, 8) => speakers(&[
                FrontLeft,
                FrontCenter,
                FrontRight,
                SideLeft,
                SideRight,
                BackLeft,
                BackRight,
                Lfe,
            ]),
            (2, n) => {
                let square = |c: usize| c > 0 && c.isqrt().pow(2) == c && c.isqrt() <= 15;
                let (ambisonic, pair) = if square(n) {
                    (n, false)
                } else if n > 2 && square(n - 2) {
                    (n - 2, true)
                } else {
                    return Err(MediaError::InvalidConfig(format!(
                        "OpusHead family 2 holds (order + 1)^2 channels, plus 2 for a stereo pair, up to order 14, got {n}"
                    )));
                };
                let mut roles: Vec<ChannelRole> =
                    (0..ambisonic).map(|acn| Ambisonic(acn as u8)).collect();
                if pair {
                    roles.extend([FrontLeft, FrontRight]);
                }
                Ok(AudioLayout::new(roles))
            }
            (255, n) => Ok(AudioLayout::new(vec![Other; n])),
            (family, n) => Err(MediaError::InvalidConfig(format!(
                "OpusHead family {family} does not hold {n} channels"
            ))),
        }
    }

    /// Checks the head as a decoder needs it: a channel count its family allows, one mapping entry per channel,
    /// at least one stream, coupled streams at most the streams, and every mapping entry naming a decoded channel or
    /// silence. [`parse`](Self::parse) returns only heads that pass; one built by hand is checked by
    /// [`OpusDecoder::new`](crate::OpusDecoder::new).
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] naming the first problem.
    pub fn validate(&self) -> Result<(), MediaError> {
        if self.mapping.len() != usize::from(self.channels) {
            return Err(MediaError::InvalidConfig(format!(
                "OpusHead has {} channels but {} mapping entries",
                self.channels,
                self.mapping.len()
            )));
        }
        self.check_mapping()?;
        self.layout().map(|_| ())
    }

    fn check_mapping(&self) -> Result<(), MediaError> {
        let decoded = usize::from(self.streams) + usize::from(self.coupled);
        if self.streams == 0 || self.coupled > self.streams || decoded > 255 {
            return Err(MediaError::InvalidConfig(format!(
                "OpusHead has {} streams and {} coupled streams: need at least one stream, coupled at most streams, and at most 255 decoded channels",
                self.streams, self.coupled
            )));
        }
        if let Some(bad) = self
            .mapping
            .iter()
            .find(|m| usize::from(**m) >= decoded && **m != 255)
        {
            return Err(MediaError::InvalidConfig(format!(
                "OpusHead mapping entry {bad} is outside the {decoded} decoded channels"
            )));
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "../../tests/unit/opus/config.rs"]
mod tests;
