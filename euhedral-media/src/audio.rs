//! Backend-neutral audio channel layouts, sample formats, PCM blocks, and codec traits.
//!
//! Thread safety: value types are `Send + Sync`. [`AudioDecoder`] and [`AudioEncoder`] are `Send`
//! and driven by one owner at a time via `&mut self`.

use crate::buf::MediaBuf;
use crate::error::MediaError;
use crate::types::{EncodedPacket, Timestamp};

/// Semantic role of one audio channel within an [`AudioLayout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ChannelRole {
    FrontLeft,
    FrontRight,
    FrontCenter,
    Lfe,
    BackLeft,
    BackRight,
    SideLeft,
    SideRight,
    BackCenter,
    FrontLeftOfCenter,
    FrontRightOfCenter,
    /// Ambisonic Channel Number (ACN) component.
    Ambisonic(u8),
    Other,
}

impl ChannelRole {
    /// Returns `true` for discrete speaker positions and `false` for ambisonic or opaque channels.
    #[inline]
    pub const fn is_speaker(self) -> bool {
        !matches!(self, Self::Ambisonic(_) | Self::Other)
    }
}

/// Ordered list of channel roles for an audio stream.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct AudioLayout {
    pub roles: Vec<ChannelRole>,
}

impl AudioLayout {
    /// Constructs a layout from an explicit channel role list.
    pub fn new(roles: Vec<ChannelRole>) -> Self {
        Self { roles }
    }

    /// Single-channel mono layout (`[FrontCenter]`).
    pub fn mono() -> Self {
        Self {
            roles: vec![ChannelRole::FrontCenter],
        }
    }

    /// Two-channel stereo layout (`[FrontLeft, FrontRight]`).
    pub fn stereo() -> Self {
        Self {
            roles: vec![ChannelRole::FrontLeft, ChannelRole::FrontRight],
        }
    }

    /// Full-sphere ACN ambisonic layout of `order` containing `(order + 1)^2` channels.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `(order + 1)^2` exceeds 256 channels (`order > 15`).
    pub fn ambisonic(order: u8) -> Result<Self, MediaError> {
        let side = u16::from(order) + 1;
        let count = side * side;
        if count > 256 {
            return Err(MediaError::InvalidConfig(format!(
                "ambisonic order {order} requires {count} channels, exceeding maximum 256"
            )));
        }
        let roles = (0..count)
            .map(|acn| ChannelRole::Ambisonic(acn as u8))
            .collect();
        Ok(Self { roles })
    }

    /// Number of channels in this layout.
    #[inline]
    pub fn channels(&self) -> usize {
        self.roles.len()
    }

    /// Returns `true` when this layout represents a surround speaker configuration (more than two
    /// discrete speaker channels, or any rear/side surround speaker).
    pub fn is_surround(&self) -> bool {
        let speaker_count = self.roles.iter().filter(|role| role.is_speaker()).count();
        if speaker_count > 2 {
            return true;
        }
        self.roles.iter().any(|role| {
            matches!(
                role,
                ChannelRole::BackLeft
                    | ChannelRole::BackRight
                    | ChannelRole::SideLeft
                    | ChannelRole::SideRight
                    | ChannelRole::BackCenter
            )
        })
    }

    /// Returns the ambisonic order `N` when all channels are [`ChannelRole::Ambisonic`] and the
    /// channel count equals `(N + 1)^2`; returns `None` otherwise.
    pub fn ambisonic_order(&self) -> Option<u8> {
        let count = self.roles.len();
        if count == 0
            || !self
                .roles
                .iter()
                .all(|r| matches!(r, ChannelRole::Ambisonic(_)))
        {
            return None;
        }
        let side = count.isqrt();
        if side * side != count || side == 0 {
            return None;
        }
        u8::try_from(side - 1).ok()
    }
}

/// PCM audio sample representation.
///
/// Discriminants are explicit for stable encoding and round-trip through [`from_u8`](Self::from_u8)
/// and [`as_u8`](Self::as_u8).
#[repr(u8)]
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SampleFormat {
    I16Interleaved = 1,
    F32Interleaved = 2,
    F32Planar = 3,
}

impl SampleFormat {
    /// Returns the explicit `u8` discriminant.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes a [`SampleFormat`] from its explicit `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(Self::I16Interleaved),
            2 => Some(Self::F32Interleaved),
            3 => Some(Self::F32Planar),
            _ => None,
        }
    }

    /// Size of one sample for one channel in bytes.
    #[inline]
    pub const fn bytes_per_sample(self) -> usize {
        match self {
            Self::I16Interleaved => 2,
            Self::F32Interleaved | Self::F32Planar => 4,
        }
    }
}

/// Audio stream parameters used to configure an [`AudioDecoder`] or [`AudioEncoder`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AudioFormat {
    pub sample_rate: u32,
    pub channels: u8,
    pub format: SampleFormat,
    pub layout: AudioLayout,
}

impl AudioFormat {
    /// Validates sample rate, channel count, and layout consistency.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `sample_rate == 0`, `channels == 0`, or a
    /// non-empty `layout` does not match `channels`.
    pub fn validate(&self) -> Result<(), MediaError> {
        if self.sample_rate == 0 {
            return Err(MediaError::InvalidConfig(
                "audio sample_rate must be non-zero, got 0".into(),
            ));
        }
        if self.channels == 0 {
            return Err(MediaError::InvalidConfig(
                "audio channels must be non-zero, got 0".into(),
            ));
        }
        if !self.layout.roles.is_empty() && self.layout.roles.len() != usize::from(self.channels) {
            return Err(MediaError::InvalidConfig(format!(
                "audio layout has {} roles but channels is {}",
                self.layout.roles.len(),
                self.channels
            )));
        }
        Ok(())
    }
}

/// Decoded or pre-encode block of PCM audio frames.
#[derive(Debug)]
pub struct PcmBlock {
    pub pts: Timestamp,
    pub sample_rate: u32,
    pub channels: u8,
    pub frames: u32,
    pub format: SampleFormat,
    pub data: MediaBuf,
}

/// Backend-neutral audio decoder driven by one owner at a time.
///
/// Refusal contract: if [`decode`](Self::decode) returns `Err((packet, err))`, `packet` is
/// returned untouched and no internal state was advanced for it.
pub trait AudioDecoder: Send {
    fn configure(&mut self, format: &AudioFormat) -> Result<(), MediaError>;

    fn decode(
        &mut self,
        packet: EncodedPacket,
        out: &mut Vec<PcmBlock>,
    ) -> Result<(), (EncodedPacket, MediaError)>;

    fn flush(&mut self, out: &mut Vec<PcmBlock>) -> Result<(), MediaError>;

    fn layout(&self) -> &AudioLayout;

    fn set_output_layout(&mut self, layout: AudioLayout) -> Result<(), MediaError>;
}

/// Backend-neutral audio encoder driven by one owner at a time.
///
/// Refusal contract: if [`encode`](Self::encode) returns `Err((block, err))`, `block` is
/// returned untouched and no internal state was advanced for it.
pub trait AudioEncoder: Send {
    fn configure(&mut self, format: &AudioFormat) -> Result<(), MediaError>;

    fn encode(
        &mut self,
        block: PcmBlock,
        out: &mut Vec<EncodedPacket>,
    ) -> Result<(), (PcmBlock, MediaError)>;

    fn flush(&mut self, out: &mut Vec<EncodedPacket>) -> Result<(), MediaError>;

    fn layout(&self) -> &AudioLayout;

    fn set_output_layout(&mut self, layout: AudioLayout) -> Result<(), MediaError>;
}
