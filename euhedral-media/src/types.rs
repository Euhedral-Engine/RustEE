//! Backend-neutral video codec, pixel format, colorimetry, timing, and packet value types.
//!
//! Thread safety: all value types in this module are `Send + Sync`.

use std::time::Duration;

use crate::buf::MediaBuf;
use crate::error::MediaError;

/// Compressed video coding standard.
///
/// Discriminants are explicit for stable encoding and round-trip through [`from_u8`](Self::from_u8)
/// and [`as_u8`](Self::as_u8).
#[repr(u8)]
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VideoCodec {
    H264 = 1,
    Hevc = 2,
    Av1 = 3,
    Vp9 = 4,
    Mpeg1 = 5,
    Mpeg2 = 6,
    Mpeg4 = 7,
    Vc1 = 8,
    Vp8 = 9,
    Jpeg = 10,
}

impl VideoCodec {
    /// Returns the explicit `u8` discriminant.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes a [`VideoCodec`] from its explicit `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(Self::H264),
            2 => Some(Self::Hevc),
            3 => Some(Self::Av1),
            4 => Some(Self::Vp9),
            5 => Some(Self::Mpeg1),
            6 => Some(Self::Mpeg2),
            7 => Some(Self::Mpeg4),
            8 => Some(Self::Vc1),
            9 => Some(Self::Vp8),
            10 => Some(Self::Jpeg),
            _ => None,
        }
    }
}

/// Uncompressed video surface pixel layout.
///
/// Discriminants are explicit for stable encoding and round-trip through [`from_u8`](Self::from_u8)
/// and [`as_u8`](Self::as_u8).
#[repr(u8)]
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PixelFormat {
    /// 8-bit 4:2:0 semi-planar Y + interleaved UV.
    Nv12 = 1,
    /// 10-bit (MSB-aligned in 16-bit words) 4:2:0 semi-planar Y + interleaved UV.
    P010 = 2,
    /// 8-bit packed RGBA (4 bytes per pixel, 1 plane).
    Rgba8 = 3,
    /// 8-bit packed BGRA (4 bytes per pixel, 1 plane).
    Bgra8 = 4,
    /// 8-bit 4:4:4 planar Y, U, V (3 planes).
    Yuv444P8 = 5,
    /// 10-bit (16-bit word per sample) 4:4:4 planar Y, U, V (3 planes).
    Yuv444P10 = 6,
    /// 10-bit packed 2:10:10:10 RGBA (A2B10G10R10 word-ordered, 4 bytes per pixel, 1 plane).
    Rgba10 = 7,
    /// 10-bit packed 2:10:10:10 BGRA (A2R10G10B10 word-ordered, 4 bytes per pixel, 1 plane).
    Bgra10 = 8,
    /// 8-bit 4:2:0 planar Y, U, V (3 planes, half-width and half-height U and V).
    Iyuv = 9,
    /// 12-bit (MSB-aligned in 16-bit words) 4:2:0 semi-planar Y + interleaved UV.
    P012 = 10,
    /// 12-bit (MSB-aligned in 16-bit words) 4:4:4 planar Y, U, V (3 planes).
    Yuv444P12 = 11,
    /// 8-bit 4:2:2 semi-planar Y + interleaved UV (UV plane has full height).
    Nv16 = 12,
    /// 10-bit (MSB-aligned in 16-bit words) 4:2:2 semi-planar Y + interleaved UV (UV plane has
    /// full height).
    P210 = 13,
}

impl PixelFormat {
    /// Returns the explicit `u8` discriminant.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    /// Decodes a [`PixelFormat`] from its explicit `u8` discriminant.
    #[inline]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(Self::Nv12),
            2 => Some(Self::P010),
            3 => Some(Self::Rgba8),
            4 => Some(Self::Bgra8),
            5 => Some(Self::Yuv444P8),
            6 => Some(Self::Yuv444P10),
            7 => Some(Self::Rgba10),
            8 => Some(Self::Bgra10),
            9 => Some(Self::Iyuv),
            10 => Some(Self::P012),
            11 => Some(Self::Yuv444P12),
            12 => Some(Self::Nv16),
            13 => Some(Self::P210),
            _ => None,
        }
    }

    /// Number of byte planes used by this pixel format (`1..=3`).
    #[inline]
    pub const fn plane_count(self) -> usize {
        match self {
            Self::Rgba8 | Self::Bgra8 | Self::Rgba10 | Self::Bgra10 => 1,
            Self::Nv12 | Self::P010 | Self::P012 | Self::Nv16 | Self::P210 => 2,
            Self::Yuv444P8 | Self::Yuv444P10 | Self::Yuv444P12 | Self::Iyuv => 3,
        }
    }

    /// Byte storage width needed for one component sample (`1` for 8-bit formats, `2` for 10-bit and
    /// 12-bit formats; packed 2:10:10:10 formats [`Rgba10`](Self::Rgba10) and [`Bgra10`](Self::Bgra10)
    /// occupy 4 bytes per pixel).
    #[inline]
    pub const fn bytes_per_sample(self) -> usize {
        match self {
            Self::Nv12 | Self::Nv16 | Self::Rgba8 | Self::Bgra8 | Self::Yuv444P8 | Self::Iyuv => 1,
            Self::P010
            | Self::P012
            | Self::P210
            | Self::Yuv444P10
            | Self::Yuv444P12
            | Self::Rgba10
            | Self::Bgra10 => 2,
        }
    }
}

/// ITU-T H.273 color description for a video stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ColorInfo {
    /// H.273 color primaries code point (e.g. `1` = BT.709, `9` = BT.2020).
    pub primaries: u8,
    /// H.273 transfer characteristics code point (e.g. `1` = BT.709, `16` = PQ, `18` = HLG).
    pub transfer: u8,
    /// H.273 matrix coefficients code point (e.g. `1` = BT.709, `9` = BT.2020 NCL).
    pub matrix: u8,
    /// `true` for full-range (`0..=255` in 8-bit), `false` for narrow/video range.
    pub full_range: bool,
    /// Nominal component bit depth (e.g. `8` or `10`).
    pub bit_depth: u8,
}

impl ColorInfo {
    /// Standard SDR ITU-R BT.709 narrow-range 8-bit color description.
    pub const BT709: Self = Self {
        primaries: 1,
        transfer: 1,
        matrix: 1,
        full_range: false,
        bit_depth: 8,
    };

    /// Returns `true` when `transfer` indicates an HDR transfer function (PQ = 16 or HLG = 18).
    #[inline]
    pub const fn is_hdr(&self) -> bool {
        matches!(self.transfer, 16 | 18)
    }
}

impl Default for ColorInfo {
    fn default() -> Self {
        Self::BT709
    }
}

/// Rational number `num / den` used for frame rates and timebases.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rational {
    pub num: u32,
    pub den: u32,
}

impl Rational {
    /// Constructs a rational `num / den`.
    #[inline]
    pub const fn new(num: u32, den: u32) -> Self {
        Self { num, den }
    }

    /// Converts `num / den` to `f64`, returning `0.0` when `den == 0`.
    #[inline]
    pub fn as_f64(&self) -> f64 {
        if self.den == 0 {
            return 0.0;
        }
        f64::from(self.num) / f64::from(self.den)
    }

    /// Interprets this rational as frames per second and returns the duration of one frame
    /// (`den / num` seconds, clamped to at least 1 ns for positive rates exceeding 1 GHz), or
    /// `None` if `num == 0` or `den == 0`.
    #[inline]
    pub fn frame_interval(&self) -> Option<Duration> {
        if self.num == 0 || self.den == 0 {
            return None;
        }
        let nanos = ((u128::from(self.den) * 1_000_000_000) / u128::from(self.num)).max(1);
        let secs = u64::try_from(nanos / 1_000_000_000).ok()?;
        let subsec_nanos = (nanos % 1_000_000_000) as u32;
        Some(Duration::new(secs, subsec_nanos))
    }
}

/// Media presentation or decode timestamp in caller-defined ticks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Timestamp(pub i64);

impl Timestamp {
    /// Constructs a timestamp from signed ticks.
    #[inline]
    pub const fn new(ticks: i64) -> Self {
        Self(ticks)
    }

    /// Returns the raw signed tick value.
    #[inline]
    pub const fn ticks(self) -> i64 {
        self.0
    }
}

/// Stream format describing compressed video input to a decoder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VideoFormat {
    pub codec: VideoCodec,
    pub width: u32,
    pub height: u32,
    pub rate: Rational,
    pub color: ColorInfo,
    pub pixel_format: PixelFormat,
    pub codec_config: Vec<u8>,
}

impl VideoFormat {
    /// Validates basic stream dimensions.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if `width == 0` or `height == 0`.
    pub fn validate(&self) -> Result<(), MediaError> {
        if self.width == 0 || self.height == 0 {
            return Err(MediaError::InvalidConfig(format!(
                "video dimensions must be non-zero, got {}x{}",
                self.width, self.height
            )));
        }
        Ok(())
    }
}

/// One compressed packet fed to a video or audio decoder.
#[derive(Debug)]
pub struct EncodedPacket {
    pub pts: Timestamp,
    pub dts: Timestamp,
    pub key: bool,
    pub data: MediaBuf,
}

/// One compressed video access unit emitted by an encoder.
#[derive(Debug)]
pub struct AccessUnit {
    pub pts: Timestamp,
    pub key: bool,
    pub data: MediaBuf,
}
