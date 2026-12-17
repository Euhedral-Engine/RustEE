//! Conversion between a [`PcmBlock`]'s bytes and planar `f32` samples, shared by the audio stages.
//!
//! Thread safety: free functions over value types.

use crate::audio::{PcmBlock, SampleFormat};
use crate::buf::MediaBuf;
use crate::error::MediaError;

/// Samples of one block: channel `c` is `data[c * frames..(c + 1) * frames]`, full scale is `1.0`.
pub(crate) fn unpack(block: &PcmBlock) -> Result<Vec<f32>, MediaError> {
    let channels = usize::from(block.channels);
    let frames = block.frames as usize;
    let bytes = block.data.as_slice();
    let expected = channels * frames * block.format.bytes_per_sample();
    if bytes.len() != expected {
        return Err(MediaError::InvalidConfig(format!(
            "pcm block holds {} bytes, but {frames} frames of {channels} channels need {expected}",
            bytes.len()
        )));
    }
    let mut out = vec![0.0f32; channels * frames];
    match block.format {
        SampleFormat::I16Interleaved => {
            for (i, pair) in bytes.chunks_exact(2).enumerate() {
                let v = f32::from(i16::from_le_bytes([pair[0], pair[1]])) / 32768.0;
                out[(i % channels) * frames + i / channels] = v;
            }
        }
        SampleFormat::F32Interleaved => {
            for (i, quad) in bytes.chunks_exact(4).enumerate() {
                let v = f32::from_le_bytes([quad[0], quad[1], quad[2], quad[3]]);
                out[(i % channels) * frames + i / channels] = v;
            }
        }
        SampleFormat::F32Planar => {
            for (dst, quad) in out.iter_mut().zip(bytes.chunks_exact(4)) {
                *dst = f32::from_le_bytes([quad[0], quad[1], quad[2], quad[3]]);
            }
        }
    }
    Ok(out)
}

/// The bytes of `planar` (layout as [`unpack`]) in `format`; 16-bit output rounds and saturates.
pub(crate) fn pack(
    format: SampleFormat,
    planar: &[f32],
    channels: usize,
    frames: usize,
) -> MediaBuf {
    let mut out = Vec::with_capacity(planar.len() * format.bytes_per_sample());
    match format {
        SampleFormat::I16Interleaved => {
            for f in 0..frames {
                for c in 0..channels {
                    out.extend_from_slice(&to_i16(planar[c * frames + f]).to_le_bytes());
                }
            }
        }
        SampleFormat::F32Interleaved => {
            for f in 0..frames {
                for c in 0..channels {
                    out.extend_from_slice(&planar[c * frames + f].to_le_bytes());
                }
            }
        }
        SampleFormat::F32Planar => {
            for v in planar {
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
    }
    MediaBuf::from_vec(out)
}

/// Rounds and saturates a full-scale-`1.0` sample to 16 bits.
#[inline]
pub(crate) fn to_i16(v: f32) -> i16 {
    (v * 32768.0).round().clamp(-32768.0, 32767.0) as i16
}
