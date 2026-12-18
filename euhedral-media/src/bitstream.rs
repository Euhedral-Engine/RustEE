//! Video bitstream framing (`avcC`, `hvcC`, `av1C`, Annex-B), SPS coded-size parsing, and
//! open-GOP leading-picture filtering.
//!
//! Thread safety: [`BitstreamFraming`] is immutable after construction (`Send + Sync`).
//! [`OpenGopFilter`] is plain single-owner state (`Send + Sync`, driven via `&mut self`).

use crate::error::MediaError;
use crate::types::{Timestamp, VideoCodec};

const ANNEX_B_START_CODE_4: [u8; 4] = [0x00, 0x00, 0x00, 0x01];

/// Parses codec configuration records (`avcC`, `hvcC`, `av1C`, or Annex-B) and converts
/// length-prefixed compressed samples into Annex-B byte streams.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitstreamFraming {
    length_size: Option<usize>,
    headers: Vec<u8>,
}

impl BitstreamFraming {
    /// Parses `codec_config` for `codec`.
    ///
    /// Empty configurations, pass-through codecs (`Vp9`, `Mpeg1`, `Mpeg2`, `Mpeg4`, `Vc1`, `Vp8`,
    /// `Jpeg`), and H.264/HEVC Annex-B parameter sets (starting with `0x000001` or `0x00000001`)
    /// pass samples through unchanged.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::InvalidConfig`] if an `avcC`, `hvcC`, or `av1C` record is truncated,
    /// has an unsupported version, or declares an invalid NAL length size.
    pub fn new(codec: VideoCodec, codec_config: &[u8]) -> Result<Self, MediaError> {
        if codec_config.is_empty() {
            return Ok(Self {
                length_size: None,
                headers: Vec::new(),
            });
        }

        match codec {
            VideoCodec::H264 => {
                if starts_with_annex_b(codec_config) {
                    Ok(Self {
                        length_size: None,
                        headers: codec_config.to_vec(),
                    })
                } else {
                    parse_avcc(codec_config)
                }
            }
            VideoCodec::Hevc => {
                if starts_with_annex_b(codec_config) {
                    Ok(Self {
                        length_size: None,
                        headers: codec_config.to_vec(),
                    })
                } else {
                    parse_hvcc(codec_config)
                }
            }
            VideoCodec::Av1 => parse_av1c(codec_config),
            VideoCodec::Vp9
            | VideoCodec::Mpeg1
            | VideoCodec::Mpeg2
            | VideoCodec::Mpeg4
            | VideoCodec::Vc1
            | VideoCodec::Vp8
            | VideoCodec::Jpeg => Ok(Self {
                length_size: None,
                headers: codec_config.to_vec(),
            }),
        }
    }

    /// NAL unit length-prefix size in bytes (`Some(1 | 2 | 4)`), or `None` for pass-through
    /// streams (Annex-B, AV1, VP9, legacy/MJPEG codecs, or empty config).
    #[inline]
    pub const fn length_size(&self) -> Option<usize> {
        self.length_size
    }

    /// Out-of-band codec headers (converted to Annex-B for `avcC`/`hvcC`, or config OBUs for
    /// `av1C`).
    #[inline]
    pub fn headers(&self) -> &[u8] {
        &self.headers
    }

    /// Converts one compressed sample from `data` into `out`, clearing `out` first.
    ///
    /// On error, `out` is left empty.
    ///
    /// # Errors
    ///
    /// Returns [`MediaError::Corrupt`] if `data` has a truncated length prefix, a zero-length NAL
    /// unit, or a NAL unit extending past the end of `data`.
    pub fn sample(&self, data: &[u8], out: &mut Vec<u8>) -> Result<(), MediaError> {
        out.clear();
        let Some(length_size) = self.length_size else {
            out.extend_from_slice(data);
            return Ok(());
        };
        validate_length_prefixed(data, length_size)?;
        let mut pos = 0;
        while pos < data.len() {
            let nal_len = read_be_len(&data[pos..pos + length_size]);
            pos += length_size;
            out.extend_from_slice(&ANNEX_B_START_CODE_4);
            out.extend_from_slice(&data[pos..pos + nal_len]);
            pos += nal_len;
        }
        Ok(())
    }

    /// Converts one compressed sample in `data` into Annex-B in place when possible.
    ///
    /// For 4-byte length prefixes, validates the full sample first and overwrites each 4-byte
    /// length prefix in place with `0x00000001` without touching `scratch`. For 1-byte or 2-byte
    /// prefixes, formats into `scratch` and swaps `data` with `scratch`.
    ///
    /// Refusal contract: if `data` is malformed, returns [`MediaError::Corrupt`] with `data`
    /// untouched.
    pub fn sample_in_place(
        &self,
        data: &mut Vec<u8>,
        scratch: &mut Vec<u8>,
    ) -> Result<(), MediaError> {
        let Some(length_size) = self.length_size else {
            return Ok(());
        };
        if length_size == 4 {
            validate_length_prefixed(data, 4)?;
            let mut pos = 0;
            while pos < data.len() {
                let nal_len = read_be_len(&data[pos..pos + 4]);
                data[pos..pos + 4].copy_from_slice(&ANNEX_B_START_CODE_4);
                pos += 4 + nal_len;
            }
            return Ok(());
        }
        self.sample(data, scratch)?;
        std::mem::swap(data, scratch);
        Ok(())
    }
}

#[inline]
fn starts_with_annex_b(data: &[u8]) -> bool {
    data.starts_with(&[0x00, 0x00, 0x01]) || data.starts_with(&ANNEX_B_START_CODE_4)
}

#[inline]
fn parse_length_size(byte: u8, record: &str) -> Result<usize, MediaError> {
    let len = usize::from(byte & 0x03) + 1;
    if len == 3 {
        return Err(MediaError::InvalidConfig(format!(
            "{record} declares reserved NAL length size 3"
        )));
    }
    Ok(len)
}

fn parse_avcc(data: &[u8]) -> Result<BitstreamFraming, MediaError> {
    if data.len() < 7 {
        return Err(MediaError::InvalidConfig(format!(
            "avcC record too short: expected at least 7 bytes, got {}",
            data.len()
        )));
    }
    if data[0] != 1 {
        return Err(MediaError::InvalidConfig(format!(
            "unsupported avcC configurationVersion {}",
            data[0]
        )));
    }
    let length_size = parse_length_size(data[4], "avcC")?;
    let mut headers = Vec::new();
    let mut pos = 5;

    let num_sps = usize::from(data[pos] & 0x1F);
    pos += 1;
    append_length_prefixed_nalus(data, &mut pos, num_sps, "avcC SPS", &mut headers)?;

    if pos >= data.len() {
        return Err(MediaError::InvalidConfig(
            "avcC record truncated before numOfPictureParameterSets".into(),
        ));
    }
    let num_pps = usize::from(data[pos]);
    pos += 1;
    append_length_prefixed_nalus(data, &mut pos, num_pps, "avcC PPS", &mut headers)?;

    Ok(BitstreamFraming {
        length_size: Some(length_size),
        headers,
    })
}

fn parse_hvcc(data: &[u8]) -> Result<BitstreamFraming, MediaError> {
    if data.len() < 23 {
        return Err(MediaError::InvalidConfig(format!(
            "hvcC record too short: expected at least 23 bytes, got {}",
            data.len()
        )));
    }
    if data[0] != 1 {
        return Err(MediaError::InvalidConfig(format!(
            "unsupported hvcC configurationVersion {}",
            data[0]
        )));
    }
    let length_size = parse_length_size(data[21], "hvcC")?;
    let num_arrays = usize::from(data[22]);
    let mut headers = Vec::new();
    let mut pos = 23;

    for _ in 0..num_arrays {
        if data.len().saturating_sub(pos) < 3 {
            return Err(MediaError::InvalidConfig(
                "hvcC record truncated inside array header".into(),
            ));
        }
        let num_nalus = usize::from(u16::from_be_bytes([data[pos + 1], data[pos + 2]]));
        pos += 3;
        append_length_prefixed_nalus(data, &mut pos, num_nalus, "hvcC NALU", &mut headers)?;
    }

    Ok(BitstreamFraming {
        length_size: Some(length_size),
        headers,
    })
}

fn parse_av1c(data: &[u8]) -> Result<BitstreamFraming, MediaError> {
    if data.len() < 4 {
        return Err(MediaError::InvalidConfig(format!(
            "av1C record too short: expected at least 4 bytes, got {}",
            data.len()
        )));
    }
    let marker = data[0] & 0x80;
    let version = data[0] & 0x7F;
    if marker == 0 || version != 1 {
        return Err(MediaError::InvalidConfig(format!(
            "invalid av1C header byte 0x{:02x} (expected marker=1, version=1)",
            data[0]
        )));
    }
    Ok(BitstreamFraming {
        length_size: None,
        headers: data[4..].to_vec(),
    })
}

fn append_length_prefixed_nalus(
    data: &[u8],
    pos: &mut usize,
    count: usize,
    label: &str,
    out: &mut Vec<u8>,
) -> Result<(), MediaError> {
    for _ in 0..count {
        if data.len().saturating_sub(*pos) < 2 {
            return Err(MediaError::InvalidConfig(format!(
                "{label} truncated before 2-byte length"
            )));
        }
        let nal_len = usize::from(u16::from_be_bytes([data[*pos], data[*pos + 1]]));
        *pos += 2;
        if nal_len == 0 || data.len().saturating_sub(*pos) < nal_len {
            return Err(MediaError::InvalidConfig(format!(
                "{label} length {nal_len} invalid for remaining {} bytes",
                data.len().saturating_sub(*pos)
            )));
        }
        out.extend_from_slice(&ANNEX_B_START_CODE_4);
        out.extend_from_slice(&data[*pos..*pos + nal_len]);
        *pos += nal_len;
    }
    Ok(())
}

fn validate_length_prefixed(data: &[u8], length_size: usize) -> Result<(), MediaError> {
    let mut pos = 0;
    while pos < data.len() {
        let remaining = data.len() - pos;
        if remaining < length_size {
            return Err(MediaError::Corrupt(format!(
                "truncated {length_size}-byte NAL length prefix with {remaining} bytes left"
            )));
        }
        let nal_len = read_be_len(&data[pos..pos + length_size]);
        pos += length_size;
        if nal_len == 0 {
            return Err(MediaError::Corrupt("zero-length NAL unit in sample".into()));
        }
        let payload_left = data.len() - pos;
        if nal_len > payload_left {
            return Err(MediaError::Corrupt(format!(
                "NAL length {nal_len} exceeds remaining {payload_left} sample bytes"
            )));
        }
        pos += nal_len;
    }
    Ok(())
}

#[inline]
fn read_be_len(bytes: &[u8]) -> usize {
    match bytes.len() {
        1 => usize::from(bytes[0]),
        2 => usize::from(u16::from_be_bytes([bytes[0], bytes[1]])),
        4 => u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as usize,
        _ => unreachable!("validated length_size is always 1, 2, or 4"),
    }
}

/// Parses the coded luma dimensions `(width, height)` from Annex-B H.264 or HEVC SPS headers.
///
/// Returns `None` for codecs without Annex-B SPS parsing (AV1, VP9, MPEG-1/2/4, VC-1, VP8, JPEG)
/// or if no valid SPS NAL unit is found.
pub fn coded_size(codec: VideoCodec, annex_b_headers: &[u8]) -> Option<(u32, u32)> {
    match codec {
        VideoCodec::H264 => {
            for nal in iter_annex_b_nalus(annex_b_headers) {
                if !nal.is_empty() && (nal[0] & 0x1F) == 7 {
                    let rbsp = unescape_rbsp(&nal[1..]);
                    if let Some(size) = parse_h264_sps_coded_size(&rbsp) {
                        return Some(size);
                    }
                }
            }
            None
        }
        VideoCodec::Hevc => {
            for nal in iter_annex_b_nalus(annex_b_headers) {
                if nal.len() >= 2 && ((nal[0] >> 1) & 0x3F) == 33 {
                    let rbsp = unescape_rbsp(&nal[2..]);
                    if let Some(size) = parse_hevc_sps_coded_size(&rbsp) {
                        return Some(size);
                    }
                }
            }
            None
        }
        VideoCodec::Av1
        | VideoCodec::Vp9
        | VideoCodec::Mpeg1
        | VideoCodec::Mpeg2
        | VideoCodec::Mpeg4
        | VideoCodec::Vc1
        | VideoCodec::Vp8
        | VideoCodec::Jpeg => None,
    }
}

fn iter_annex_b_nalus(data: &[u8]) -> Vec<&[u8]> {
    let mut nalus = Vec::new();
    let mut i = 0;
    let mut nal_start: Option<usize> = None;

    while i + 2 < data.len() {
        let start_code_len = if data[i] == 0 && data[i + 1] == 0 {
            if data[i + 2] == 1 {
                Some(3)
            } else if i + 3 < data.len() && data[i + 2] == 0 && data[i + 3] == 1 {
                Some(4)
            } else {
                None
            }
        } else {
            None
        };

        if let Some(sc_len) = start_code_len {
            if let Some(start) = nal_start {
                nalus.push(&data[start..i]);
            }
            i += sc_len;
            nal_start = Some(i);
        } else {
            i += 1;
        }
    }

    if let Some(start) = nal_start
        && start < data.len()
    {
        nalus.push(&data[start..]);
    }
    nalus
}

/// Returns the RBSP of an H.264 or HEVC NAL unit payload: `data` with its emulation prevention
/// bytes (a `0x03` after two zero bytes) removed.
#[must_use]
pub fn unescape_rbsp(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    let mut zero_run = 0usize;
    for &byte in data {
        if zero_run >= 2 && byte == 0x03 {
            zero_run = 0;
            continue;
        }
        out.push(byte);
        if byte == 0x00 {
            zero_run += 1;
        } else {
            zero_run = 0;
        }
    }
    out
}

/// Reads the bits of a byte slice, most significant bit first, with the Exp-Golomb codes of H.264
/// and HEVC. Every read returns `None` past the end of the data.
///
/// A plain value with no shared state: one owner reads it through `&mut self`.
#[derive(Clone, Debug)]
pub struct BitReader<'a> {
    data: &'a [u8],
    bit_pos: usize,
}

impl<'a> BitReader<'a> {
    /// Starts reading at the first bit of `data`.
    #[must_use]
    pub const fn new(data: &'a [u8]) -> Self {
        Self { data, bit_pos: 0 }
    }

    /// The number of bits read or skipped so far.
    #[must_use]
    pub const fn bit_position(&self) -> usize {
        self.bit_pos
    }

    /// Reads one bit.
    pub fn read_bit(&mut self) -> Option<u32> {
        let byte_idx = self.bit_pos >> 3;
        let bit_idx = 7 - (self.bit_pos & 7);
        let byte = *self.data.get(byte_idx)?;
        self.bit_pos += 1;
        Some(u32::from((byte >> bit_idx) & 1))
    }

    /// Reads `count` bits, at most 32, as an unsigned value.
    pub fn read_bits(&mut self, count: usize) -> Option<u32> {
        if count > 32 {
            return None;
        }
        let mut value = 0u32;
        for _ in 0..count {
            value = (value << 1) | self.read_bit()?;
        }
        Some(value)
    }

    /// Skips `count` bits.
    pub fn skip_bits(&mut self, count: usize) -> Option<()> {
        let end = self.bit_pos.checked_add(count)?;
        if end > self.data.len().checked_mul(8)? {
            return None;
        }
        self.bit_pos = end;
        Some(())
    }

    /// Reads an unsigned Exp-Golomb code (`ue(v)`).
    pub fn read_ue(&mut self) -> Option<u32> {
        let mut leading_zeros = 0usize;
        while self.read_bit()? == 0 {
            leading_zeros += 1;
            if leading_zeros > 31 {
                return None;
            }
        }
        if leading_zeros == 0 {
            return Some(0);
        }
        let suffix = self.read_bits(leading_zeros)?;
        let base = 1u32.checked_shl(leading_zeros as u32)?.checked_sub(1)?;
        base.checked_add(suffix)
    }

    /// Reads a signed Exp-Golomb code (`se(v)`).
    pub fn read_se(&mut self) -> Option<i32> {
        let code = self.read_ue()?;
        let mag = i32::try_from(code.div_ceil(2)).ok()?;
        if (code & 1) == 1 {
            Some(mag)
        } else {
            Some(-mag)
        }
    }
}

/// What a VP9 frame header does with the eight reference slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vp9FrameSlots {
    /// Shows the frame held in this slot (0 to 7) again and decodes nothing.
    ShowExisting(u8),
    /// Decodes a frame and stores it in each slot whose bit is set (bit `i` is slot `i`).
    Refresh(u8),
}

/// Reads the reference slot use from the uncompressed header at the start of one VP9 frame (not a
/// superframe index). Returns `None` when `frame` is not a VP9 frame header or ends inside the part
/// read.
#[must_use]
pub fn vp9_frame_slots(frame: &[u8]) -> Option<Vp9FrameSlots> {
    const SYNC_CODE: u32 = 0x49_83_42;
    const CS_RGB: u32 = 7;
    let mut bits = BitReader::new(frame);
    if bits.read_bits(2)? != 2 {
        return None;
    }
    let profile = bits.read_bit()? | bits.read_bit()? << 1;
    if profile == 3 && bits.read_bit()? != 0 {
        return None;
    }
    if bits.read_bit()? == 1 {
        let slot = bits.read_bits(3)?;
        return u8::try_from(slot).ok().map(Vp9FrameSlots::ShowExisting);
    }
    let key_frame = bits.read_bit()? == 0;
    let show_frame = bits.read_bit()? == 1;
    let error_resilient = bits.read_bit()? == 1;
    if key_frame {
        return (bits.read_bits(24)? == SYNC_CODE).then_some(Vp9FrameSlots::Refresh(0xFF));
    }
    let intra_only = !show_frame && bits.read_bit()? == 1;
    if !error_resilient {
        bits.skip_bits(2)?; // reset_frame_context
    }
    if intra_only {
        if bits.read_bits(24)? != SYNC_CODE {
            return None;
        }
        if profile > 0 {
            if profile >= 2 {
                bits.skip_bits(1)?; // ten_or_twelve_bit
            }
            let color_space = bits.read_bits(3)?;
            let odd_profile = profile == 1 || profile == 3;
            if color_space != CS_RGB {
                // color_range, then subsampling_x, subsampling_y and a reserved bit.
                bits.skip_bits(if odd_profile { 4 } else { 1 })?;
            } else if odd_profile {
                bits.skip_bits(1)?; // reserved_zero
            }
        }
    }
    let refresh = bits.read_bits(8)?;
    u8::try_from(refresh).ok().map(Vp9FrameSlots::Refresh)
}

/// The sizes of the frames in a VP9 superframe, read from the index at its end; `None` when
/// `packet` ends in no superframe index.
#[must_use]
pub fn vp9_superframe_sizes(packet: &[u8]) -> Option<impl Iterator<Item = usize> + '_> {
    let marker = *packet.last()?;
    if marker & 0xE0 != 0xC0 {
        return None;
    }
    let frames = usize::from(marker & 0x07) + 1;
    let bytes = usize::from((marker >> 3) & 0x03) + 1;
    let index = packet.len().checked_sub(2 + bytes * frames)?;
    if packet[index] != marker {
        return None;
    }
    Some(
        packet[index + 1..packet.len() - 1]
            .chunks_exact(bytes)
            .map(|size| {
                size.iter()
                    .rev()
                    .fold(0, |acc, &byte| (acc << 8) | usize::from(byte))
            }),
    )
}

/// Writes the VP9 superframe `packet` to `out` without its frames that show a slot again: as a
/// superframe when several frames are left, as one frame when one is, and empty when none is.
/// Returns the slot the last frame shows again, or `Some(None)` when the last frame decodes one.
/// Returns `None` and leaves `out` alone when `packet` has no superframe index, its frames overrun
/// it, or none of them shows a slot again.
#[must_use]
pub fn vp9_drop_show_existing(packet: &[u8], out: &mut Vec<u8>) -> Option<Option<u8>> {
    let sizes = vp9_superframe_sizes(packet)?;
    let marker = packet[packet.len() - 1];
    let bytes = usize::from((marker >> 3) & 0x03) + 1;
    let frames = usize::from(marker & 0x07) + 1;
    let body = &packet[..packet.len() - 2 - bytes * frames];
    let mut kept = [(0, 0); 8];
    let mut kept_count = 0;
    let mut last_slot = None;
    let mut start = 0_usize;
    for size in sizes {
        let frame = body.get(start..start.checked_add(size)?)?;
        last_slot = match vp9_frame_slots(frame) {
            Some(Vp9FrameSlots::ShowExisting(slot)) => Some(slot),
            _ => {
                kept[kept_count] = (start, size);
                kept_count += 1;
                None
            }
        };
        start += size;
    }
    if kept_count == frames {
        return None;
    }
    out.clear();
    for &(start, size) in &kept[..kept_count] {
        out.extend_from_slice(&body[start..start + size]);
    }
    if kept_count > 1 {
        // `kept_count` is 2 to 7 here, so the frame count fits the marker's three bits.
        let new_marker = (marker & 0xF8) | (kept_count - 1) as u8;
        out.push(new_marker);
        for &(_, size) in &kept[..kept_count] {
            out.extend_from_slice(&size.to_le_bytes()[..bytes]);
        }
        out.push(new_marker);
    }
    Some(last_slot)
}

fn parse_h264_sps_coded_size(rbsp: &[u8]) -> Option<(u32, u32)> {
    let mut bits = BitReader::new(rbsp);
    let profile_idc = bits.read_bits(8)?;
    let _constraint_flags = bits.read_bits(8)?;
    let _level_idc = bits.read_bits(8)?;
    let _sps_id = bits.read_ue()?;

    let is_high_profile = matches!(
        profile_idc,
        100 | 110 | 122 | 244 | 44 | 83 | 86 | 118 | 128 | 138 | 139 | 134 | 135
    );
    if is_high_profile {
        let chroma_format_idc = bits.read_ue()?;
        if chroma_format_idc == 3 {
            let _separate_colour_plane_flag = bits.read_bit()?;
        }
        let _bit_depth_luma_minus8 = bits.read_ue()?;
        let _bit_depth_chroma_minus8 = bits.read_ue()?;
        let _qpprime_y_zero_transform_bypass = bits.read_bit()?;
        let seq_scaling_matrix_present = bits.read_bit()?;
        if seq_scaling_matrix_present == 1 {
            let list_count = if chroma_format_idc != 3 { 8 } else { 12 };
            for i in 0..list_count {
                if bits.read_bit()? == 1 {
                    let size = if i < 6 { 16 } else { 64 };
                    skip_h264_scaling_list(&mut bits, size)?;
                }
            }
        }
    }

    let _log2_max_frame_num_minus4 = bits.read_ue()?;
    let pic_order_cnt_type = bits.read_ue()?;
    match pic_order_cnt_type {
        0 => {
            let _log2_max_pic_order_cnt_lsb_minus4 = bits.read_ue()?;
        }
        1 => {
            let _delta_pic_order_always_zero_flag = bits.read_bit()?;
            let _offset_for_non_ref_pic = bits.read_se()?;
            let _offset_for_top_to_bottom_field = bits.read_se()?;
            let cycle_len = bits.read_ue()?;
            if cycle_len > 255 {
                return None;
            }
            for _ in 0..cycle_len {
                let _offset = bits.read_se()?;
            }
        }
        2 => {}
        _ => return None,
    }

    let _max_num_ref_frames = bits.read_ue()?;
    let _gaps_in_frame_num_allowed = bits.read_bit()?;
    let pic_width_in_mbs_minus1 = bits.read_ue()?;
    let pic_height_in_map_units_minus1 = bits.read_ue()?;
    let frame_mbs_only_flag = bits.read_bit()?;

    let width = pic_width_in_mbs_minus1.checked_add(1)?.checked_mul(16)?;
    let height_units = pic_height_in_map_units_minus1.checked_add(1)?;
    let height = (2u32 - frame_mbs_only_flag)
        .checked_mul(height_units)?
        .checked_mul(16)?;
    if width == 0 || height == 0 {
        return None;
    }
    Some((width, height))
}

fn skip_h264_scaling_list(bits: &mut BitReader<'_>, size: usize) -> Option<()> {
    let mut last_scale = 8i32;
    let mut next_scale = 8i32;
    for _ in 0..size {
        if next_scale != 0 {
            let delta = bits.read_se()?;
            if !(-128..=127).contains(&delta) {
                return None;
            }
            next_scale = (i64::from(last_scale) + i64::from(delta)).rem_euclid(256) as i32;
        }
        if next_scale != 0 {
            last_scale = next_scale;
        }
    }
    Some(())
}

fn parse_hevc_sps_coded_size(rbsp: &[u8]) -> Option<(u32, u32)> {
    let mut bits = BitReader::new(rbsp);
    let _sps_vps_id = bits.read_bits(4)?;
    let max_sub_layers_minus1 = bits.read_bits(3)? as usize;
    let _temporal_id_nesting = bits.read_bit()?;

    // profile_tier_level(1, max_sub_layers_minus1)
    bits.skip_bits(88)?;
    let _general_level_idc = bits.read_bits(8)?;

    let mut sub_profile_present = [false; 7];
    let mut sub_level_present = [false; 7];
    for i in 0..max_sub_layers_minus1 {
        sub_profile_present[i] = bits.read_bit()? == 1;
        sub_level_present[i] = bits.read_bit()? == 1;
    }
    if max_sub_layers_minus1 > 0 {
        bits.skip_bits((8 - max_sub_layers_minus1) * 2)?;
    }
    for i in 0..max_sub_layers_minus1 {
        if sub_profile_present[i] {
            bits.skip_bits(88)?;
        }
        if sub_level_present[i] {
            bits.skip_bits(8)?;
        }
    }

    let _sps_id = bits.read_ue()?;
    let chroma_format_idc = bits.read_ue()?;
    if chroma_format_idc == 3 {
        let _separate_colour_plane_flag = bits.read_bit()?;
    }
    let width = bits.read_ue()?;
    let height = bits.read_ue()?;
    if width == 0 || height == 0 {
        return None;
    }
    Some((width, height))
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum OpenGopState {
    #[default]
    AwaitingFirstKey,
    FilteringLeading {
        first_key_pts: Timestamp,
    },
    PassThrough,
}

/// Drops undecodable open-GOP leading pictures after start or [`reset`](Self::reset).
///
/// Before the first key picture arrives, non-key packets are dropped. After the first key picture
/// at `first_key_pts`, non-key packets with `pts < first_key_pts` are dropped until the second key
/// picture arrives; mid-stream CRAs afterward pass every packet through untouched.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OpenGopFilter {
    state: OpenGopState,
}

impl OpenGopFilter {
    /// Creates a new filter waiting for the initial key picture.
    #[inline]
    pub const fn new() -> Self {
        Self {
            state: OpenGopState::AwaitingFirstKey,
        }
    }

    /// Resets the filter after a seek or decoder flush.
    #[inline]
    pub fn reset(&mut self) {
        self.state = OpenGopState::AwaitingFirstKey;
    }

    /// Queries whether a packet with `(key, pts)` should be dropped without advancing filter state.
    #[inline]
    pub const fn would_drop(&self, key: bool, pts: Timestamp) -> bool {
        match self.state {
            OpenGopState::AwaitingFirstKey => !key,
            OpenGopState::FilteringLeading { first_key_pts } => !key && pts.0 < first_key_pts.0,
            OpenGopState::PassThrough => false,
        }
    }

    /// Advances filter state after a non-dropped packet `(key, pts)` has been accepted downstream.
    #[inline]
    pub fn observe_accepted(&mut self, key: bool, pts: Timestamp) {
        match self.state {
            OpenGopState::AwaitingFirstKey if key => {
                self.state = OpenGopState::FilteringLeading { first_key_pts: pts };
            }
            OpenGopState::FilteringLeading { .. } if key => {
                self.state = OpenGopState::PassThrough;
            }
            _ => {}
        }
    }

    /// Evaluates and updates the filter for one incoming packet `(key, pts)`, returning `true` if
    /// the packet should be dropped.
    #[inline]
    pub fn should_drop(&mut self, key: bool, pts: Timestamp) -> bool {
        if self.would_drop(key, pts) {
            return true;
        }
        self.observe_accepted(key, pts);
        false
    }
}
