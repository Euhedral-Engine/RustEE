use std::array::from_fn;

use euhedral_media::{
    BitstreamFraming, MediaError, OpenGopFilter, Timestamp, VideoCodec, Vp9FrameSlots, coded_size,
    vp9_drop_show_existing, vp9_frame_slots, vp9_superframe_sizes,
};

/// Helper for assembling exact bitstreams for SPS unit tests.
struct BitWriter {
    bytes: Vec<u8>,
    cur: u8,
    bits_used: u8,
}

impl BitWriter {
    fn new() -> Self {
        Self {
            bytes: Vec::new(),
            cur: 0,
            bits_used: 0,
        }
    }

    fn write_bit(&mut self, bit: u32) {
        self.cur = (self.cur << 1) | ((bit & 1) as u8);
        self.bits_used += 1;
        if self.bits_used == 8 {
            self.bytes.push(self.cur);
            self.cur = 0;
            self.bits_used = 0;
        }
    }

    fn write_bits(&mut self, value: u32, count: usize) {
        for shift in (0..count).rev() {
            self.write_bit((value >> shift) & 1);
        }
    }

    fn write_ue(&mut self, value: u32) {
        let code_num = value + 1;
        let bits = 32 - code_num.leading_zeros() as usize;
        let leading_zeros = bits - 1;
        for _ in 0..leading_zeros {
            self.write_bit(0);
        }
        self.write_bits(code_num, bits);
    }

    fn write_se_code(&mut self, code_num: u32) {
        self.write_ue(code_num);
    }

    fn finish(mut self) -> Vec<u8> {
        if self.bits_used > 0 {
            self.cur <<= 8 - self.bits_used;
            self.bytes.push(self.cur);
        }
        self.bytes
    }
}

fn escape_rbsp(rbsp: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(rbsp.len() + 4);
    let mut zeros = 0usize;
    for &b in rbsp {
        if zeros >= 2 && b <= 0x03 {
            out.push(0x03);
            zeros = 0;
        }
        out.push(b);
        if b == 0 {
            zeros += 1;
        } else {
            zeros = 0;
        }
    }
    out
}

fn build_h264_sps(
    profile_idc: u8,
    width_mbs: u32,
    height_map_units: u32,
    frame_mbs_only: bool,
) -> Vec<u8> {
    let mut w = BitWriter::new();
    w.write_bits(u32::from(profile_idc), 8);
    w.write_bits(0x00, 8); // constraint flags
    w.write_bits(40, 8); // level 4.0
    w.write_ue(0); // sps_id
    if profile_idc == 100 {
        w.write_ue(1); // chroma_format_idc = 4:2:0
        w.write_ue(0); // bit_depth_luma_minus8
        w.write_ue(0); // bit_depth_chroma_minus8
        w.write_bit(0); // qpprime_y_zero_transform_bypass
        w.write_bit(0); // seq_scaling_matrix_present_flag
    }
    w.write_ue(0); // log2_max_frame_num_minus4
    w.write_ue(0); // pic_order_cnt_type
    w.write_ue(0); // log2_max_pic_order_cnt_lsb_minus4
    w.write_ue(2); // max_num_ref_frames
    w.write_bit(0); // gaps_in_frame_num_allowed
    w.write_ue(width_mbs - 1);
    w.write_ue(height_map_units - 1);
    w.write_bit(u32::from(frame_mbs_only));
    let mut nal = vec![0x00, 0x00, 0x00, 0x01, 0x67];
    nal.extend(escape_rbsp(&w.finish()));
    nal
}

fn build_hevc_sps(width: u32, height: u32, max_sub_layers_minus1: u32) -> Vec<u8> {
    let mut w = BitWriter::new();
    w.write_bits(0, 4); // sps_video_parameter_set_id
    w.write_bits(max_sub_layers_minus1, 3);
    w.write_bit(1); // sps_temporal_id_nesting_flag
    // profile_tier_level general 88 bits (contains 0x00 0x00 0x00 sequences to test emulation prevention!)
    for _ in 0..11 {
        w.write_bits(0, 8);
    }
    w.write_bits(153, 8); // general_level_idc
    for _ in 0..max_sub_layers_minus1 {
        w.write_bit(0); // sub_layer_profile_present
        w.write_bit(1); // sub_layer_level_present
    }
    if max_sub_layers_minus1 > 0 {
        for _ in max_sub_layers_minus1..8 {
            w.write_bits(0, 2);
        }
    }
    for _ in 0..max_sub_layers_minus1 {
        w.write_bits(120, 8); // sub_layer_level_idc
    }
    w.write_ue(0); // sps_seq_parameter_set_id
    w.write_ue(1); // chroma_format_idc = 4:2:0
    w.write_ue(width);
    w.write_ue(height);
    // HEVC SPS NAL header: forbidden=0, nal_unit_type=33 (0x42), layer_id=0, tid=1
    let mut nal = vec![0x00, 0x00, 0x00, 0x01, 0x42, 0x01];
    nal.extend(escape_rbsp(&w.finish()));
    nal
}

#[test]
fn avcc_4byte_headers_and_in_place_conversion() {
    let sps = [0x67, 0x42, 0x00, 0x1E];
    let pps = [0x68, 0xCE, 0x3C, 0x80];
    let mut avcc = vec![
        1,
        0x42,
        0x00,
        0x1E,
        0xFF, // version=1, profile, compat, level, lengthSizeMinusOne=3 (4 bytes)
        0xE1, // numSps = 1
        0x00,
        sps.len() as u8,
    ];
    avcc.extend_from_slice(&sps);
    avcc.push(1); // numPps = 1
    avcc.extend_from_slice(&[0x00, pps.len() as u8]);
    avcc.extend_from_slice(&pps);

    let framing = BitstreamFraming::new(VideoCodec::H264, &avcc).expect("valid avcC");
    assert_eq!(framing.length_size(), Some(4));

    let mut expected_headers = vec![0, 0, 0, 1];
    expected_headers.extend_from_slice(&sps);
    expected_headers.extend_from_slice(&[0, 0, 0, 1]);
    expected_headers.extend_from_slice(&pps);
    assert_eq!(framing.headers(), expected_headers.as_slice());

    // Sample with two NAL units.
    let sample_bytes = [
        0, 0, 0, 3, 0x65, 0xAA, 0xBB, // IDR slice
        0, 0, 0, 2, 0x06, 0xCC, // SEI
    ];
    let expected_annex_b = [0, 0, 0, 1, 0x65, 0xAA, 0xBB, 0, 0, 0, 1, 0x06, 0xCC];

    let mut out = Vec::new();
    framing.sample(&sample_bytes, &mut out).expect("sample ok");
    assert_eq!(out, expected_annex_b);

    // 4-byte in-place conversion overwrites prefixes without touching scratch or reallocating.
    let mut in_place = sample_bytes.to_vec();
    let orig_ptr = in_place.as_ptr();
    let mut scratch = vec![0xDE, 0xAD];
    framing
        .sample_in_place(&mut in_place, &mut scratch)
        .expect("in-place ok");
    assert_eq!(in_place, expected_annex_b);
    assert_eq!(in_place.as_ptr(), orig_ptr);
    assert_eq!(scratch, vec![0xDE, 0xAD]);
}

#[test]
fn avcc_2byte_uses_scratch_for_in_place() {
    let avcc = [
        1, 0x42, 0x00, 0x1E, 0xFD, // lengthSizeMinusOne = 1 -> 2 bytes
        0xE0, // 0 SPS
        0x00, // 0 PPS
    ];
    let framing = BitstreamFraming::new(VideoCodec::H264, &avcc).expect("valid 2-byte avcC");
    assert_eq!(framing.length_size(), Some(2));

    let mut data = vec![0x00, 0x02, 0x41, 0x99, 0x00, 0x01, 0x06];
    let mut scratch = Vec::new();
    framing
        .sample_in_place(&mut data, &mut scratch)
        .expect("2-byte conversion ok");
    assert_eq!(data, vec![0, 0, 0, 1, 0x41, 0x99, 0, 0, 0, 1, 0x06]);
}

#[test]
fn hvcc_and_av1c_and_passthrough_framing() {
    let mut hvcc = vec![0u8; 23];
    hvcc[0] = 1; // version
    hvcc[21] = 0xFF; // 4-byte length
    hvcc[22] = 2; // 2 arrays
    // Array 0: VPS (1 NALU)
    hvcc.extend_from_slice(&[0x20, 0x00, 0x01, 0x00, 0x02, 0x40, 0x01]);
    // Array 1: SPS (1 NALU)
    hvcc.extend_from_slice(&[0x21, 0x00, 0x01, 0x00, 0x03, 0x42, 0x01, 0xAA]);

    let hevc = BitstreamFraming::new(VideoCodec::Hevc, &hvcc).expect("valid hvcC");
    assert_eq!(hevc.length_size(), Some(4));
    assert_eq!(
        hevc.headers(),
        &[0, 0, 0, 1, 0x40, 0x01, 0, 0, 0, 1, 0x42, 0x01, 0xAA]
    );

    // av1C: marker=1, version=1 -> 0x81, 3 more header bytes, then configOBUs.
    let av1c = [0x81, 0x04, 0x0C, 0x00, 0x0A, 0x0B, 0x0C];
    let av1 = BitstreamFraming::new(VideoCodec::Av1, &av1c).expect("valid av1C");
    assert_eq!(av1.length_size(), None);
    assert_eq!(av1.headers(), &[0x0A, 0x0B, 0x0C]);
    let mut out = Vec::new();
    av1.sample(&[0x12, 0x34], &mut out)
        .expect("av1 pass-through");
    assert_eq!(out, &[0x12, 0x34]);

    // Annex-B pass-through for H.264 and empty config for VP9.
    let annex_b = BitstreamFraming::new(VideoCodec::H264, &[0, 0, 1, 0x67, 0x42])
        .expect("annex-b pass-through");
    assert_eq!(annex_b.length_size(), None);
    assert_eq!(annex_b.headers(), &[0, 0, 1, 0x67, 0x42]);

    let vp9 = BitstreamFraming::new(VideoCodec::Vp9, &[]).expect("empty vp9");
    assert_eq!(vp9.length_size(), None);
    assert!(vp9.headers().is_empty());

    // Legacy and MJPEG codecs pass codec_config and samples through unchanged.
    for codec in [
        VideoCodec::Mpeg1,
        VideoCodec::Mpeg2,
        VideoCodec::Mpeg4,
        VideoCodec::Vc1,
        VideoCodec::Vp8,
        VideoCodec::Jpeg,
    ] {
        let cfg = [0x01, 0x02, 0x03, 0x04];
        let framing = BitstreamFraming::new(codec, &cfg).expect("pass-through framing");
        assert_eq!(framing.length_size(), None);
        assert_eq!(framing.headers(), &cfg);
        let mut buf = Vec::new();
        framing
            .sample(&[0xAA, 0xBB, 0xCC], &mut buf)
            .expect("pass-through sample");
        assert_eq!(buf, &[0xAA, 0xBB, 0xCC]);
    }
}

#[test]
fn malformed_configs_and_samples_are_refused_untouched() {
    // Truncated records and bad versions.
    assert!(matches!(
        BitstreamFraming::new(VideoCodec::H264, &[1, 0, 0]),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        BitstreamFraming::new(VideoCodec::H264, &[2, 0, 0, 0, 0xFF, 0, 0]),
        Err(MediaError::InvalidConfig(_))
    ));
    // Reserved 3-byte NAL length size (bits 10 => 2 + 1 = 3).
    assert!(matches!(
        BitstreamFraming::new(VideoCodec::H264, &[1, 0, 0, 0, 0xFE, 0, 0]),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        BitstreamFraming::new(VideoCodec::Hevc, &[1; 10]),
        Err(MediaError::InvalidConfig(_))
    ));
    assert!(matches!(
        BitstreamFraming::new(VideoCodec::Av1, &[0x01, 0, 0, 0]),
        Err(MediaError::InvalidConfig(_))
    ));

    // Malformed samples must fail and leave `data` untouched in `sample_in_place`.
    let avcc = [1, 0x42, 0x00, 0x1E, 0xFF, 0xE0, 0x00];
    let framing = BitstreamFraming::new(VideoCodec::H264, &avcc).expect("valid avcC");

    // First NAL valid, second NAL truncated -> first NAL's prefix must NOT be overwritten!
    let original = [0, 0, 0, 2, 0x65, 0x11, 0, 0, 0, 5, 0x41, 0x22];
    let mut data = original.to_vec();
    let mut scratch = Vec::new();
    let err = framing
        .sample_in_place(&mut data, &mut scratch)
        .unwrap_err();
    assert!(matches!(err, MediaError::Corrupt(_)));
    assert_eq!(data, original, "refused sample must remain untouched");

    // Zero-length NAL is rejected.
    let mut zero_nal = vec![0, 0, 0, 0];
    assert!(matches!(
        framing.sample_in_place(&mut zero_nal, &mut scratch),
        Err(MediaError::Corrupt(_))
    ));
    assert_eq!(zero_nal, vec![0, 0, 0, 0]);
}

#[test]
fn coded_size_parses_h264_and_hevc_sps_with_rbsp_unescaping() {
    // H.264 Baseline 1280x720 (80x45 macroblocks).
    let sps_720 = build_h264_sps(66, 80, 45, true);
    assert_eq!(coded_size(VideoCodec::H264, &sps_720), Some((1280, 720)));

    // H.264 High Profile 1920x1088 (120x68 macroblocks).
    let sps_1080 = build_h264_sps(100, 120, 68, true);
    assert_eq!(coded_size(VideoCodec::H264, &sps_1080), Some((1920, 1088)));

    // H.264 interlaced (frame_mbs_only_flag = 0 doubles map units): 1920x1088 from 34 map units.
    let sps_interlaced = build_h264_sps(66, 120, 34, false);
    assert_eq!(
        coded_size(VideoCodec::H264, &sps_interlaced),
        Some((1920, 1088))
    );

    // HEVC 3840x2160 with sub-layers and emulation prevention bytes inside profile_tier_level.
    let hevc_4k = build_hevc_sps(3840, 2160, 2);
    assert!(
        hevc_4k.windows(3).any(|w| w == [0x00, 0x00, 0x03]),
        "test fixture exercises RBSP emulation-prevention unescaping"
    );
    assert_eq!(coded_size(VideoCodec::Hevc, &hevc_4k), Some((3840, 2160)));

    // Non-H.264/HEVC codecs and non-SPS headers return None.
    assert_eq!(coded_size(VideoCodec::Av1, &hevc_4k), None);
    assert_eq!(coded_size(VideoCodec::Vp9, &sps_720), None);
    for codec in [
        VideoCodec::Mpeg1,
        VideoCodec::Mpeg2,
        VideoCodec::Mpeg4,
        VideoCodec::Vc1,
        VideoCodec::Vp8,
        VideoCodec::Jpeg,
    ] {
        assert_eq!(coded_size(codec, &sps_720), None);
        assert_eq!(coded_size(codec, &hevc_4k), None);
    }
    assert_eq!(
        coded_size(VideoCodec::H264, &[0, 0, 0, 1, 0x68, 0xCE]),
        None
    );
}

#[test]
fn open_gop_filter_handles_idr_cra_midstream_and_reset() {
    let mut filter = OpenGopFilter::new();

    // Non-key packets before the first key are dropped.
    assert!(filter.should_drop(false, Timestamp(50)));

    // Closed-GOP IDR start: no packets after key have pts < key_pts.
    assert!(!filter.should_drop(true, Timestamp(100)));
    assert!(!filter.should_drop(false, Timestamp(110)));
    assert!(!filter.should_drop(false, Timestamp(120)));

    // Reset simulates seek to an open-GOP CRA at pts=500 with leading B-frames at 480, 490.
    filter.reset();
    assert!(!filter.should_drop(true, Timestamp(500)));
    assert!(filter.should_drop(false, Timestamp(480)));
    assert!(filter.should_drop(false, Timestamp(490)));
    assert!(!filter.should_drop(false, Timestamp(500)));
    assert!(!filter.should_drop(false, Timestamp(510)));

    // Second key arrives -> transitions to PassThrough; mid-stream CRA leading frames are kept.
    assert!(!filter.should_drop(true, Timestamp(600)));
    assert!(!filter.should_drop(false, Timestamp(580)));
    assert!(!filter.should_drop(false, Timestamp(590)));

    // Another reset re-enables leading-picture filtering.
    filter.reset();
    assert!(!filter.should_drop(true, Timestamp(1000)));
    assert!(filter.should_drop(false, Timestamp(990)));
}

fn build_h264_high_sps_with_scaling_delta(delta_se_code: u32) -> Vec<u8> {
    let mut w = BitWriter::new();
    w.write_bits(100, 8); // High profile
    w.write_bits(0x00, 8);
    w.write_bits(40, 8);
    w.write_ue(0); // sps_id
    w.write_ue(1); // chroma_format_idc = 4:2:0
    w.write_ue(0); // bit_depth_luma_minus8
    w.write_ue(0); // bit_depth_chroma_minus8
    w.write_bit(0); // qpprime_y_zero_transform_bypass
    w.write_bit(1); // seq_scaling_matrix_present_flag = 1
    w.write_bit(1); // seq_scaling_list_present_flag[0] = 1 (4x4 list, 16 entries)
    w.write_se_code(delta_se_code);
    for _ in 1..16 {
        w.write_se_code(0);
    }
    for _ in 1..8 {
        w.write_bit(0); // remaining scaling lists absent
    }
    w.write_ue(0); // log2_max_frame_num_minus4
    w.write_ue(0); // pic_order_cnt_type
    w.write_ue(0); // log2_max_pic_order_cnt_lsb_minus4
    w.write_ue(2); // max_num_ref_frames
    w.write_bit(0); // gaps_in_frame_num_allowed
    w.write_ue(119); // 1920
    w.write_ue(67); // 1088
    w.write_bit(1); // frame_mbs_only_flag
    let mut nal = vec![0x00, 0x00, 0x00, 0x01, 0x67];
    nal.extend(escape_rbsp(&w.finish()));
    nal
}

#[test]
fn h264_sps_malformed_scaling_list_deltas_return_none_without_panicking() {
    // Valid delta_scale = +1 (se code 1 -> next_scale = 9 != 0, reads all 16 entries).
    let valid = build_h264_high_sps_with_scaling_delta(1);
    assert_eq!(coded_size(VideoCodec::H264, &valid), Some((1920, 1088)));

    // Extreme signed Exp-Golomb code corresponding to i32::MAX (se code = u32::MAX - 2).
    let extreme_pos = build_h264_high_sps_with_scaling_delta(u32::MAX - 2);
    assert_eq!(coded_size(VideoCodec::H264, &extreme_pos), None);

    // Out-of-range delta_scale = +128 (se code = 255).
    let over_pos = build_h264_high_sps_with_scaling_delta(255);
    assert_eq!(coded_size(VideoCodec::H264, &over_pos), None);

    // Out-of-range delta_scale = -129 (se code = 258).
    let under_neg = build_h264_high_sps_with_scaling_delta(258);
    assert_eq!(coded_size(VideoCodec::H264, &under_neg), None);
}

/// The start of a VP9 uncompressed header: frame marker, profile and its reserved bit.
fn vp9_header_start(w: &mut BitWriter, profile: u32) {
    w.write_bits(2, 2); // frame_marker
    w.write_bit(profile & 1);
    w.write_bit(profile >> 1);
    if profile == 3 {
        w.write_bit(0); // reserved_zero
    }
}

/// A VP9 frame header up to its refresh flags, padded with header bytes that are not read.
fn vp9_frame(profile: u32, kind: &str, refresh: u32) -> Vec<u8> {
    let mut w = BitWriter::new();
    vp9_header_start(&mut w, profile);
    w.write_bit(0); // show_existing_frame
    w.write_bit(u32::from(kind != "key")); // frame_type
    w.write_bit(u32::from(kind != "intra")); // show_frame
    w.write_bit(0); // error_resilient_mode
    match kind {
        "key" => w.write_bits(0x49_83_42, 24),
        "intra" => {
            w.write_bit(1); // intra_only
            w.write_bits(0, 2); // reset_frame_context
            w.write_bits(0x49_83_42, 24);
            if profile >= 2 {
                w.write_bit(0); // ten_or_twelve_bit
            }
            if profile > 0 {
                w.write_bits(1, 3); // color_space: BT.601
                w.write_bit(0); // color_range
                if profile == 1 || profile == 3 {
                    w.write_bits(0, 3); // subsampling_x, subsampling_y, reserved_zero
                }
            }
            w.write_bits(refresh, 8);
        }
        _ => {
            w.write_bits(0, 2); // reset_frame_context
            w.write_bits(refresh, 8);
        }
    }
    w.write_bits(0xA5, 8);
    w.finish()
}

#[test]
fn vp9_frame_slots_reads_each_frame_kind_in_every_profile() {
    for profile in 0..4 {
        assert_eq!(
            vp9_frame_slots(&vp9_frame(profile, "key", 0)),
            Some(Vp9FrameSlots::Refresh(0xFF)),
            "profile {profile} key frame"
        );
        assert_eq!(
            vp9_frame_slots(&vp9_frame(profile, "inter", 0b0100_0001)),
            Some(Vp9FrameSlots::Refresh(0b0100_0001)),
            "profile {profile} inter frame"
        );
        assert_eq!(
            vp9_frame_slots(&vp9_frame(profile, "intra", 0b1000_0010)),
            Some(Vp9FrameSlots::Refresh(0b1000_0010)),
            "profile {profile} intra-only frame"
        );
        let mut w = BitWriter::new();
        vp9_header_start(&mut w, profile);
        w.write_bit(1); // show_existing_frame
        w.write_bits(5, 3); // frame_to_show_map_idx
        assert_eq!(
            vp9_frame_slots(&w.finish()),
            Some(Vp9FrameSlots::ShowExisting(5)),
            "profile {profile} frame shown again"
        );
    }
}

#[test]
fn vp9_frame_slots_returns_none_for_a_short_or_foreign_header() {
    let inter = vp9_frame(1, "inter", 0x0F);
    for len in 0..3 {
        assert_eq!(
            vp9_frame_slots(&inter[..len]),
            None,
            "header cut to {len} bytes"
        );
    }
    let intra = vp9_frame(1, "intra", 0x0F);
    assert_eq!(
        vp9_frame_slots(&intra[..5]),
        None,
        "intra-only header cut before its flags"
    );
    let mut foreign = inter.clone();
    foreign[0] &= 0x3F; // frame_marker 0
    assert_eq!(vp9_frame_slots(&foreign), None, "no frame marker");
    let mut no_sync = vp9_frame(0, "key", 0);
    no_sync[2] ^= 0xFF;
    assert_eq!(
        vp9_frame_slots(&no_sync),
        None,
        "key frame without its sync code"
    );
}

/// A VP9 superframe of `sizes.len()` frames of those sizes, each size written in `bytes` bytes.
fn vp9_superframe(sizes: &[usize], bytes: usize) -> Vec<u8> {
    let marker = 0xC0 | u8::try_from(((bytes - 1) << 3) | (sizes.len() - 1)).expect("marker");
    let mut packet: Vec<u8> = sizes.iter().flat_map(|&size| vec![0x82; size]).collect();
    packet.push(marker);
    for &size in sizes {
        packet.extend_from_slice(&size.to_le_bytes()[..bytes]);
    }
    packet.push(marker);
    packet
}

#[test]
fn vp9_superframe_sizes_reads_every_size_width_and_frame_count() {
    for bytes in 1..=4 {
        for sizes in [vec![1], vec![200, 3], vec![5, 1, 7, 2, 9, 4, 6, 3]] {
            let packet = vp9_superframe(&sizes, bytes);
            assert_eq!(
                vp9_superframe_sizes(&packet).map(Iterator::collect::<Vec<_>>),
                Some(sizes.clone()),
                "{} frames with {bytes}-byte sizes",
                sizes.len()
            );
        }
    }
}

#[test]
fn vp9_superframe_sizes_returns_none_without_a_whole_index() {
    assert!(vp9_superframe_sizes(&[]).is_none(), "empty packet");
    assert!(
        vp9_superframe_sizes(&[0x88]).is_none(),
        "a one-byte frame shown again"
    );
    let packet = vp9_superframe(&[200, 3], 2);
    // The index alone is 6 bytes: cut into it, its first marker is lost or out of place.
    assert!(
        vp9_superframe_sizes(&packet[packet.len() - 5..]).is_none(),
        "index cut short"
    );
    let mut broken = packet.clone();
    let first_marker = broken.len() - 6;
    broken[first_marker] ^= 0x01;
    assert!(
        vp9_superframe_sizes(&broken).is_none(),
        "markers that differ"
    );
}

/// A VP9 superframe of `frames`, with `bytes`-byte sizes in its index.
fn vp9_superframe_of(frames: &[&[u8]], bytes: usize) -> Vec<u8> {
    let marker = 0xC0 | u8::try_from(((bytes - 1) << 3) | (frames.len() - 1)).expect("marker");
    let mut packet = frames.concat();
    packet.push(marker);
    for frame in frames {
        packet.extend_from_slice(&frame.len().to_le_bytes()[..bytes]);
    }
    packet.push(marker);
    packet
}

/// The frames of a superframe, what is left of it, and the slot its last frame shows again.
type DropCase<'a> = (Vec<&'a [u8]>, Vec<u8>, Option<u8>);

#[test]
fn vp9_drop_show_existing_keeps_every_other_frame_in_order() {
    let first = vp9_frame(0, "inter", 0x01);
    let second = vp9_frame(0, "intra", 0x02);
    let mut third = vp9_frame(0, "inter", 0x04);
    third.resize(300, 0x5A);
    let (first, second, third) = (first.as_slice(), second.as_slice(), third.as_slice());
    let shown_again: [[u8; 1]; 8] = from_fn(|slot| [0x88 | u8::try_from(slot).expect("slot")]);
    for bytes in 2..=4 {
        let cases: [DropCase; 5] = [
            (
                vec![first, &shown_again[3], second, third],
                vp9_superframe_of(&[first, second, third], bytes),
                None,
            ),
            (vec![&shown_again[5], second], second.to_vec(), None),
            (vec![second, &shown_again[2]], second.to_vec(), Some(2)),
            (
                vec![third, &shown_again[0], first, &shown_again[7]],
                vp9_superframe_of(&[third, first], bytes),
                Some(7),
            ),
            (vec![&shown_again[1], &shown_again[4]], Vec::new(), Some(4)),
        ];
        for (frames, expected, last_slot) in cases {
            let mut out = vec![0xEE; 3];
            assert_eq!(
                vp9_drop_show_existing(&vp9_superframe_of(&frames, bytes), &mut out),
                Some(last_slot),
                "{} frames with {bytes}-byte sizes",
                frames.len()
            );
            assert_eq!(
                out,
                expected,
                "{} frames with {bytes}-byte sizes",
                frames.len()
            );
        }
    }
}

#[test]
fn vp9_drop_show_existing_leaves_out_alone_without_a_frame_to_drop() {
    let inter = vp9_frame(0, "inter", 0x01);
    let key = vp9_frame(0, "key", 0);
    let shown_again = [0x8B];
    let mut overrun = vp9_superframe_of(&[&inter, &shown_again], 1);
    let first_size = overrun.len() - 3;
    overrun[first_size] = 0xFF;
    let packets: [(&str, Vec<u8>); 4] = [
        ("a lone frame shown again", shown_again.to_vec()),
        ("a lone frame", inter.clone()),
        (
            "no frame shown again",
            vp9_superframe_of(&[&inter, &key], 1),
        ),
        ("sizes that overrun the packet", overrun),
    ];
    for (case, packet) in packets {
        let mut out = vec![0xEE; 3];
        assert_eq!(vp9_drop_show_existing(&packet, &mut out), None, "{case}");
        assert_eq!(out, [0xEE; 3], "{case}: out is left alone");
    }
}
