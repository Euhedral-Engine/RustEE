//! Codec-specific configuration and 4:2:2 refusal rules, run without a device.

use super::{configure_codec_specific, validate_422_config};
use crate::encode::{
    EncodeConfig, EncodePreset, EncodeTuning, MultiPassMode, RateControl, SplitFrameMode,
};
use crate::error::MediaError;
use crate::nvenc::ffi::{
    NV_ENC_AV1_PROFILE_MAIN_GUID, NV_ENC_H264_PROFILE_HIGH_422_GUID, NV_ENC_H264_PROFILE_HIGH_GUID,
    NV_ENC_HEVC_PROFILE_FREXT_GUID, NV_ENC_HEVC_PROFILE_MAIN_GUID, NV_ENC_HEVC_PROFILE_MAIN10_GUID,
    NvencConfigRaw, NvencGuid,
};
use crate::types::{ColorInfo, PixelFormat, Rational, VideoCodec};

fn profile_config(codec: VideoCodec, pixel_format: PixelFormat) -> EncodeConfig {
    EncodeConfig {
        codec,
        width: 64,
        height: 64,
        pixel_format,
        rate: Rational::new(30, 1),
        color: ColorInfo::BT709,
        preset: EncodePreset::P4,
        tuning: EncodeTuning::LowLatency,
        rate_control: RateControl::Cbr {
            bitrate_kbps: 1_000,
        },
        vbv_seconds: 0.25,
        gop_length: 30,
        b_frames: 0,
        repeat_headers_on_idr: true,
        split_frame: SplitFrameMode::Disabled,
        multipass: MultiPassMode::Disabled,
        bitstream_buffers: 2,
        intra_refresh: None,
    }
}

/// Runs the codec-specific configuration and returns the profile GUID, the chroma format idc and
/// the (input, output) bit depths it wrote.
fn configured_profile(
    codec: VideoCodec,
    pixel_format: PixelFormat,
) -> (NvencGuid, u32, (u32, u32)) {
    #[allow(unsafe_code)]
    // SAFETY: `NvencConfigRaw` is a C ABI struct of plain numerics and a zeroable union.
    let mut raw: NvencConfigRaw = unsafe { std::mem::zeroed() };
    configure_codec_specific(&mut raw, &profile_config(codec, pixel_format), 30)
        .expect("codec-specific configuration");
    #[allow(unsafe_code)]
    // SAFETY: the union member read is the one `configure_codec_specific` wrote for `codec`.
    let (chroma, depths) = unsafe {
        match codec {
            VideoCodec::H264 => {
                let h = &raw.encode_codec_config.h264;
                (h.chroma_format_idc, (h.input_bit_depth, h.output_bit_depth))
            }
            VideoCodec::Av1 => {
                let a = &raw.encode_codec_config.av1;
                (
                    (a.flags >> 7) & 0b11,
                    (a.input_bit_depth, a.output_bit_depth),
                )
            }
            _ => {
                let h = &raw.encode_codec_config.hevc;
                (
                    (h.flags >> 9) & 0b11,
                    (h.input_bit_depth, h.output_bit_depth),
                )
            }
        }
    };
    (raw.profile_guid, chroma, depths)
}

#[test]
fn nvenc_profile_guid_bytes_match_the_sdk_for_422() {
    let guid = NV_ENC_H264_PROFILE_HIGH_422_GUID;
    assert_eq!(guid.data1, 0xff32_42e9);
    assert_eq!(guid.data2, 0x613c);
    assert_eq!(guid.data3, 0x4295);
    assert_eq!(guid.data4, [0xa1, 0xe8, 0x2a, 0x7f, 0xe9, 0x4d, 0x81, 0x33]);
}

#[test]
fn nvenc_codec_configuration_picks_profile_chroma_and_depth_per_format() {
    let cases = [
        (
            VideoCodec::H264,
            PixelFormat::Nv12,
            NV_ENC_H264_PROFILE_HIGH_GUID,
            1,
            8,
        ),
        (
            VideoCodec::H264,
            PixelFormat::Nv16,
            NV_ENC_H264_PROFILE_HIGH_422_GUID,
            2,
            8,
        ),
        (
            VideoCodec::H264,
            PixelFormat::P210,
            NV_ENC_H264_PROFILE_HIGH_422_GUID,
            2,
            10,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::Nv12,
            NV_ENC_HEVC_PROFILE_MAIN_GUID,
            1,
            8,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::P010,
            NV_ENC_HEVC_PROFILE_MAIN10_GUID,
            1,
            10,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::Nv16,
            NV_ENC_HEVC_PROFILE_FREXT_GUID,
            2,
            8,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::P210,
            NV_ENC_HEVC_PROFILE_FREXT_GUID,
            2,
            10,
        ),
        (
            VideoCodec::Av1,
            PixelFormat::Nv12,
            NV_ENC_AV1_PROFILE_MAIN_GUID,
            1,
            8,
        ),
        (
            VideoCodec::Av1,
            PixelFormat::P010,
            NV_ENC_AV1_PROFILE_MAIN_GUID,
            1,
            10,
        ),
        (
            VideoCodec::Hevc,
            PixelFormat::Yuv444P8,
            NV_ENC_HEVC_PROFILE_FREXT_GUID,
            3,
            8,
        ),
    ];
    for (codec, format, guid, chroma, depth) in cases {
        let (got_guid, got_chroma, depths) = configured_profile(codec, format);
        assert!(got_guid == guid, "{codec:?} {format:?} profile GUID");
        assert_eq!(got_chroma, chroma, "{codec:?} {format:?} chroma format idc");
        assert_eq!(depths, (depth, depth), "{codec:?} {format:?} bit depths");
    }
}

#[test]
fn nvenc_422_refuses_odd_width_and_h264_lossless() {
    let mut config = profile_config(VideoCodec::H264, PixelFormat::Nv16);
    assert!(validate_422_config(&config).is_ok());
    config.width = 63;
    assert!(matches!(
        validate_422_config(&config),
        Err(MediaError::InvalidConfig(_))
    ));
    config.width = 64;
    for format in [PixelFormat::Nv16, PixelFormat::P210] {
        config.pixel_format = format;
        config.tuning = EncodeTuning::Lossless;
        assert!(
            matches!(
                validate_422_config(&config),
                Err(MediaError::Unsupported(_))
            ),
            "H.264 lossless {format:?} must be refused"
        );
    }
    config.codec = VideoCodec::Hevc;
    assert!(validate_422_config(&config).is_ok());
    let nv12 = EncodeConfig {
        tuning: EncodeTuning::Lossless,
        ..profile_config(VideoCodec::H264, PixelFormat::Nv12)
    };
    assert!(validate_422_config(&nv12).is_ok());
}
