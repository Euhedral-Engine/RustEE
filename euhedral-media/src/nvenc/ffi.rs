//! Runtime-loaded NVIDIA Video Codec SDK (`libnvidia-encode` / `nvEncodeAPI64.dll`) FFI bindings
//! and ABI structures targeting NVENC API 13.0.
//!
//! Uses `euhedral_memory::cuda::loader::Library` to load the driver library at runtime without
//! link-time SDK dependencies.

use std::ffi::{CStr, c_char, c_int, c_uint, c_void};
use std::fmt;
use std::ptr;
use std::sync::{Arc, OnceLock};

use euhedral_data_structures::sync::{HotScope, LifecycleMutex};
use euhedral_memory::cuda::loader::Library;

use crate::encode::{EncodePreset, EncodeTuning, MultiPassMode, SplitFrameMode};
use crate::error::MediaError;
use crate::types::{PixelFormat, VideoCodec};

/// Dynamic library name loaded for NVENC: `libnvidia-encode.so.1` on Unix, `nvEncodeAPI64.dll` on
/// Windows.
pub const NVENCODE_LIBRARY: &str = if cfg!(windows) {
    "nvEncodeAPI64.dll"
} else {
    "libnvidia-encode.so.1"
};

pub(crate) const NVENCAPI_MAJOR_VERSION: u32 = 13;
pub(crate) const NVENCAPI_MINOR_VERSION: u32 = 0;
pub(crate) const NVENCAPI_VERSION: u32 = NVENCAPI_MAJOR_VERSION | (NVENCAPI_MINOR_VERSION << 24);
pub(crate) const NVENCAPI_MIN_DRIVER_VERSION: u32 =
    (NVENCAPI_MAJOR_VERSION << 4) | NVENCAPI_MINOR_VERSION;

pub(crate) const fn nvenc_struct_version(ver: u32) -> u32 {
    NVENCAPI_VERSION | (ver << 16) | (0x7 << 28)
}

pub(crate) const fn nvenc_struct_version_v2(ver: u32) -> u32 {
    nvenc_struct_version(ver) | (1u32 << 31)
}

pub(crate) const NV_ENCODE_API_FUNCTION_LIST_VER: u32 = nvenc_struct_version(2);
pub(crate) const NV_ENC_OPEN_ENCODE_SESSION_EX_PARAMS_VER: u32 = nvenc_struct_version(1);
pub(crate) const NV_ENC_PRESET_CONFIG_VER: u32 = nvenc_struct_version_v2(5);
pub(crate) const NV_ENC_CONFIG_VER: u32 = nvenc_struct_version_v2(9);
pub(crate) const NV_ENC_INITIALIZE_PARAMS_VER: u32 = nvenc_struct_version_v2(7);
pub(crate) const NV_ENC_RECONFIGURE_PARAMS_VER: u32 = nvenc_struct_version_v2(2);
pub(crate) const NV_ENC_RC_PARAMS_VER: u32 = nvenc_struct_version(1);
pub(crate) const NV_ENC_PIC_PARAMS_VER: u32 = nvenc_struct_version_v2(7);
pub(crate) const NV_ENC_LOCK_BITSTREAM_VER: u32 = nvenc_struct_version_v2(2);
pub(crate) const NV_ENC_CREATE_BITSTREAM_BUFFER_VER: u32 = nvenc_struct_version(1);
pub(crate) const NV_ENC_REGISTER_RESOURCE_VER: u32 = nvenc_struct_version(5);
pub(crate) const NV_ENC_MAP_INPUT_RESOURCE_VER: u32 = nvenc_struct_version(4);
pub(crate) const NV_ENC_SEQUENCE_PARAM_PAYLOAD_VER: u32 = nvenc_struct_version(1);
pub(crate) const NV_ENC_CAPS_PARAM_VER: u32 = nvenc_struct_version(1);

pub(crate) const NVENC_INFINITE_GOPLENGTH: u32 = u32::MAX;

pub(crate) type NvencStatus = c_int;

// `NVENCSTATUS` discriminants from `nvEncodeAPI.h`.
pub(crate) const NV_ENC_SUCCESS: NvencStatus = 0;
pub(crate) const NV_ENC_ERR_NO_ENCODE_DEVICE: NvencStatus = 1;
pub(crate) const NV_ENC_ERR_UNSUPPORTED_DEVICE: NvencStatus = 2;
pub(crate) const NV_ENC_ERR_INVALID_ENCODERDEVICE: NvencStatus = 3;
pub(crate) const NV_ENC_ERR_INVALID_DEVICE: NvencStatus = 4;
pub(crate) const NV_ENC_ERR_DEVICE_NOT_EXIST: NvencStatus = 5;
pub(crate) const NV_ENC_ERR_INVALID_PTR: NvencStatus = 6;
pub(crate) const NV_ENC_ERR_INVALID_EVENT: NvencStatus = 7;
pub(crate) const NV_ENC_ERR_INVALID_PARAM: NvencStatus = 8;
pub(crate) const NV_ENC_ERR_INVALID_CALL: NvencStatus = 9;
pub(crate) const NV_ENC_ERR_OUT_OF_MEMORY: NvencStatus = 10;
pub(crate) const NV_ENC_ERR_ENCODER_NOT_INITIALIZED: NvencStatus = 11;
pub(crate) const NV_ENC_ERR_UNSUPPORTED_PARAM: NvencStatus = 12;
pub(crate) const NV_ENC_ERR_LOCK_BUSY: NvencStatus = 13;
pub(crate) const NV_ENC_ERR_NOT_ENOUGH_BUFFER: NvencStatus = 14;
pub(crate) const NV_ENC_ERR_INVALID_VERSION: NvencStatus = 15;
pub(crate) const NV_ENC_ERR_MAP_FAILED: NvencStatus = 16;
pub(crate) const NV_ENC_ERR_NEED_MORE_INPUT: NvencStatus = 17;
pub(crate) const NV_ENC_ERR_ENCODER_BUSY: NvencStatus = 18;
pub(crate) const NV_ENC_ERR_EVENT_NOT_REGISTERD: NvencStatus = 19;
pub(crate) const NV_ENC_ERR_GENERIC: NvencStatus = 20;
pub(crate) const NV_ENC_ERR_INCOMPATIBLE_CLIENT_KEY: NvencStatus = 21;
pub(crate) const NV_ENC_ERR_UNIMPLEMENTED: NvencStatus = 22;
pub(crate) const NV_ENC_ERR_RESOURCE_REGISTER_FAILED: NvencStatus = 23;
pub(crate) const NV_ENC_ERR_RESOURCE_NOT_REGISTERED: NvencStatus = 24;
pub(crate) const NV_ENC_ERR_RESOURCE_NOT_MAPPED: NvencStatus = 25;
pub(crate) const NV_ENC_ERR_NEED_MORE_OUTPUT: NvencStatus = 26;

/// Returns `true` when `status` indicates the underlying NVENC device or context has been lost.
#[inline]
pub(crate) const fn is_nvenc_device_fault(status: NvencStatus) -> bool {
    matches!(
        status,
        NV_ENC_ERR_NO_ENCODE_DEVICE
            | NV_ENC_ERR_INVALID_ENCODERDEVICE
            | NV_ENC_ERR_INVALID_DEVICE
            | NV_ENC_ERR_DEVICE_NOT_EXIST
    )
}

/// Human-readable name of an `NVENCSTATUS` code.
pub(crate) const fn status_name(status: NvencStatus) -> &'static str {
    match status {
        NV_ENC_SUCCESS => "NV_ENC_SUCCESS",
        NV_ENC_ERR_NO_ENCODE_DEVICE => "NV_ENC_ERR_NO_ENCODE_DEVICE",
        NV_ENC_ERR_UNSUPPORTED_DEVICE => "NV_ENC_ERR_UNSUPPORTED_DEVICE",
        NV_ENC_ERR_INVALID_ENCODERDEVICE => "NV_ENC_ERR_INVALID_ENCODERDEVICE",
        NV_ENC_ERR_INVALID_DEVICE => "NV_ENC_ERR_INVALID_DEVICE",
        NV_ENC_ERR_DEVICE_NOT_EXIST => "NV_ENC_ERR_DEVICE_NOT_EXIST",
        NV_ENC_ERR_INVALID_PTR => "NV_ENC_ERR_INVALID_PTR",
        NV_ENC_ERR_INVALID_EVENT => "NV_ENC_ERR_INVALID_EVENT",
        NV_ENC_ERR_INVALID_PARAM => "NV_ENC_ERR_INVALID_PARAM",
        NV_ENC_ERR_INVALID_CALL => "NV_ENC_ERR_INVALID_CALL",
        NV_ENC_ERR_OUT_OF_MEMORY => "NV_ENC_ERR_OUT_OF_MEMORY",
        NV_ENC_ERR_ENCODER_NOT_INITIALIZED => "NV_ENC_ERR_ENCODER_NOT_INITIALIZED",
        NV_ENC_ERR_UNSUPPORTED_PARAM => "NV_ENC_ERR_UNSUPPORTED_PARAM",
        NV_ENC_ERR_LOCK_BUSY => "NV_ENC_ERR_LOCK_BUSY",
        NV_ENC_ERR_NOT_ENOUGH_BUFFER => "NV_ENC_ERR_NOT_ENOUGH_BUFFER",
        NV_ENC_ERR_INVALID_VERSION => "NV_ENC_ERR_INVALID_VERSION",
        NV_ENC_ERR_MAP_FAILED => "NV_ENC_ERR_MAP_FAILED",
        NV_ENC_ERR_NEED_MORE_INPUT => "NV_ENC_ERR_NEED_MORE_INPUT",
        NV_ENC_ERR_ENCODER_BUSY => "NV_ENC_ERR_ENCODER_BUSY",
        NV_ENC_ERR_EVENT_NOT_REGISTERD => "NV_ENC_ERR_EVENT_NOT_REGISTERD",
        NV_ENC_ERR_GENERIC => "NV_ENC_ERR_GENERIC",
        NV_ENC_ERR_INCOMPATIBLE_CLIENT_KEY => "NV_ENC_ERR_INCOMPATIBLE_CLIENT_KEY",
        NV_ENC_ERR_UNIMPLEMENTED => "NV_ENC_ERR_UNIMPLEMENTED",
        NV_ENC_ERR_RESOURCE_REGISTER_FAILED => "NV_ENC_ERR_RESOURCE_REGISTER_FAILED",
        NV_ENC_ERR_RESOURCE_NOT_REGISTERED => "NV_ENC_ERR_RESOURCE_NOT_REGISTERED",
        NV_ENC_ERR_RESOURCE_NOT_MAPPED => "NV_ENC_ERR_RESOURCE_NOT_MAPPED",
        NV_ENC_ERR_NEED_MORE_OUTPUT => "NV_ENC_ERR_NEED_MORE_OUTPUT",
        _ => "NV_ENC_ERR_UNKNOWN",
    }
}

// `NV_ENC_CAPS` discriminants.
pub(crate) const NV_ENC_CAPS_NUM_MAX_BFRAMES: u32 = 0;
pub(crate) const NV_ENC_CAPS_SUPPORT_LOOKAHEAD: u32 = 37;
pub(crate) const NV_ENC_CAPS_SUPPORT_YUV422_ENCODE: u32 = 59;

// `NV_ENC_PIC_TYPE` discriminants.
pub(crate) const NV_ENC_PIC_TYPE_IDR: u32 = 3;

// `NV_ENC_DEVICE_TYPE` discriminants.
pub(crate) const NV_ENC_DEVICE_TYPE_CUDA: u32 = 1;

// `NV_ENC_INPUT_RESOURCE_TYPE` discriminants.
pub(crate) const NV_ENC_INPUT_RESOURCE_TYPE_CUDADEVICEPTR: u32 = 1;

// `NV_ENC_BUFFER_USAGE` discriminants.
pub(crate) const NV_ENC_INPUT_IMAGE: u32 = 0;

// `NV_ENC_BUFFER_FORMAT` discriminants.
pub(crate) const NV_ENC_BUFFER_FORMAT_NV12: u32 = 0x0000_0001;
pub(crate) const NV_ENC_BUFFER_FORMAT_IYUV: u32 = 0x0000_0100;
pub(crate) const NV_ENC_BUFFER_FORMAT_YUV444: u32 = 0x0000_1000;
pub(crate) const NV_ENC_BUFFER_FORMAT_YUV420_10BIT: u32 = 0x0001_0000;
pub(crate) const NV_ENC_BUFFER_FORMAT_YUV444_10BIT: u32 = 0x0010_0000;
/// 8-bit 4:2:2 semi-planar (Y plane followed by an interleaved UV plane of full height).
pub(crate) const NV_ENC_BUFFER_FORMAT_NV16: u32 = 0x4000_0001;
/// 10-bit 4:2:2 semi-planar (16-bit words, Y plane followed by an interleaved UV plane).
pub(crate) const NV_ENC_BUFFER_FORMAT_P210: u32 = 0x4000_0002;
/// 8-bit packed A8R8G8B8 word-ordered (memory bytes `[B, G, R, A]` on little-endian).
pub(crate) const NV_ENC_BUFFER_FORMAT_ARGB: u32 = 0x0100_0000;
/// 10-bit packed A2R10G10B10 word-ordered (B in bits 0..10, G in 10..20, R in 20..30, A in 30..32).
pub(crate) const NV_ENC_BUFFER_FORMAT_ARGB10: u32 = 0x0200_0000;
/// 8-bit packed A8B8G8R8 word-ordered (memory bytes `[R, G, B, A]` on little-endian).
pub(crate) const NV_ENC_BUFFER_FORMAT_ABGR: u32 = 0x1000_0000;
/// 10-bit packed A2B10G10R10 word-ordered (R in bits 0..10, G in 10..20, B in 20..30, A in 30..32).
pub(crate) const NV_ENC_BUFFER_FORMAT_ABGR10: u32 = 0x2000_0000;

// `NV_ENC_BIT_DEPTH` discriminants.
pub(crate) const NV_ENC_BIT_DEPTH_8: u32 = 8;
pub(crate) const NV_ENC_BIT_DEPTH_10: u32 = 10;

// `NV_ENC_PARAMS_RC_MODE` discriminants.
pub(crate) const NV_ENC_PARAMS_RC_CONSTQP: u32 = 0;
pub(crate) const NV_ENC_PARAMS_RC_VBR: u32 = 1;
pub(crate) const NV_ENC_PARAMS_RC_CBR: u32 = 2;

// `NV_ENC_MULTI_PASS` discriminants.
pub(crate) const NV_ENC_MULTI_PASS_DISABLED: u32 = 0;
pub(crate) const NV_ENC_TWO_PASS_QUARTER_RESOLUTION: u32 = 1;
pub(crate) const NV_ENC_TWO_PASS_FULL_RESOLUTION: u32 = 2;

// `NV_ENC_TUNING_INFO` discriminants.
pub(crate) const NV_ENC_TUNING_INFO_HIGH_QUALITY: u32 = 1;
pub(crate) const NV_ENC_TUNING_INFO_LOW_LATENCY: u32 = 2;
pub(crate) const NV_ENC_TUNING_INFO_ULTRA_LOW_LATENCY: u32 = 3;
pub(crate) const NV_ENC_TUNING_INFO_LOSSLESS: u32 = 4;

// `NV_ENC_SPLIT_ENCODE_MODE` discriminants.
pub(crate) const NV_ENC_SPLIT_AUTO_MODE: u32 = 0;
pub(crate) const NV_ENC_SPLIT_TWO_FORCED_MODE: u32 = 2;
pub(crate) const NV_ENC_SPLIT_DISABLE_MODE: u32 = 15;

// `NV_ENC_PIC_FLAGS` bitflags.
pub(crate) const NV_ENC_PIC_FLAG_FORCEIDR: u32 = 0x2;
pub(crate) const NV_ENC_PIC_FLAG_EOS: u32 = 0x8;

// `NV_ENC_PIC_STRUCT` discriminants.
pub(crate) const NV_ENC_PIC_STRUCT_FRAME: u32 = 0x1;

// `NV_ENC_PARAMS_FRAME_FIELD_MODE` discriminants.
pub(crate) const NV_ENC_PARAMS_FRAME_FIELD_MODE_FRAME: u32 = 0x1;

// `NV_ENC_VUI_VIDEO_FORMAT` unspecified.
pub(crate) const NV_ENC_VUI_VIDEO_FORMAT_UNSPECIFIED: u32 = 5;

/// ABI-compatible 128-bit NVENC GUID (`GUID` in `nvEncodeAPI.h`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct NvencGuid {
    pub data1: u32,
    pub data2: u16,
    pub data3: u16,
    pub data4: [u8; 8],
}

impl NvencGuid {
    pub const fn new(data1: u32, data2: u16, data3: u16, data4: [u8; 8]) -> Self {
        Self {
            data1,
            data2,
            data3,
            data4,
        }
    }
}

// Codec GUIDs.
pub(crate) const NV_ENC_CODEC_H264_GUID: NvencGuid = NvencGuid::new(
    0x6bc8_2762,
    0x4e63,
    0x4ca4,
    [0xaa, 0x85, 0x1e, 0x50, 0xf3, 0x21, 0xf6, 0xbf],
);
pub(crate) const NV_ENC_CODEC_HEVC_GUID: NvencGuid = NvencGuid::new(
    0x790c_dc88,
    0x4522,
    0x4d7b,
    [0x94, 0x25, 0xbd, 0xa9, 0x97, 0x5f, 0x76, 0x03],
);
pub(crate) const NV_ENC_CODEC_AV1_GUID: NvencGuid = NvencGuid::new(
    0x0a35_2289,
    0x0aa7,
    0x4759,
    [0x86, 0x2d, 0x5d, 0x15, 0xcd, 0x16, 0xd2, 0x54],
);

// Profile GUIDs.
pub(crate) const NV_ENC_H264_PROFILE_HIGH_GUID: NvencGuid = NvencGuid::new(
    0xe7cb_c309,
    0x4f7a,
    0x4b89,
    [0xaf, 0x2a, 0xd5, 0x37, 0xc9, 0x2b, 0xe3, 0x10],
);
pub(crate) const NV_ENC_H264_PROFILE_HIGH_444_GUID: NvencGuid = NvencGuid::new(
    0x7ac6_63cb,
    0xa598,
    0x4960,
    [0xb8, 0x44, 0x33, 0x9b, 0x26, 0x1a, 0x7d, 0x52],
);
pub(crate) const NV_ENC_H264_PROFILE_HIGH_422_GUID: NvencGuid = NvencGuid::new(
    0xff32_42e9,
    0x613c,
    0x4295,
    [0xa1, 0xe8, 0x2a, 0x7f, 0xe9, 0x4d, 0x81, 0x33],
);
pub(crate) const NV_ENC_HEVC_PROFILE_MAIN_GUID: NvencGuid = NvencGuid::new(
    0xb514_c39a,
    0xb55b,
    0x40fa,
    [0x87, 0x8f, 0xf1, 0x25, 0x3b, 0x4d, 0xfd, 0xec],
);
pub(crate) const NV_ENC_HEVC_PROFILE_MAIN10_GUID: NvencGuid = NvencGuid::new(
    0xfa4d_2b6c,
    0x3a5b,
    0x411a,
    [0x80, 0x18, 0x0a, 0x3f, 0x5e, 0x3c, 0x9b, 0xe5],
);
pub(crate) const NV_ENC_HEVC_PROFILE_FREXT_GUID: NvencGuid = NvencGuid::new(
    0x51ec_32b5,
    0x1b4c,
    0x453c,
    [0x9c, 0xbd, 0xb6, 0x16, 0xbd, 0x62, 0x13, 0x41],
);
pub(crate) const NV_ENC_AV1_PROFILE_MAIN_GUID: NvencGuid = NvencGuid::new(
    0x5f2a_39f5,
    0xf14e,
    0x4f95,
    [0x9a, 0x9e, 0xb7, 0x6d, 0x56, 0x8f, 0xcf, 0x97],
);

// Preset GUIDs (`P1` fastest to `P7` highest quality).
pub(crate) const NV_ENC_PRESET_GUIDS: [NvencGuid; 7] = [
    NvencGuid::new(
        0xfc0a_8d3e,
        0x45f8,
        0x4cf8,
        [0x80, 0xc7, 0x29, 0x88, 0x71, 0x59, 0x0e, 0xbf],
    ),
    NvencGuid::new(
        0xf581_cfb8,
        0x88d6,
        0x4381,
        [0x93, 0xf0, 0xdf, 0x13, 0xf9, 0xc2, 0x7d, 0xab],
    ),
    NvencGuid::new(
        0x3685_0110,
        0x3a07,
        0x441f,
        [0x94, 0xd5, 0x36, 0x70, 0x63, 0x1f, 0x91, 0xf6],
    ),
    NvencGuid::new(
        0x90a7_b826,
        0xdf06,
        0x4862,
        [0xb9, 0xd2, 0xcd, 0x6d, 0x73, 0xa0, 0x86, 0x81],
    ),
    NvencGuid::new(
        0x21c6_e6b4,
        0x297a,
        0x4cba,
        [0x99, 0x8f, 0xb6, 0xcb, 0xde, 0x72, 0xad, 0xe3],
    ),
    NvencGuid::new(
        0x8e75_c279,
        0x6299,
        0x4ab6,
        [0x83, 0x02, 0x0b, 0x21, 0x5a, 0x33, 0x5c, 0xf5],
    ),
    NvencGuid::new(
        0x8484_8c12,
        0x6f71,
        0x4c13,
        [0x93, 0x1b, 0x53, 0xe2, 0x83, 0xf5, 0x79, 0x74],
    ),
];

/// Maps a [`VideoCodec`] to its NVENC codec GUID.
///
/// # Errors
///
/// Returns [`MediaError::Unsupported`] for codecs NVENC does not encode (such as `Vp9`).
pub fn codec_to_nvenc_guid(codec: VideoCodec) -> Result<NvencGuid, MediaError> {
    match codec {
        VideoCodec::H264 => Ok(NV_ENC_CODEC_H264_GUID),
        VideoCodec::Hevc => Ok(NV_ENC_CODEC_HEVC_GUID),
        VideoCodec::Av1 => Ok(NV_ENC_CODEC_AV1_GUID),
        other => Err(MediaError::Unsupported(format!(
            "nvenc does not support codec {other:?}; expected H264, Hevc, or Av1"
        ))),
    }
}

/// Maps a [`PixelFormat`] to its `NV_ENC_BUFFER_FORMAT` discriminant.
///
/// # Errors
///
/// Returns [`MediaError::Unsupported`] for pixel formats without an NVENC buffer mapping.
pub fn pixel_format_to_nvenc(pixel_format: PixelFormat) -> Result<u32, MediaError> {
    match pixel_format {
        PixelFormat::Nv12 => Ok(NV_ENC_BUFFER_FORMAT_NV12),
        PixelFormat::P010 => Ok(NV_ENC_BUFFER_FORMAT_YUV420_10BIT),
        PixelFormat::Rgba8 => Ok(NV_ENC_BUFFER_FORMAT_ABGR),
        PixelFormat::Bgra8 => Ok(NV_ENC_BUFFER_FORMAT_ARGB),
        PixelFormat::Yuv444P8 => Ok(NV_ENC_BUFFER_FORMAT_YUV444),
        PixelFormat::Yuv444P10 => Ok(NV_ENC_BUFFER_FORMAT_YUV444_10BIT),
        PixelFormat::Rgba10 => Ok(NV_ENC_BUFFER_FORMAT_ABGR10),
        PixelFormat::Bgra10 => Ok(NV_ENC_BUFFER_FORMAT_ARGB10),
        PixelFormat::Iyuv => Ok(NV_ENC_BUFFER_FORMAT_IYUV),
        PixelFormat::Nv16 => Ok(NV_ENC_BUFFER_FORMAT_NV16),
        PixelFormat::P210 => Ok(NV_ENC_BUFFER_FORMAT_P210),
        PixelFormat::P012 | PixelFormat::Yuv444P12 => Err(MediaError::Unsupported(format!(
            "nvenc has no 12-bit input format, got {pixel_format:?}"
        ))),
    }
}

/// Validates that NVENC supports encoding `codec` from `pixel_format`.
///
/// # Errors
///
/// Returns [`MediaError::Unsupported`] when the codec or codec/pixel-format combination is not
/// supported by NVENC API 13.0 (e.g. decode-only codecs, 10-bit 4:2:0 or 4:4:4 H.264, or 4:2:2 and 4:4:4 AV1).
pub fn validate_codec_pixel_format(
    codec: VideoCodec,
    pixel_format: PixelFormat,
) -> Result<(NvencGuid, u32), MediaError> {
    let guid = codec_to_nvenc_guid(codec)?;
    let fmt = pixel_format_to_nvenc(pixel_format)?;
    match (codec, pixel_format) {
        (
            VideoCodec::H264,
            PixelFormat::P010 | PixelFormat::Yuv444P10 | PixelFormat::Rgba10 | PixelFormat::Bgra10,
        ) => {
            return Err(MediaError::Unsupported(format!(
                "nvenc H.264 supports 8-bit input only, got {pixel_format:?}"
            )));
        }
        (
            VideoCodec::Av1,
            PixelFormat::Yuv444P8 | PixelFormat::Yuv444P10 | PixelFormat::Nv16 | PixelFormat::P210,
        ) => {
            return Err(MediaError::Unsupported(format!(
                "nvenc AV1 supports 4:2:0 pixel formats only, got {pixel_format:?}"
            )));
        }
        _ => {}
    }
    Ok((guid, fmt))
}

#[inline]
pub(crate) const fn preset_to_guid(preset: EncodePreset) -> NvencGuid {
    NV_ENC_PRESET_GUIDS[(preset.as_u8() - 1) as usize]
}

#[inline]
pub(crate) const fn tuning_to_nvenc(tuning: EncodeTuning) -> u32 {
    match tuning {
        EncodeTuning::HighQuality => NV_ENC_TUNING_INFO_HIGH_QUALITY,
        EncodeTuning::LowLatency => NV_ENC_TUNING_INFO_LOW_LATENCY,
        EncodeTuning::UltraLowLatency => NV_ENC_TUNING_INFO_ULTRA_LOW_LATENCY,
        EncodeTuning::Lossless => NV_ENC_TUNING_INFO_LOSSLESS,
    }
}

#[inline]
pub(crate) const fn multipass_to_nvenc(mode: MultiPassMode) -> u32 {
    match mode {
        MultiPassMode::Disabled => NV_ENC_MULTI_PASS_DISABLED,
        MultiPassMode::QuarterResolution => NV_ENC_TWO_PASS_QUARTER_RESOLUTION,
        MultiPassMode::FullResolution => NV_ENC_TWO_PASS_FULL_RESOLUTION,
    }
}

#[inline]
pub(crate) const fn split_frame_to_nvenc(codec: VideoCodec, mode: SplitFrameMode) -> u32 {
    if matches!(codec, VideoCodec::H264) {
        return NV_ENC_SPLIT_AUTO_MODE;
    }
    match mode {
        SplitFrameMode::Auto => NV_ENC_SPLIT_AUTO_MODE,
        SplitFrameMode::Disabled => NV_ENC_SPLIT_DISABLE_MODE,
        SplitFrameMode::ForcedTwo => NV_ENC_SPLIT_TWO_FORCED_MODE,
    }
}

/// `NV_ENC_QP`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct NvencQp {
    pub qp_inter_p: u32,
    pub qp_inter_b: u32,
    pub qp_intra: u32,
}

impl NvencQp {
    #[inline]
    pub(crate) const fn uniform(qp: u32) -> Self {
        Self {
            qp_inter_p: qp,
            qp_inter_b: qp,
            qp_intra: qp,
        }
    }
}

/// `NV_ENC_RC_PARAMS`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct NvencRcParams {
    pub version: u32,
    pub rate_control_mode: u32,
    pub const_qp: NvencQp,
    pub average_bit_rate: u32,
    pub max_bit_rate: u32,
    pub vbv_buffer_size: u32,
    pub vbv_initial_delay: u32,
    pub flags: u32,
    pub min_qp: NvencQp,
    pub max_qp: NvencQp,
    pub initial_rc_qp: NvencQp,
    pub temporal_layer_idx_mask: u32,
    pub temporal_layer_qp: [u8; 8],
    pub target_quality: u8,
    pub target_quality_lsb: u8,
    pub lookahead_depth: u16,
    pub low_delay_key_frame_scale: u8,
    pub y_dc_qp_index_offset: i8,
    pub u_dc_qp_index_offset: i8,
    pub v_dc_qp_index_offset: i8,
    pub qp_map_mode: u32,
    pub multi_pass: u32,
    pub alpha_layer_bitrate_ratio: u32,
    pub cb_qp_index_offset: i8,
    pub cr_qp_index_offset: i8,
    pub reserved2: u16,
    pub lookahead_level: u32,
    pub view_bitrate_ratios: [u8; 7],
    pub reserved3: u8,
    pub reserved1: u32,
}

impl NvencRcParams {
    const ENABLE_MAX_QP_BIT: u32 = 1 << 1;
    const ENABLE_LOOKAHEAD_BIT: u32 = 1 << 5;
    const ZERO_REORDER_DELAY_BIT: u32 = 1 << 9;

    #[inline]
    pub(crate) fn set_enable_max_qp(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::ENABLE_MAX_QP_BIT;
        } else {
            self.flags &= !Self::ENABLE_MAX_QP_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_enable_lookahead(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::ENABLE_LOOKAHEAD_BIT;
        } else {
            self.flags &= !Self::ENABLE_LOOKAHEAD_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_zero_reorder_delay(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::ZERO_REORDER_DELAY_BIT;
        } else {
            self.flags &= !Self::ZERO_REORDER_DELAY_BIT;
        }
    }
}

/// `NV_ENC_CONFIG_H264_VUI_PARAMETERS` / `NV_ENC_CONFIG_HEVC_VUI_PARAMETERS`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct NvencVuiParameters {
    pub overscan_info_present_flag: u32,
    pub overscan_info: u32,
    pub video_signal_type_present_flag: u32,
    pub video_format: u32,
    pub video_full_range_flag: u32,
    pub colour_description_present_flag: u32,
    pub colour_primaries: u32,
    pub transfer_characteristics: u32,
    pub colour_matrix: u32,
    pub chroma_sample_location_flag: u32,
    pub chroma_sample_location_top: u32,
    pub chroma_sample_location_bot: u32,
    pub bitstream_restriction_flag: u32,
    pub timing_info_present_flag: u32,
    pub num_unit_in_ticks: u32,
    pub time_scale: u32,
    pub reserved: [u32; 12],
}

/// `NV_ENC_CONFIG_H264`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencConfigH264 {
    pub flags: u32,
    pub level: u32,
    pub idr_period: u32,
    pub separate_colour_plane_flag: u32,
    pub disable_deblocking_filter_idc: u32,
    pub num_temporal_layers: u32,
    pub sps_id: u32,
    pub pps_id: u32,
    pub adaptive_transform_mode: u32,
    pub fmo_mode: u32,
    pub bdirect_mode: u32,
    pub entropy_coding_mode: u32,
    pub stereo_mode: u32,
    pub intra_refresh_period: u32,
    pub intra_refresh_cnt: u32,
    pub max_num_ref_frames: u32,
    pub slice_mode: u32,
    pub slice_mode_data: u32,
    pub vui_parameters: NvencVuiParameters,
    pub ltr_num_frames: u32,
    pub ltr_trust_mode: u32,
    pub chroma_format_idc: u32,
    pub max_temporal_layers: u32,
    pub use_b_frames_as_ref: u32,
    pub num_ref_l0: u32,
    pub num_ref_l1: u32,
    pub output_bit_depth: u32,
    pub input_bit_depth: u32,
    pub tf_level: u32,
    pub reserved1: [u32; 264],
    pub reserved2: [*mut c_void; 64],
}

impl NvencConfigH264 {
    const OUTPUT_RECOVERY_POINT_SEI_BIT: u32 = 1 << 9;
    const ENABLE_INTRA_REFRESH_BIT: u32 = 1 << 10;
    const REPEAT_SPSPPS_BIT: u32 = 1 << 12;
    const QP_PRIME_Y_ZERO_TRANSFORM_BYPASS_BIT: u32 = 1 << 15;

    #[inline]
    pub(crate) fn set_output_recovery_point_sei(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::OUTPUT_RECOVERY_POINT_SEI_BIT;
        } else {
            self.flags &= !Self::OUTPUT_RECOVERY_POINT_SEI_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_enable_intra_refresh(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::ENABLE_INTRA_REFRESH_BIT;
        } else {
            self.flags &= !Self::ENABLE_INTRA_REFRESH_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_repeat_spspps(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::REPEAT_SPSPPS_BIT;
        } else {
            self.flags &= !Self::REPEAT_SPSPPS_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_qp_prime_y_zero_transform_bypass(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::QP_PRIME_Y_ZERO_TRANSFORM_BYPASS_BIT;
        } else {
            self.flags &= !Self::QP_PRIME_Y_ZERO_TRANSFORM_BYPASS_BIT;
        }
    }
}

/// `NV_ENC_CONFIG_HEVC`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencConfigHevc {
    pub level: u32,
    pub tier: u32,
    pub min_cu_size: u32,
    pub max_cu_size: u32,
    pub flags: u32,
    pub idr_period: u32,
    pub intra_refresh_period: u32,
    pub intra_refresh_cnt: u32,
    pub max_num_ref_frames_in_dpb: u32,
    pub ltr_num_frames: u32,
    pub vps_id: u32,
    pub sps_id: u32,
    pub pps_id: u32,
    pub slice_mode: u32,
    pub slice_mode_data: u32,
    pub max_temporal_layers_minus1: u32,
    pub vui_parameters: NvencVuiParameters,
    pub ltr_trust_mode: u32,
    pub use_b_frames_as_ref: u32,
    pub num_ref_l0: u32,
    pub num_ref_l1: u32,
    pub tf_level: u32,
    pub disable_deblocking_filter_idc: u32,
    pub output_bit_depth: u32,
    pub input_bit_depth: u32,
    pub num_temporal_layers: u32,
    pub num_views: u32,
    pub reserved1: [u32; 208],
    pub reserved2: [*mut c_void; 64],
}

impl NvencConfigHevc {
    const REPEAT_SPSPPS_BIT: u32 = 1 << 7;
    const ENABLE_INTRA_REFRESH_BIT: u32 = 1 << 8;
    const CHROMA_FORMAT_SHIFT: u32 = 9;
    const CHROMA_FORMAT_MASK: u32 = 0b11 << Self::CHROMA_FORMAT_SHIFT;
    const OUTPUT_RECOVERY_POINT_SEI_BIT: u32 = 1 << 18;

    #[inline]
    pub(crate) fn set_repeat_spspps(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::REPEAT_SPSPPS_BIT;
        } else {
            self.flags &= !Self::REPEAT_SPSPPS_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_enable_intra_refresh(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::ENABLE_INTRA_REFRESH_BIT;
        } else {
            self.flags &= !Self::ENABLE_INTRA_REFRESH_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_output_recovery_point_sei(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::OUTPUT_RECOVERY_POINT_SEI_BIT;
        } else {
            self.flags &= !Self::OUTPUT_RECOVERY_POINT_SEI_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_chroma_format_idc(&mut self, idc: u32) {
        self.flags =
            (self.flags & !Self::CHROMA_FORMAT_MASK) | ((idc & 0b11) << Self::CHROMA_FORMAT_SHIFT);
    }
}

/// `NV_ENC_CONFIG_AV1`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencConfigAv1 {
    pub level: u32,
    pub tier: u32,
    pub min_part_size: u32,
    pub max_part_size: u32,
    pub flags: u32,
    pub idr_period: u32,
    pub intra_refresh_period: u32,
    pub intra_refresh_cnt: u32,
    pub max_num_ref_frames_in_dpb: u32,
    pub num_tile_columns: u32,
    pub num_tile_rows: u32,
    pub reserved2: u32,
    pub tile_widths: *mut u32,
    pub tile_heights: *mut u32,
    pub max_temporal_layers_minus1: u32,
    pub color_primaries: u32,
    pub transfer_characteristics: u32,
    pub matrix_coefficients: u32,
    pub color_range: u32,
    pub chroma_sample_position: u32,
    pub use_b_frames_as_ref: u32,
    pub film_grain_params: *mut c_void,
    pub num_fwd_refs: u32,
    pub num_bwd_refs: u32,
    pub output_bit_depth: u32,
    pub input_bit_depth: u32,
    pub ltr_num_frames: u32,
    pub num_temporal_layers: u32,
    pub tf_level: u32,
    pub reserved1: [u32; 230],
    pub reserved3: [*mut c_void; 62],
}

impl NvencConfigAv1 {
    const REPEAT_SEQ_HDR_BIT: u32 = 1 << 5;
    const ENABLE_INTRA_REFRESH_BIT: u32 = 1 << 6;
    const CHROMA_FORMAT_SHIFT: u32 = 7;
    const CHROMA_FORMAT_MASK: u32 = 0b11 << Self::CHROMA_FORMAT_SHIFT;

    #[inline]
    pub(crate) fn set_repeat_seq_hdr(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::REPEAT_SEQ_HDR_BIT;
        } else {
            self.flags &= !Self::REPEAT_SEQ_HDR_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_enable_intra_refresh(&mut self, enable: bool) {
        if enable {
            self.flags |= Self::ENABLE_INTRA_REFRESH_BIT;
        } else {
            self.flags &= !Self::ENABLE_INTRA_REFRESH_BIT;
        }
    }

    #[inline]
    pub(crate) fn set_chroma_format_idc(&mut self, idc: u32) {
        self.flags =
            (self.flags & !Self::CHROMA_FORMAT_MASK) | ((idc & 0b11) << Self::CHROMA_FORMAT_SHIFT);
    }
}

/// `NV_ENC_CODEC_CONFIG`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) union NvencCodecConfig {
    pub h264: NvencConfigH264,
    pub hevc: NvencConfigHevc,
    pub av1: NvencConfigAv1,
    pub reserved: [u32; 320],
}

impl Default for NvencCodecConfig {
    fn default() -> Self {
        #[allow(unsafe_code)]
        // SAFETY: `NvencCodecConfig` is a C ABI union of plain numeric/pointer types where all-zeros
        // is the canonical zero-initialized state.
        unsafe {
            std::mem::zeroed()
        }
    }
}

/// `NV_ENC_CONFIG`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencConfigRaw {
    pub version: u32,
    pub profile_guid: NvencGuid,
    pub gop_length: u32,
    pub frame_interval_p: i32,
    pub monochrome_encoding: u32,
    pub frame_field_mode: u32,
    pub mv_precision: u32,
    pub rc_params: NvencRcParams,
    pub encode_codec_config: NvencCodecConfig,
    pub reserved: [u32; 278],
    pub reserved2: [*mut c_void; 64],
}

impl Default for NvencConfigRaw {
    fn default() -> Self {
        Self {
            version: 0,
            profile_guid: NvencGuid::default(),
            gop_length: 0,
            frame_interval_p: 0,
            monochrome_encoding: 0,
            frame_field_mode: 0,
            mv_precision: 0,
            rc_params: NvencRcParams::default(),
            encode_codec_config: NvencCodecConfig::default(),
            reserved: [0; 278],
            reserved2: [ptr::null_mut(); 64],
        }
    }
}

/// `NV_ENC_PRESET_CONFIG`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencPresetConfig {
    pub version: u32,
    pub reserved: u32,
    pub preset_cfg: NvencConfigRaw,
    pub reserved1: [u32; 256],
    pub reserved2: [*mut c_void; 64],
}

impl Default for NvencPresetConfig {
    fn default() -> Self {
        Self {
            version: 0,
            reserved: 0,
            preset_cfg: NvencConfigRaw::default(),
            reserved1: [0; 256],
            reserved2: [ptr::null_mut(); 64],
        }
    }
}

/// `NVENC_EXTERNAL_ME_HINT_COUNTS_PER_BLOCKTYPE`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct NvencExternalMeHintCounts {
    pub counts: u32,
    pub reserved1: [u32; 3],
}

/// `NV_ENC_INITIALIZE_PARAMS`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencInitializeParams {
    pub version: u32,
    pub encode_guid: NvencGuid,
    pub preset_guid: NvencGuid,
    pub encode_width: u32,
    pub encode_height: u32,
    pub dar_width: u32,
    pub dar_height: u32,
    pub frame_rate_num: u32,
    pub frame_rate_den: u32,
    pub enable_encode_async: u32,
    pub enable_ptd: u32,
    pub flags: u32,
    pub priv_data_size: u32,
    pub reserved: u32,
    pub priv_data: *mut c_void,
    pub encode_config: *mut NvencConfigRaw,
    pub max_encode_width: u32,
    pub max_encode_height: u32,
    pub max_me_hint_counts_per_block: [NvencExternalMeHintCounts; 2],
    pub tuning_info: u32,
    pub buffer_format: u32,
    pub num_state_buffers: u32,
    pub output_stats_level: u32,
    pub reserved1: [u32; 284],
    pub reserved2: [*mut c_void; 64],
}

impl Default for NvencInitializeParams {
    fn default() -> Self {
        Self {
            version: 0,
            encode_guid: NvencGuid::default(),
            preset_guid: NvencGuid::default(),
            encode_width: 0,
            encode_height: 0,
            dar_width: 0,
            dar_height: 0,
            frame_rate_num: 0,
            frame_rate_den: 0,
            enable_encode_async: 0,
            enable_ptd: 0,
            flags: 0,
            priv_data_size: 0,
            reserved: 0,
            priv_data: ptr::null_mut(),
            encode_config: ptr::null_mut(),
            max_encode_width: 0,
            max_encode_height: 0,
            max_me_hint_counts_per_block: [NvencExternalMeHintCounts::default(); 2],
            tuning_info: 0,
            buffer_format: 0,
            num_state_buffers: 0,
            output_stats_level: 0,
            reserved1: [0; 284],
            reserved2: [ptr::null_mut(); 64],
        }
    }
}

impl NvencInitializeParams {
    const SPLIT_ENCODE_MODE_SHIFT: u32 = 5;
    const SPLIT_ENCODE_MODE_MASK: u32 = 0b1111 << Self::SPLIT_ENCODE_MODE_SHIFT;

    #[inline]
    pub(crate) fn set_split_encode_mode(&mut self, mode: u32) {
        self.flags = (self.flags & !Self::SPLIT_ENCODE_MODE_MASK)
            | ((mode & 0b1111) << Self::SPLIT_ENCODE_MODE_SHIFT);
    }
}

/// `NV_ENC_RECONFIGURE_PARAMS`.
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub(crate) struct NvencReconfigureParams {
    pub version: u32,
    pub reserved: u32,
    pub re_init_encode_params: NvencInitializeParams,
    pub flags: u32,
    pub reserved2: u32,
}

/// `NV_ENC_CREATE_BITSTREAM_BUFFER`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencCreateBitstreamBuffer {
    pub version: u32,
    pub size: u32,
    pub memory_heap: u32,
    pub reserved: u32,
    pub bitstream_buffer: *mut c_void,
    pub bitstream_buffer_ptr: *mut c_void,
    pub reserved1: [u32; 58],
    pub reserved2: [*mut c_void; 64],
}

impl Default for NvencCreateBitstreamBuffer {
    fn default() -> Self {
        Self {
            version: 0,
            size: 0,
            memory_heap: 0,
            reserved: 0,
            bitstream_buffer: ptr::null_mut(),
            bitstream_buffer_ptr: ptr::null_mut(),
            reserved1: [0; 58],
            reserved2: [ptr::null_mut(); 64],
        }
    }
}

/// `NV_ENC_REGISTER_RESOURCE`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencRegisterResource {
    pub version: u32,
    pub resource_type: u32,
    pub width: u32,
    pub height: u32,
    pub pitch: u32,
    pub sub_resource_index: u32,
    pub resource_to_register: *mut c_void,
    pub registered_resource: *mut c_void,
    pub buffer_format: u32,
    pub buffer_usage: u32,
    pub input_fence_point: *mut c_void,
    pub chroma_offset: [u32; 2],
    pub chroma_offset_in: [u32; 2],
    pub reserved1: [u32; 244],
    pub reserved2: [*mut c_void; 61],
}

impl Default for NvencRegisterResource {
    fn default() -> Self {
        Self {
            version: 0,
            resource_type: 0,
            width: 0,
            height: 0,
            pitch: 0,
            sub_resource_index: 0,
            resource_to_register: ptr::null_mut(),
            registered_resource: ptr::null_mut(),
            buffer_format: 0,
            buffer_usage: 0,
            input_fence_point: ptr::null_mut(),
            chroma_offset: [0; 2],
            chroma_offset_in: [0; 2],
            reserved1: [0; 244],
            reserved2: [ptr::null_mut(); 61],
        }
    }
}

/// `NV_ENC_MAP_INPUT_RESOURCE`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencMapInputResource {
    pub version: u32,
    pub sub_resource_index: u32,
    pub input_resource: *mut c_void,
    pub registered_resource: *mut c_void,
    pub mapped_resource: *mut c_void,
    pub mapped_buffer_fmt: u32,
    pub reserved1: [u32; 251],
    pub reserved2: [*mut c_void; 63],
}

impl Default for NvencMapInputResource {
    fn default() -> Self {
        Self {
            version: 0,
            sub_resource_index: 0,
            input_resource: ptr::null_mut(),
            registered_resource: ptr::null_mut(),
            mapped_resource: ptr::null_mut(),
            mapped_buffer_fmt: 0,
            reserved1: [0; 251],
            reserved2: [ptr::null_mut(); 63],
        }
    }
}

/// Opaque zeroed storage matching `NV_ENC_CODEC_PIC_PARAMS` (1552 bytes, 8-byte aligned).
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencCodecPicParams {
    pub raw: [u64; 193],
}

impl Default for NvencCodecPicParams {
    fn default() -> Self {
        Self { raw: [0; 193] }
    }
}

/// `NV_ENC_PIC_PARAMS`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencPicParams {
    pub version: u32,
    pub input_width: u32,
    pub input_height: u32,
    pub input_pitch: u32,
    pub encode_pic_flags: u32,
    pub frame_idx: u32,
    pub input_time_stamp: u64,
    pub input_duration: u64,
    pub input_buffer: *mut c_void,
    pub output_bitstream: *mut c_void,
    pub completion_event: *mut c_void,
    pub buffer_fmt: u32,
    pub picture_struct: u32,
    pub picture_type: u32,
    pub codec_pic_params: NvencCodecPicParams,
    pub me_hint_counts_per_block: [NvencExternalMeHintCounts; 2],
    pub me_external_hints: *mut c_void,
    pub reserved2: [u32; 7],
    pub reserved5: [*mut c_void; 2],
    pub qp_delta_map: *mut i8,
    pub qp_delta_map_size: u32,
    pub reserved_bit_fields: u32,
    pub me_hint_ref_pic_dist: [u16; 2],
    pub reserved4: u32,
    pub alpha_buffer: *mut c_void,
    pub me_external_sb_hints: *mut c_void,
    pub me_sb_hints_count: u32,
    pub state_buffer_idx: u32,
    pub output_recon_buffer: *mut c_void,
    pub reserved3: [u32; 284],
    pub reserved6: [*mut c_void; 57],
}

impl Default for NvencPicParams {
    fn default() -> Self {
        Self {
            version: 0,
            input_width: 0,
            input_height: 0,
            input_pitch: 0,
            encode_pic_flags: 0,
            frame_idx: 0,
            input_time_stamp: 0,
            input_duration: 0,
            input_buffer: ptr::null_mut(),
            output_bitstream: ptr::null_mut(),
            completion_event: ptr::null_mut(),
            buffer_fmt: 0,
            picture_struct: 0,
            picture_type: 0,
            codec_pic_params: NvencCodecPicParams::default(),
            me_hint_counts_per_block: [NvencExternalMeHintCounts::default(); 2],
            me_external_hints: ptr::null_mut(),
            reserved2: [0; 7],
            reserved5: [ptr::null_mut(); 2],
            qp_delta_map: ptr::null_mut(),
            qp_delta_map_size: 0,
            reserved_bit_fields: 0,
            me_hint_ref_pic_dist: [0; 2],
            reserved4: 0,
            alpha_buffer: ptr::null_mut(),
            me_external_sb_hints: ptr::null_mut(),
            me_sb_hints_count: 0,
            state_buffer_idx: 0,
            output_recon_buffer: ptr::null_mut(),
            reserved3: [0; 284],
            reserved6: [ptr::null_mut(); 57],
        }
    }
}

/// `NV_ENC_LOCK_BITSTREAM`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencLockBitstream {
    pub version: u32,
    pub flags: u32,
    pub output_bitstream: *mut c_void,
    pub slice_offsets: *mut u32,
    pub frame_idx: u32,
    pub hw_encode_status: u32,
    pub num_slices: u32,
    pub bitstream_size_in_bytes: u32,
    pub output_time_stamp: u64,
    pub output_duration: u64,
    pub bitstream_buffer_ptr: *mut c_void,
    pub picture_type: u32,
    pub picture_struct: u32,
    pub frame_avg_qp: u32,
    pub frame_satd: u32,
    pub ltr_frame_idx: u32,
    pub ltr_frame_bitmap: u32,
    pub temporal_id: u32,
    pub intra_mb_count: u32,
    pub inter_mb_count: u32,
    pub average_mvx: i32,
    pub average_mvy: i32,
    pub alpha_layer_size_in_bytes: u32,
    pub output_stats_ptr_size: u32,
    pub reserved: u32,
    pub output_stats_ptr: *mut c_void,
    pub frame_idx_display: u32,
    pub reserved1: [u32; 219],
    pub reserved2: [*mut c_void; 63],
    pub reserved_internal: [u32; 8],
}

impl Default for NvencLockBitstream {
    fn default() -> Self {
        Self {
            version: 0,
            flags: 0,
            output_bitstream: ptr::null_mut(),
            slice_offsets: ptr::null_mut(),
            frame_idx: 0,
            hw_encode_status: 0,
            num_slices: 0,
            bitstream_size_in_bytes: 0,
            output_time_stamp: 0,
            output_duration: 0,
            bitstream_buffer_ptr: ptr::null_mut(),
            picture_type: 0,
            picture_struct: 0,
            frame_avg_qp: 0,
            frame_satd: 0,
            ltr_frame_idx: 0,
            ltr_frame_bitmap: 0,
            temporal_id: 0,
            intra_mb_count: 0,
            inter_mb_count: 0,
            average_mvx: 0,
            average_mvy: 0,
            alpha_layer_size_in_bytes: 0,
            output_stats_ptr_size: 0,
            reserved: 0,
            output_stats_ptr: ptr::null_mut(),
            frame_idx_display: 0,
            reserved1: [0; 219],
            reserved2: [ptr::null_mut(); 63],
            reserved_internal: [0; 8],
        }
    }
}

/// `NV_ENC_SEQUENCE_PARAM_PAYLOAD`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencSequenceParamPayload {
    pub version: u32,
    pub in_buffer_size: u32,
    pub sps_id: u32,
    pub pps_id: u32,
    pub spspps_buffer: *mut c_void,
    pub out_spspps_payload_size: *mut u32,
    pub reserved: [u32; 250],
    pub reserved2: [*mut c_void; 64],
}

impl Default for NvencSequenceParamPayload {
    fn default() -> Self {
        Self {
            version: 0,
            in_buffer_size: 0,
            sps_id: 0,
            pps_id: 0,
            spspps_buffer: ptr::null_mut(),
            out_spspps_payload_size: ptr::null_mut(),
            reserved: [0; 250],
            reserved2: [ptr::null_mut(); 64],
        }
    }
}

/// `NV_ENC_OPEN_ENCODE_SESSION_EX_PARAMS`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencOpenEncodeSessionExParams {
    pub version: u32,
    pub device_type: u32,
    pub device: *mut c_void,
    pub reserved: *mut c_void,
    pub api_version: u32,
    pub reserved1: [u32; 253],
    pub reserved2: [*mut c_void; 64],
}

impl Default for NvencOpenEncodeSessionExParams {
    fn default() -> Self {
        Self {
            version: 0,
            device_type: 0,
            device: ptr::null_mut(),
            reserved: ptr::null_mut(),
            api_version: 0,
            reserved1: [0; 253],
            reserved2: [ptr::null_mut(); 64],
        }
    }
}

/// `NV_ENC_CAPS_PARAM`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct NvencCapsParam {
    pub version: u32,
    pub caps_to_query: u32,
    pub reserved: [u32; 62],
}

impl NvencCapsParam {
    pub(crate) const fn new(caps_to_query: u32) -> Self {
        Self {
            version: NV_ENC_CAPS_PARAM_VER,
            caps_to_query,
            reserved: [0; 62],
        }
    }
}

pub(crate) type PfnGetEncodeCaps = unsafe extern "system" fn(
    *mut c_void,
    NvencGuid,
    *mut NvencCapsParam,
    *mut c_int,
) -> NvencStatus;
pub(crate) type PfnOpenEncodeSessionEx =
    unsafe extern "system" fn(*mut NvencOpenEncodeSessionExParams, *mut *mut c_void) -> NvencStatus;
pub(crate) type PfnGetEncodePresetConfigEx = unsafe extern "system" fn(
    *mut c_void,
    NvencGuid,
    NvencGuid,
    u32,
    *mut NvencPresetConfig,
) -> NvencStatus;
pub(crate) type PfnInitializeEncoder =
    unsafe extern "system" fn(*mut c_void, *mut NvencInitializeParams) -> NvencStatus;
pub(crate) type PfnCreateBitstreamBuffer =
    unsafe extern "system" fn(*mut c_void, *mut NvencCreateBitstreamBuffer) -> NvencStatus;
pub(crate) type PfnDestroyBitstreamBuffer =
    unsafe extern "system" fn(*mut c_void, *mut c_void) -> NvencStatus;
pub(crate) type PfnEncodePicture =
    unsafe extern "system" fn(*mut c_void, *mut NvencPicParams) -> NvencStatus;
pub(crate) type PfnLockBitstream =
    unsafe extern "system" fn(*mut c_void, *mut NvencLockBitstream) -> NvencStatus;
pub(crate) type PfnUnlockBitstream =
    unsafe extern "system" fn(*mut c_void, *mut c_void) -> NvencStatus;
pub(crate) type PfnGetSequenceParams =
    unsafe extern "system" fn(*mut c_void, *mut NvencSequenceParamPayload) -> NvencStatus;
pub(crate) type PfnMapInputResource =
    unsafe extern "system" fn(*mut c_void, *mut NvencMapInputResource) -> NvencStatus;
pub(crate) type PfnUnmapInputResource =
    unsafe extern "system" fn(*mut c_void, *mut c_void) -> NvencStatus;
pub(crate) type PfnDestroyEncoder = unsafe extern "system" fn(*mut c_void) -> NvencStatus;
pub(crate) type PfnRegisterResource =
    unsafe extern "system" fn(*mut c_void, *mut NvencRegisterResource) -> NvencStatus;
pub(crate) type PfnUnregisterResource =
    unsafe extern "system" fn(*mut c_void, *mut c_void) -> NvencStatus;
pub(crate) type PfnReconfigureEncoder =
    unsafe extern "system" fn(*mut c_void, *mut NvencReconfigureParams) -> NvencStatus;
pub(crate) type PfnGetLastErrorString = unsafe extern "system" fn(*mut c_void) -> *const c_char;
pub(crate) type PfnSetIoCudaStreams =
    unsafe extern "system" fn(*mut c_void, *mut c_void, *mut c_void) -> NvencStatus;

/// `NV_ENCODE_API_FUNCTION_LIST`.
#[repr(C)]
pub(crate) struct NvEncodeApiFunctionList {
    pub version: u32,
    pub reserved: u32,
    pub nv_enc_open_encode_session: *mut c_void,
    pub nv_enc_get_encode_guid_count: *mut c_void,
    pub nv_enc_get_encode_profile_guid_count: *mut c_void,
    pub nv_enc_get_encode_profile_guids: *mut c_void,
    pub nv_enc_get_encode_guids: *mut c_void,
    pub nv_enc_get_input_format_count: *mut c_void,
    pub nv_enc_get_input_formats: *mut c_void,
    pub nv_enc_get_encode_caps: Option<PfnGetEncodeCaps>,
    pub nv_enc_get_encode_preset_count: *mut c_void,
    pub nv_enc_get_encode_preset_guids: *mut c_void,
    pub nv_enc_get_encode_preset_config: *mut c_void,
    pub nv_enc_initialize_encoder: Option<PfnInitializeEncoder>,
    pub nv_enc_create_input_buffer: *mut c_void,
    pub nv_enc_destroy_input_buffer: *mut c_void,
    pub nv_enc_create_bitstream_buffer: Option<PfnCreateBitstreamBuffer>,
    pub nv_enc_destroy_bitstream_buffer: Option<PfnDestroyBitstreamBuffer>,
    pub nv_enc_encode_picture: Option<PfnEncodePicture>,
    pub nv_enc_lock_bitstream: Option<PfnLockBitstream>,
    pub nv_enc_unlock_bitstream: Option<PfnUnlockBitstream>,
    pub nv_enc_lock_input_buffer: *mut c_void,
    pub nv_enc_unlock_input_buffer: *mut c_void,
    pub nv_enc_get_encode_stats: *mut c_void,
    pub nv_enc_get_sequence_params: Option<PfnGetSequenceParams>,
    pub nv_enc_register_async_event: *mut c_void,
    pub nv_enc_unregister_async_event: *mut c_void,
    pub nv_enc_map_input_resource: Option<PfnMapInputResource>,
    pub nv_enc_unmap_input_resource: Option<PfnUnmapInputResource>,
    pub nv_enc_destroy_encoder: Option<PfnDestroyEncoder>,
    pub nv_enc_invalidate_ref_frames: *mut c_void,
    pub nv_enc_open_encode_session_ex: Option<PfnOpenEncodeSessionEx>,
    pub nv_enc_register_resource: Option<PfnRegisterResource>,
    pub nv_enc_unregister_resource: Option<PfnUnregisterResource>,
    pub nv_enc_reconfigure_encoder: Option<PfnReconfigureEncoder>,
    pub reserved1: *mut c_void,
    pub nv_enc_create_mv_buffer: *mut c_void,
    pub nv_enc_destroy_mv_buffer: *mut c_void,
    pub nv_enc_run_motion_estimation_only: *mut c_void,
    pub nv_enc_get_last_error_string: Option<PfnGetLastErrorString>,
    pub nv_enc_set_io_cuda_streams: Option<PfnSetIoCudaStreams>,
    pub nv_enc_get_encode_preset_config_ex: Option<PfnGetEncodePresetConfigEx>,
    pub nv_enc_get_sequence_param_ex: *mut c_void,
    pub nv_enc_restore_encoder_state: *mut c_void,
    pub nv_enc_lookahead_picture: *mut c_void,
    pub reserved2: [*mut c_void; 275],
}

impl Default for NvEncodeApiFunctionList {
    fn default() -> Self {
        Self {
            version: 0,
            reserved: 0,
            nv_enc_open_encode_session: ptr::null_mut(),
            nv_enc_get_encode_guid_count: ptr::null_mut(),
            nv_enc_get_encode_profile_guid_count: ptr::null_mut(),
            nv_enc_get_encode_profile_guids: ptr::null_mut(),
            nv_enc_get_encode_guids: ptr::null_mut(),
            nv_enc_get_input_format_count: ptr::null_mut(),
            nv_enc_get_input_formats: ptr::null_mut(),
            nv_enc_get_encode_caps: None,
            nv_enc_get_encode_preset_count: ptr::null_mut(),
            nv_enc_get_encode_preset_guids: ptr::null_mut(),
            nv_enc_get_encode_preset_config: ptr::null_mut(),
            nv_enc_initialize_encoder: None,
            nv_enc_create_input_buffer: ptr::null_mut(),
            nv_enc_destroy_input_buffer: ptr::null_mut(),
            nv_enc_create_bitstream_buffer: None,
            nv_enc_destroy_bitstream_buffer: None,
            nv_enc_encode_picture: None,
            nv_enc_lock_bitstream: None,
            nv_enc_unlock_bitstream: None,
            nv_enc_lock_input_buffer: ptr::null_mut(),
            nv_enc_unlock_input_buffer: ptr::null_mut(),
            nv_enc_get_encode_stats: ptr::null_mut(),
            nv_enc_get_sequence_params: None,
            nv_enc_register_async_event: ptr::null_mut(),
            nv_enc_unregister_async_event: ptr::null_mut(),
            nv_enc_map_input_resource: None,
            nv_enc_unmap_input_resource: None,
            nv_enc_destroy_encoder: None,
            nv_enc_invalidate_ref_frames: ptr::null_mut(),
            nv_enc_open_encode_session_ex: None,
            nv_enc_register_resource: None,
            nv_enc_unregister_resource: None,
            nv_enc_reconfigure_encoder: None,
            reserved1: ptr::null_mut(),
            nv_enc_create_mv_buffer: ptr::null_mut(),
            nv_enc_destroy_mv_buffer: ptr::null_mut(),
            nv_enc_run_motion_estimation_only: ptr::null_mut(),
            nv_enc_get_last_error_string: None,
            nv_enc_set_io_cuda_streams: None,
            nv_enc_get_encode_preset_config_ex: None,
            nv_enc_get_sequence_param_ex: ptr::null_mut(),
            nv_enc_restore_encoder_state: ptr::null_mut(),
            nv_enc_lookahead_picture: ptr::null_mut(),
            reserved2: [ptr::null_mut(); 275],
        }
    }
}

/// Verified non-null subset of NVENC API 13.0 entry points populated by `NvEncodeAPICreateInstance`.
pub(crate) struct NvencFns {
    pub(crate) open_encode_session_ex: PfnOpenEncodeSessionEx,
    pub(crate) get_encode_caps: PfnGetEncodeCaps,
    pub(crate) get_encode_preset_config_ex: PfnGetEncodePresetConfigEx,
    pub(crate) initialize_encoder: PfnInitializeEncoder,
    pub(crate) set_io_cuda_streams: PfnSetIoCudaStreams,
    pub(crate) create_bitstream_buffer: PfnCreateBitstreamBuffer,
    pub(crate) destroy_bitstream_buffer: PfnDestroyBitstreamBuffer,
    pub(crate) lock_bitstream: PfnLockBitstream,
    pub(crate) unlock_bitstream: PfnUnlockBitstream,
    pub(crate) register_resource: PfnRegisterResource,
    pub(crate) unregister_resource: PfnUnregisterResource,
    pub(crate) map_input_resource: PfnMapInputResource,
    pub(crate) unmap_input_resource: PfnUnmapInputResource,
    pub(crate) encode_picture: PfnEncodePicture,
    pub(crate) get_sequence_params: PfnGetSequenceParams,
    pub(crate) reconfigure_encoder: PfnReconfigureEncoder,
    pub(crate) destroy_encoder: PfnDestroyEncoder,
    pub(crate) get_last_error_string: PfnGetLastErrorString,
}

impl NvencFns {
    fn from_list(list: &NvEncodeApiFunctionList) -> Result<Self, MediaError> {
        let missing = |name: &str| {
            MediaError::BackendUnavailable(format!(
                "{NVENCODE_LIBRARY}: function list missing required symbol {name}"
            ))
        };
        Ok(Self {
            open_encode_session_ex: list
                .nv_enc_open_encode_session_ex
                .ok_or_else(|| missing("nvEncOpenEncodeSessionEx"))?,
            get_encode_caps: list
                .nv_enc_get_encode_caps
                .ok_or_else(|| missing("nvEncGetEncodeCaps"))?,
            get_encode_preset_config_ex: list
                .nv_enc_get_encode_preset_config_ex
                .ok_or_else(|| missing("nvEncGetEncodePresetConfigEx"))?,
            initialize_encoder: list
                .nv_enc_initialize_encoder
                .ok_or_else(|| missing("nvEncInitializeEncoder"))?,
            set_io_cuda_streams: list
                .nv_enc_set_io_cuda_streams
                .ok_or_else(|| missing("nvEncSetIOCudaStreams"))?,
            create_bitstream_buffer: list
                .nv_enc_create_bitstream_buffer
                .ok_or_else(|| missing("nvEncCreateBitstreamBuffer"))?,
            destroy_bitstream_buffer: list
                .nv_enc_destroy_bitstream_buffer
                .ok_or_else(|| missing("nvEncDestroyBitstreamBuffer"))?,
            lock_bitstream: list
                .nv_enc_lock_bitstream
                .ok_or_else(|| missing("nvEncLockBitstream"))?,
            unlock_bitstream: list
                .nv_enc_unlock_bitstream
                .ok_or_else(|| missing("nvEncUnlockBitstream"))?,
            register_resource: list
                .nv_enc_register_resource
                .ok_or_else(|| missing("nvEncRegisterResource"))?,
            unregister_resource: list
                .nv_enc_unregister_resource
                .ok_or_else(|| missing("nvEncUnregisterResource"))?,
            map_input_resource: list
                .nv_enc_map_input_resource
                .ok_or_else(|| missing("nvEncMapInputResource"))?,
            unmap_input_resource: list
                .nv_enc_unmap_input_resource
                .ok_or_else(|| missing("nvEncUnmapInputResource"))?,
            encode_picture: list
                .nv_enc_encode_picture
                .ok_or_else(|| missing("nvEncEncodePicture"))?,
            get_sequence_params: list
                .nv_enc_get_sequence_params
                .ok_or_else(|| missing("nvEncGetSequenceParams"))?,
            reconfigure_encoder: list
                .nv_enc_reconfigure_encoder
                .ok_or_else(|| missing("nvEncReconfigureEncoder"))?,
            destroy_encoder: list
                .nv_enc_destroy_encoder
                .ok_or_else(|| missing("nvEncDestroyEncoder"))?,
            get_last_error_string: list
                .nv_enc_get_last_error_string
                .ok_or_else(|| missing("nvEncGetLastErrorString"))?,
        })
    }
}

type PfnGetMaxSupportedVersion = unsafe extern "system" fn(*mut c_uint) -> NvencStatus;
type PfnCreateInstance = unsafe extern "system" fn(*mut NvEncodeApiFunctionList) -> NvencStatus;

/// Process-wide loaded `libnvidia-encode` / `nvEncodeAPI64.dll` function table.
///
/// Thread safety: immutable after construction (`Send + Sync`); the underlying library handle
/// stays open for the lifetime of the process.
pub(crate) struct NvencLib {
    pub(crate) fns: NvencFns,
    pub(crate) max_driver_version: u32,
    _lib: Library,
}

#[allow(unsafe_code)]
// SAFETY: `NvencLib` holds only immutable function pointers and a process-global `Library` handle.
unsafe impl Send for NvencLib {}
#[allow(unsafe_code)]
// SAFETY: as above; never mutated after load.
unsafe impl Sync for NvencLib {}

impl fmt::Debug for NvencLib {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NvencLib")
            .field("driver_major", &(self.max_driver_version >> 4))
            .field("driver_minor", &(self.max_driver_version & 0xf))
            .finish()
    }
}

/// Refuses a driver whose maximum NVENC API version (`major << 4 | minor`) is below the version
/// this crate's structures are built for.
pub(crate) fn check_driver_api_version(max_driver_version: u32) -> Result<(), MediaError> {
    if max_driver_version >= NVENCAPI_MIN_DRIVER_VERSION {
        return Ok(());
    }
    Err(MediaError::Unsupported(format!(
        "{NVENCODE_LIBRARY}: driver supports NVENC API {}.{}, requires NVENC API {}.{} or newer",
        max_driver_version >> 4,
        max_driver_version & 0xf,
        NVENCAPI_MAJOR_VERSION,
        NVENCAPI_MINOR_VERSION
    )))
}

impl NvencLib {
    /// Loads `libnvidia-encode` / `nvEncodeAPI64.dll`, checks driver API version compatibility,
    /// and populates the NVENC function table without caching.
    pub(crate) fn load() -> Result<Arc<Self>, MediaError> {
        #[allow(unsafe_code)]
        // SAFETY: `NVENCODE_LIBRARY` is the system's NVIDIA video encode library (searched in the
        // system directory only on Windows via `Library::open`) and stays loaded for the process.
        let lib =
            unsafe { Library::open(NVENCODE_LIBRARY) }.map_err(MediaError::BackendUnavailable)?;

        let max_ver_ptr = lib
            .require(c"NvEncodeAPIGetMaxSupportedVersion")
            .map_err(|reason| {
                MediaError::BackendUnavailable(format!("{NVENCODE_LIBRARY}: {reason}"))
            })?;
        let create_ptr = lib
            .require(c"NvEncodeAPICreateInstance")
            .map_err(|reason| {
                MediaError::BackendUnavailable(format!("{NVENCODE_LIBRARY}: {reason}"))
            })?;

        #[allow(unsafe_code)]
        // SAFETY: both symbols were resolved from `NVENCODE_LIBRARY` with these exact C signatures.
        let (get_max_version, create_instance) = unsafe {
            (
                std::mem::transmute::<*mut c_void, PfnGetMaxSupportedVersion>(max_ver_ptr),
                std::mem::transmute::<*mut c_void, PfnCreateInstance>(create_ptr),
            )
        };

        let mut max_driver_version: c_uint = 0;
        #[allow(unsafe_code)]
        // SAFETY: `max_driver_version` is a valid out pointer.
        let status = unsafe { get_max_version(&mut max_driver_version) };
        if status != NV_ENC_SUCCESS {
            return Err(MediaError::BackendUnavailable(format!(
                "{NVENCODE_LIBRARY}: NvEncodeAPIGetMaxSupportedVersion failed with {} ({status})",
                status_name(status)
            )));
        }
        check_driver_api_version(max_driver_version)?;

        let mut list = Box::new(NvEncodeApiFunctionList {
            version: NV_ENCODE_API_FUNCTION_LIST_VER,
            ..NvEncodeApiFunctionList::default()
        });
        #[allow(unsafe_code)]
        // SAFETY: `list` is versioned with `NV_ENCODE_API_FUNCTION_LIST_VER` for the driver to fill.
        let status = unsafe { create_instance(&mut *list) };
        if status != NV_ENC_SUCCESS {
            return Err(MediaError::BackendUnavailable(format!(
                "{NVENCODE_LIBRARY}: NvEncodeAPICreateInstance failed with {} ({status})",
                status_name(status)
            )));
        }

        let fns = NvencFns::from_list(&list)?;
        Ok(Arc::new(Self {
            fns,
            max_driver_version,
            _lib: lib,
        }))
    }

    /// Returns the process-wide NVENC library, loading it on first use.
    ///
    /// A failed load is not cached so later calls retry.
    pub(crate) fn shared() -> Result<Arc<Self>, MediaError> {
        static LOADED: OnceLock<Arc<NvencLib>> = OnceLock::new();
        static LOADING: LifecycleMutex<()> = LifecycleMutex::new(());

        if let Some(lib) = LOADED.get() {
            return Ok(lib.clone());
        }
        let _cold = HotScope::leave();
        let _guard = LOADING.lock();
        if let Some(lib) = LOADED.get() {
            return Ok(lib.clone());
        }
        let lib = Self::load()?;
        let _ = LOADED.set(lib.clone());
        Ok(lib)
    }

    /// Queries the session's last error detail string, returning an empty string if unavailable.
    ///
    /// # Safety
    /// `encoder` must be a live `NV_ENCODE_API_HANDLE` with its CUDA context current.
    #[allow(unsafe_code)]
    pub(crate) unsafe fn last_error_detail(&self, encoder: *mut c_void) -> String {
        if encoder.is_null() {
            return String::new();
        }
        // SAFETY: caller upholds that `encoder` is live; driver returns a NUL-terminated string
        // valid until the next NVENC call on this session, or null.
        let ptr = unsafe { (self.fns.get_last_error_string)(encoder) };
        if ptr.is_null() {
            return String::new();
        }
        // SAFETY: non-null C string returned by `nvEncGetLastErrorString`.
        unsafe { CStr::from_ptr(ptr) }
            .to_string_lossy()
            .into_owned()
    }
}

#[cfg(test)]
#[path = "../../tests/unit/nvenc/ffi.rs"]
mod tests;
