//! Runtime-loaded NVIDIA Video Codec SDK (`libnvcuvid`) FFI bindings and ABI structures.
//!
//! Uses `euhedral_memory::cuda::loader::Library` to load `libnvcuvid.so.1` on Unix or
//! `nvcuvid.dll` on Windows at runtime without link-time SDK dependencies.

use std::ffi::{
    CStr, c_int, c_longlong, c_short, c_uchar, c_uint, c_ulong, c_ulonglong, c_ushort, c_void,
};
use std::fmt;
use std::sync::{Arc, OnceLock};

use euhedral_data_structures::sync::{HotScope, LifecycleMutex};
use euhedral_memory::cuda::loader::Library;
use euhedral_memory::cuda::{CuResult, CuStream};

use crate::error::MediaError;
use crate::types::{PixelFormat, VideoCodec};

/// Dynamic library name loaded for NVDEC: `libnvcuvid.so.1` on Unix, `nvcuvid.dll` on Windows.
pub const NVCUVID_LIBRARY: &str = if cfg!(windows) {
    "nvcuvid.dll"
} else {
    "libnvcuvid.so.1"
};

pub(crate) type CuVideoDecoder = *mut c_void;
pub(crate) type CuVideoParser = *mut c_void;
pub(crate) type CuVideoCtxLock = *mut c_void;
pub(crate) type CuVideoTimestamp = c_longlong;

pub(crate) type CudaVideoCodec = c_uint;
pub(crate) type CudaVideoSurfaceFormat = c_uint;
pub(crate) type CudaVideoChromaFormat = c_uint;
pub(crate) type CudaVideoDeinterlaceMode = c_uint;
pub(crate) type CudaVideoCreateFlags = c_uint;
pub(crate) type CuvidDecodeStatus = c_uint;
pub(crate) type CuVideoPacketFlags = c_uint;

pub(crate) const CUDA_SUCCESS: CuResult = 0;
pub(crate) const CUDA_ERROR_OUT_OF_MEMORY: CuResult = 2;
pub(crate) const CUDA_ERROR_INVALID_HANDLE: CuResult = 400;
pub(crate) const CUDA_ERROR_NOT_SUPPORTED: CuResult = 801;

// `cudaVideoCodec` discriminants from NVIDIA `cuviddec.h`.
pub(crate) const CUDA_VIDEO_CODEC_MPEG1: CudaVideoCodec = 0;
pub(crate) const CUDA_VIDEO_CODEC_MPEG2: CudaVideoCodec = 1;
pub(crate) const CUDA_VIDEO_CODEC_MPEG4: CudaVideoCodec = 2;
pub(crate) const CUDA_VIDEO_CODEC_VC1: CudaVideoCodec = 3;
pub(crate) const CUDA_VIDEO_CODEC_H264: CudaVideoCodec = 4;
pub(crate) const CUDA_VIDEO_CODEC_JPEG: CudaVideoCodec = 5;
pub(crate) const CUDA_VIDEO_CODEC_HEVC: CudaVideoCodec = 8;
pub(crate) const CUDA_VIDEO_CODEC_VP8: CudaVideoCodec = 9;
pub(crate) const CUDA_VIDEO_CODEC_VP9: CudaVideoCodec = 10;
pub(crate) const CUDA_VIDEO_CODEC_AV1: CudaVideoCodec = 11;

// `cudaVideoSurfaceFormat` discriminants.
pub(crate) const CUDA_VIDEO_SURFACE_FORMAT_NV12: CudaVideoSurfaceFormat = 0;
pub(crate) const CUDA_VIDEO_SURFACE_FORMAT_P016: CudaVideoSurfaceFormat = 1;
pub(crate) const CUDA_VIDEO_SURFACE_FORMAT_YUV444: CudaVideoSurfaceFormat = 2;
pub(crate) const CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT: CudaVideoSurfaceFormat = 3;
pub(crate) const CUDA_VIDEO_SURFACE_FORMAT_NV16: CudaVideoSurfaceFormat = 4;
pub(crate) const CUDA_VIDEO_SURFACE_FORMAT_P216: CudaVideoSurfaceFormat = 5;

// `cudaVideoChromaFormat` discriminants.
pub(crate) const CUDA_VIDEO_CHROMA_FORMAT_420: CudaVideoChromaFormat = 1;
pub(crate) const CUDA_VIDEO_CHROMA_FORMAT_422: CudaVideoChromaFormat = 2;
pub(crate) const CUDA_VIDEO_CHROMA_FORMAT_444: CudaVideoChromaFormat = 3;

// `cudaVideoDeinterlaceMode` discriminants.
pub(crate) const CUDA_VIDEO_DEINTERLACE_MODE_WEAVE: CudaVideoDeinterlaceMode = 0;

// `cudaVideoCreateFlags` discriminants.
pub(crate) const CUDA_VIDEO_CREATE_PREFER_CUVID: CudaVideoCreateFlags = 4;

// `cuvidDecodeStatus` discriminants.
pub(crate) const CUVID_DECODE_STATUS_INVALID: CuvidDecodeStatus = 0;
pub(crate) const CUVID_DECODE_STATUS_IN_PROGRESS: CuvidDecodeStatus = 1;
pub(crate) const CUVID_DECODE_STATUS_SUCCESS: CuvidDecodeStatus = 2;
pub(crate) const CUVID_DECODE_STATUS_ERROR: CuvidDecodeStatus = 8;
pub(crate) const CUVID_DECODE_STATUS_ERROR_CONCEALED: CuvidDecodeStatus = 9;

// `CUvideopacketflags` bitflags.
pub(crate) const CUVID_PKT_ENDOFSTREAM: CuVideoPacketFlags = 1;
pub(crate) const CUVID_PKT_TIMESTAMP: CuVideoPacketFlags = 2;
pub(crate) const CUVID_PKT_DISCONTINUITY: CuVideoPacketFlags = 4;
pub(crate) const CUVID_PKT_ENDOFPICTURE: CuVideoPacketFlags = 8;

/// Maps a [`VideoCodec`] to its NVIDIA `cudaVideoCodec` discriminant.
///
/// # Errors
///
/// Returns [`MediaError::Unsupported`] for codecs without an NVDEC mapping.
pub fn codec_to_cuda(codec: VideoCodec) -> Result<u32, MediaError> {
    match codec {
        VideoCodec::Mpeg1 => Ok(CUDA_VIDEO_CODEC_MPEG1),
        VideoCodec::Mpeg2 => Ok(CUDA_VIDEO_CODEC_MPEG2),
        VideoCodec::Mpeg4 => Ok(CUDA_VIDEO_CODEC_MPEG4),
        VideoCodec::Vc1 => Ok(CUDA_VIDEO_CODEC_VC1),
        VideoCodec::H264 => Ok(CUDA_VIDEO_CODEC_H264),
        VideoCodec::Jpeg => Ok(CUDA_VIDEO_CODEC_JPEG),
        VideoCodec::Hevc => Ok(CUDA_VIDEO_CODEC_HEVC),
        VideoCodec::Vp8 => Ok(CUDA_VIDEO_CODEC_VP8),
        VideoCodec::Vp9 => Ok(CUDA_VIDEO_CODEC_VP9),
        VideoCodec::Av1 => Ok(CUDA_VIDEO_CODEC_AV1),
    }
}

/// Maps a [`PixelFormat`] to its NVIDIA `cudaVideoSurfaceFormat` discriminant for 4:2:0 or 4:4:4
/// decode.
///
/// # Errors
///
/// Returns [`MediaError::Unsupported`] for pixel formats other than `Nv12`, `P010`, `P012`,
/// `Nv16`, `P210`, `Yuv444P8`, `Yuv444P10`, and `Yuv444P12`.
pub fn pixel_format_to_cuda(pixel_format: PixelFormat) -> Result<u32, MediaError> {
    match pixel_format {
        PixelFormat::Nv12 => Ok(CUDA_VIDEO_SURFACE_FORMAT_NV12),
        PixelFormat::P010 | PixelFormat::P012 => Ok(CUDA_VIDEO_SURFACE_FORMAT_P016),
        PixelFormat::Nv16 => Ok(CUDA_VIDEO_SURFACE_FORMAT_NV16),
        PixelFormat::P210 => Ok(CUDA_VIDEO_SURFACE_FORMAT_P216),
        PixelFormat::Yuv444P8 => Ok(CUDA_VIDEO_SURFACE_FORMAT_YUV444),
        PixelFormat::Yuv444P10 | PixelFormat::Yuv444P12 => {
            Ok(CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT)
        }
        other => Err(MediaError::Unsupported(format!(
            "nvdec output does not support pixel format {other:?}; expected Nv12, P010, P012, Nv16, P210, Yuv444P8, Yuv444P10, or Yuv444P12"
        ))),
    }
}

/// Short rectangle used inside `CUVIDDECODECREATEINFO` and `CUVIDRECONFIGUREDECODERINFO`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct CuvidShortRect {
    pub left: c_short,
    pub top: c_short,
    pub right: c_short,
    pub bottom: c_short,
}

/// Integer rectangle used inside `CUVIDEOFORMAT`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct CuvidIntRect {
    pub left: c_int,
    pub top: c_int,
    pub right: c_int,
    pub bottom: c_int,
}

/// Frame rate ratio inside `CUVIDEOFORMAT`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct CuvidFrameRate {
    pub numerator: c_uint,
    pub denominator: c_uint,
}

/// Display aspect ratio inside `CUVIDEOFORMAT`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct CuvidAspectRatio {
    pub x: c_int,
    pub y: c_int,
}

/// Video signal description bitfield and H.273 fields inside `CUVIDEOFORMAT`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct CuvidVideoSignalDescription {
    pub format_and_range: c_uchar,
    pub color_primaries: c_uchar,
    pub transfer_characteristics: c_uchar,
    pub matrix_coefficients: c_uchar,
}

/// `CUVIDDECODECAPS`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CuvidDecodeCaps {
    pub codec_type: CudaVideoCodec,
    pub chroma_format: CudaVideoChromaFormat,
    pub bit_depth_minus8: c_uint,
    pub reserved1: [c_uint; 3],
    pub is_supported: c_uchar,
    pub num_nvdecs: c_uchar,
    pub output_format_mask: c_ushort,
    pub max_width: c_uint,
    pub max_height: c_uint,
    pub max_mb_count: c_uint,
    pub min_width: c_ushort,
    pub min_height: c_ushort,
    pub is_histogram_supported: c_uchar,
    pub counter_bit_depth: c_uchar,
    pub max_histogram_bins: c_ushort,
    pub reserved3: [c_uint; 10],
}

/// `CUVIDDECODECREATEINFO`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct CuvidDecodeCreateInfo {
    pub width: c_ulong,
    pub height: c_ulong,
    pub num_decode_surfaces: c_ulong,
    pub codec_type: CudaVideoCodec,
    pub chroma_format: CudaVideoChromaFormat,
    pub creation_flags: c_ulong,
    pub bit_depth_minus8: c_ulong,
    pub intra_decode_only: c_ulong,
    pub max_width: c_ulong,
    pub max_height: c_ulong,
    pub reserved1: c_ulong,
    pub display_area: CuvidShortRect,
    pub output_format: CudaVideoSurfaceFormat,
    pub deinterlace_mode: CudaVideoDeinterlaceMode,
    pub target_width: c_ulong,
    pub target_height: c_ulong,
    pub num_output_surfaces: c_ulong,
    pub vid_lock: CuVideoCtxLock,
    pub target_rect: CuvidShortRect,
    pub enable_histogram: c_ulong,
    pub reserved2: [c_ulong; 4],
}

impl Default for CuvidDecodeCreateInfo {
    fn default() -> Self {
        Self {
            width: 0,
            height: 0,
            num_decode_surfaces: 0,
            codec_type: 0,
            chroma_format: 0,
            creation_flags: 0,
            bit_depth_minus8: 0,
            intra_decode_only: 0,
            max_width: 0,
            max_height: 0,
            reserved1: 0,
            display_area: CuvidShortRect::default(),
            output_format: 0,
            deinterlace_mode: 0,
            target_width: 0,
            target_height: 0,
            num_output_surfaces: 0,
            vid_lock: std::ptr::null_mut(),
            target_rect: CuvidShortRect::default(),
            enable_histogram: 0,
            reserved2: [0; 4],
        }
    }
}

/// `CUVIDRECONFIGUREDECODERINFO`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CuvidReconfigureDecoderInfo {
    pub width: c_uint,
    pub height: c_uint,
    pub target_width: c_uint,
    pub target_height: c_uint,
    pub num_decode_surfaces: c_uint,
    pub reserved1: [c_uint; 12],
    pub display_area: CuvidShortRect,
    pub target_rect: CuvidShortRect,
    pub reserved2: [c_uint; 11],
}

/// `CUVIDGETDECODESTATUS`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct CuvidGetDecodeStatus {
    pub decode_status: CuvidDecodeStatus,
    pub reserved: [c_uint; 31],
    pub p_reserved: [*mut c_void; 8],
}

impl Default for CuvidGetDecodeStatus {
    fn default() -> Self {
        Self {
            decode_status: CUVID_DECODE_STATUS_INVALID,
            reserved: [0; 31],
            p_reserved: [std::ptr::null_mut(); 8],
        }
    }
}

/// `CUVIDPROCPARAMS`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct CuvidProcParams {
    pub progressive_frame: c_int,
    pub second_field: c_int,
    pub top_field_first: c_int,
    pub unpaired_field: c_int,
    pub reserved_flags: c_uint,
    pub reserved_zero: c_uint,
    pub raw_input_dptr: c_ulonglong,
    pub raw_input_pitch: c_uint,
    pub raw_input_format: c_uint,
    pub raw_output_dptr: c_ulonglong,
    pub raw_output_pitch: c_uint,
    pub reserved1: c_uint,
    pub output_stream: CuStream,
    pub reserved: [c_uint; 46],
    pub histogram_dptr: *mut c_ulonglong,
    pub reserved2: [*mut c_void; 1],
}

impl Default for CuvidProcParams {
    fn default() -> Self {
        Self {
            progressive_frame: 0,
            second_field: 0,
            top_field_first: 0,
            unpaired_field: 0,
            reserved_flags: 0,
            reserved_zero: 0,
            raw_input_dptr: 0,
            raw_input_pitch: 0,
            raw_input_format: 0,
            raw_output_dptr: 0,
            raw_output_pitch: 0,
            reserved1: 0,
            output_stream: std::ptr::null_mut(),
            reserved: [0; 46],
            histogram_dptr: std::ptr::null_mut(),
            reserved2: [std::ptr::null_mut(); 1],
        }
    }
}

/// `CUVIDEOFORMAT`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CuVideoFormat {
    pub codec: CudaVideoCodec,
    pub frame_rate: CuvidFrameRate,
    pub progressive_sequence: c_uchar,
    pub bit_depth_luma_minus8: c_uchar,
    pub bit_depth_chroma_minus8: c_uchar,
    pub min_num_decode_surfaces: c_uchar,
    pub coded_width: c_uint,
    pub coded_height: c_uint,
    pub display_area: CuvidIntRect,
    pub chroma_format: CudaVideoChromaFormat,
    pub bitrate: c_uint,
    pub display_aspect_ratio: CuvidAspectRatio,
    pub video_signal_description: CuvidVideoSignalDescription,
    pub seqhdr_data_length: c_uint,
}

/// Header prefix of `CUVIDPICPARAMS` (preceding the codec-specific union).
///
/// Only accessed via raw pointer supplied by the parser callback and passed straight through to
/// `cuvidDecodePicture`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct CuvidPicParams {
    pub pic_width_in_mbs: c_int,
    pub frame_height_in_mbs: c_int,
    pub curr_pic_idx: c_int,
    pub field_pic_flag: c_int,
    pub bottom_field_flag: c_int,
    pub second_field: c_int,
    pub bitstream_data_len: c_uint,
    pub bitstream_data: *const c_uchar,
    pub num_slices: c_uint,
    pub slice_data_offsets: *const c_uint,
    pub ref_pic_flag: c_int,
    pub intra_pic_flag: c_int,
    pub reserved: [c_uint; 30],
}

/// `CUVIDPARSERDISPINFO`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct CuvidParserDispInfo {
    pub picture_index: c_int,
    pub progressive_frame: c_int,
    pub top_field_first: c_int,
    pub repeat_first_field: c_int,
    pub timestamp: CuVideoTimestamp,
}

/// `CUVIDSOURCEDATAPACKET`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct CuvidSourceDataPacket {
    pub flags: c_ulong,
    pub payload_size: c_ulong,
    pub payload: *const c_uchar,
    pub timestamp: CuVideoTimestamp,
}

impl Default for CuvidSourceDataPacket {
    fn default() -> Self {
        Self {
            flags: 0,
            payload_size: 0,
            payload: std::ptr::null(),
            timestamp: 0,
        }
    }
}

pub(crate) type PfnVidSequenceCallback =
    Option<unsafe extern "system" fn(*mut c_void, *mut CuVideoFormat) -> c_int>;
pub(crate) type PfnVidDecodeCallback =
    Option<unsafe extern "system" fn(*mut c_void, *mut CuvidPicParams) -> c_int>;
pub(crate) type PfnVidDisplayCallback =
    Option<unsafe extern "system" fn(*mut c_void, *mut CuvidParserDispInfo) -> c_int>;

/// `CUVIDPARSERPARAMS`.
#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct CuvidParserParams {
    pub codec_type: CudaVideoCodec,
    pub max_num_decode_surfaces: c_uint,
    pub clock_rate: c_uint,
    pub error_threshold: c_uint,
    pub max_display_delay: c_uint,
    pub annexb_and_reserved: c_uint,
    pub reserved1: [c_uint; 4],
    pub user_data: *mut c_void,
    pub sequence_callback: PfnVidSequenceCallback,
    pub decode_picture: PfnVidDecodeCallback,
    pub display_picture: PfnVidDisplayCallback,
    pub get_operating_point: *mut c_void,
    pub get_sei_msg: *mut c_void,
    pub reserved2: [*mut c_void; 5],
    pub ext_video_info: *mut c_void,
}

impl Default for CuvidParserParams {
    fn default() -> Self {
        Self {
            codec_type: 0,
            max_num_decode_surfaces: 0,
            clock_rate: 0,
            error_threshold: 0,
            max_display_delay: 0,
            annexb_and_reserved: 0,
            reserved1: [0; 4],
            user_data: std::ptr::null_mut(),
            sequence_callback: None,
            decode_picture: None,
            display_picture: None,
            get_operating_point: std::ptr::null_mut(),
            get_sei_msg: std::ptr::null_mut(),
            reserved2: [std::ptr::null_mut(); 5],
            ext_video_info: std::ptr::null_mut(),
        }
    }
}

impl fmt::Debug for CuvidParserParams {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CuvidParserParams")
            .field("codec_type", &self.codec_type)
            .field("max_num_decode_surfaces", &self.max_num_decode_surfaces)
            .field("clock_rate", &self.clock_rate)
            .finish_non_exhaustive()
    }
}

macro_rules! cuvid_fns {
    ($( $field:ident : $sym:literal => fn($($arg:ty),*) ; )*) => {
        pub(crate) struct CuvidFns {
            $( pub(crate) $field: unsafe extern "system" fn($($arg),*) -> CuResult, )*
        }

        impl CuvidFns {
            #[allow(unsafe_code)]
            unsafe fn load(lib: &Library) -> Result<Self, MediaError> {
                Ok(Self {
                    $( $field: {
                        let name = CStr::from_bytes_with_nul(concat!($sym, "\0").as_bytes())
                            .map_err(|err| MediaError::BackendUnavailable(err.to_string()))?;
                        let ptr = lib.require(name).map_err(|reason| {
                            MediaError::BackendUnavailable(format!("{NVCUVID_LIBRARY}: {reason}"))
                        })?;
                        // SAFETY: `lib` is `libnvcuvid` (never closed for the process) and exports
                        // `$sym` with this exact NVIDIA Video Codec SDK C ABI signature.
                        unsafe {
                            std::mem::transmute::<
                                *mut c_void,
                                unsafe extern "system" fn($($arg),*) -> CuResult,
                            >(ptr)
                        }
                    }, )*
                })
            }
        }
    };
}

cuvid_fns! {
    create_video_parser: "cuvidCreateVideoParser" => fn(*mut CuVideoParser, *mut CuvidParserParams);
    parse_video_data: "cuvidParseVideoData" => fn(CuVideoParser, *mut CuvidSourceDataPacket);
    destroy_video_parser: "cuvidDestroyVideoParser" => fn(CuVideoParser);
    get_decoder_caps: "cuvidGetDecoderCaps" => fn(*mut CuvidDecodeCaps);
    create_decoder: "cuvidCreateDecoder" => fn(*mut CuVideoDecoder, *mut CuvidDecodeCreateInfo);
    destroy_decoder: "cuvidDestroyDecoder" => fn(CuVideoDecoder);
    decode_picture: "cuvidDecodePicture" => fn(CuVideoDecoder, *mut CuvidPicParams);
    get_decode_status: "cuvidGetDecodeStatus" => fn(CuVideoDecoder, c_int, *mut CuvidGetDecodeStatus);
    reconfigure_decoder: "cuvidReconfigureDecoder" => fn(CuVideoDecoder, *mut CuvidReconfigureDecoderInfo);
    map_video_frame: "cuvidMapVideoFrame64" => fn(CuVideoDecoder, c_int, *mut c_ulonglong, *mut c_uint, *mut CuvidProcParams);
    unmap_video_frame: "cuvidUnmapVideoFrame64" => fn(CuVideoDecoder, c_ulonglong);
}

/// Process-wide loaded `libnvcuvid` function table.
///
/// Thread safety: immutable after construction (`Send + Sync`); the underlying library handle
/// stays open for the lifetime of the process.
pub(crate) struct NvcuvidLib {
    pub(crate) fns: CuvidFns,
    _lib: Library,
}

impl fmt::Debug for NvcuvidLib {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("NvcuvidLib")
    }
}

impl NvcuvidLib {
    /// Loads `libnvcuvid` directly without caching.
    pub(crate) fn load() -> Result<Arc<Self>, MediaError> {
        #[allow(unsafe_code)]
        // SAFETY: `NVCUVID_LIBRARY` is the system's NVIDIA video decode library (searched in the
        // system directory only on Windows via `Library::open`) and stays loaded for the process.
        let lib =
            unsafe { Library::open(NVCUVID_LIBRARY) }.map_err(MediaError::BackendUnavailable)?;
        #[allow(unsafe_code)]
        // SAFETY: `lib` was just opened from `NVCUVID_LIBRARY` and is never unloaded.
        let fns = unsafe { CuvidFns::load(&lib)? };
        Ok(Arc::new(Self { fns, _lib: lib }))
    }

    /// Returns the process-wide `libnvcuvid` library, loading it on first use.
    ///
    /// A failed load is not cached so later calls retry.
    pub(crate) fn shared() -> Result<Arc<Self>, MediaError> {
        static LOADED: OnceLock<Arc<NvcuvidLib>> = OnceLock::new();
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
}

#[cfg(test)]
#[path = "../../tests/unit/nvdec/ffi.rs"]
mod tests;
