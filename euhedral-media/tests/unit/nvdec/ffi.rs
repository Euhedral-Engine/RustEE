//! ABI layout, field offset, and discriminant unit tests for `libnvcuvid` FFI bindings.
//!
//! Runs without opening a GPU or loading `libnvcuvid`.

use std::mem::{align_of, offset_of, size_of};

use super::{
    CUDA_ERROR_NOT_SUPPORTED, CUDA_SUCCESS, CUDA_VIDEO_CHROMA_FORMAT_420,
    CUDA_VIDEO_CHROMA_FORMAT_444, CUDA_VIDEO_CODEC_AV1, CUDA_VIDEO_CODEC_H264,
    CUDA_VIDEO_CODEC_HEVC, CUDA_VIDEO_CODEC_JPEG, CUDA_VIDEO_CODEC_MPEG1, CUDA_VIDEO_CODEC_MPEG2,
    CUDA_VIDEO_CODEC_MPEG4, CUDA_VIDEO_CODEC_VC1, CUDA_VIDEO_CODEC_VP8, CUDA_VIDEO_CODEC_VP9,
    CUDA_VIDEO_CREATE_PREFER_CUVID, CUDA_VIDEO_DEINTERLACE_MODE_WEAVE,
    CUDA_VIDEO_SURFACE_FORMAT_NV12, CUDA_VIDEO_SURFACE_FORMAT_P016,
    CUDA_VIDEO_SURFACE_FORMAT_YUV444, CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT,
    CUVID_DECODE_STATUS_ERROR, CUVID_DECODE_STATUS_ERROR_CONCEALED,
    CUVID_DECODE_STATUS_IN_PROGRESS, CUVID_DECODE_STATUS_INVALID, CUVID_DECODE_STATUS_SUCCESS,
    CUVID_PKT_DISCONTINUITY, CUVID_PKT_ENDOFPICTURE, CUVID_PKT_ENDOFSTREAM, CUVID_PKT_TIMESTAMP,
    CuVideoFormat, CuvidDecodeCaps, CuvidDecodeCreateInfo, CuvidGetDecodeStatus,
    CuvidParserDispInfo, CuvidParserParams, CuvidPicParams, CuvidProcParams,
    CuvidReconfigureDecoderInfo, CuvidSourceDataPacket, NVCUVID_LIBRARY, NvcuvidLib, codec_to_cuda,
    pixel_format_to_cuda,
};
use crate::error::MediaError;
use crate::types::{PixelFormat, VideoCodec};

#[test]
fn nvcuvid_discriminants_and_constants_match_sdk() {
    assert_eq!(CUDA_SUCCESS, 0);
    assert_eq!(CUDA_ERROR_NOT_SUPPORTED, 801);
    assert_eq!(CUDA_VIDEO_CODEC_MPEG1, 0);
    assert_eq!(CUDA_VIDEO_CODEC_MPEG2, 1);
    assert_eq!(CUDA_VIDEO_CODEC_MPEG4, 2);
    assert_eq!(CUDA_VIDEO_CODEC_VC1, 3);
    assert_eq!(CUDA_VIDEO_CODEC_H264, 4);
    assert_eq!(CUDA_VIDEO_CODEC_JPEG, 5);
    assert_eq!(CUDA_VIDEO_CODEC_HEVC, 8);
    assert_eq!(CUDA_VIDEO_CODEC_VP8, 9);
    assert_eq!(CUDA_VIDEO_CODEC_VP9, 10);
    assert_eq!(CUDA_VIDEO_CODEC_AV1, 11);
    assert_eq!(CUDA_VIDEO_SURFACE_FORMAT_NV12, 0);
    assert_eq!(CUDA_VIDEO_SURFACE_FORMAT_P016, 1);
    assert_eq!(CUDA_VIDEO_SURFACE_FORMAT_YUV444, 2);
    assert_eq!(CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT, 3);
    assert_eq!(CUDA_VIDEO_CHROMA_FORMAT_420, 1);
    assert_eq!(CUDA_VIDEO_CHROMA_FORMAT_444, 3);
    assert_eq!(CUDA_VIDEO_DEINTERLACE_MODE_WEAVE, 0);
    assert_eq!(CUDA_VIDEO_CREATE_PREFER_CUVID, 4);
    assert_eq!(CUVID_DECODE_STATUS_INVALID, 0);
    assert_eq!(CUVID_DECODE_STATUS_IN_PROGRESS, 1);
    assert_eq!(CUVID_DECODE_STATUS_SUCCESS, 2);
    assert_eq!(CUVID_DECODE_STATUS_ERROR, 8);
    assert_eq!(CUVID_DECODE_STATUS_ERROR_CONCEALED, 9);
    assert_eq!(CUVID_PKT_ENDOFSTREAM, 1);
    assert_eq!(CUVID_PKT_TIMESTAMP, 2);
    assert_eq!(CUVID_PKT_DISCONTINUITY, 4);
    assert_eq!(CUVID_PKT_ENDOFPICTURE, 8);

    #[cfg(windows)]
    assert_eq!(NVCUVID_LIBRARY, "nvcuvid.dll");
    #[cfg(not(windows))]
    assert_eq!(NVCUVID_LIBRARY, "libnvcuvid.so.1");
}

#[test]
fn fixed_width_nvcuvid_structs_match_64bit_abi() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(size_of::<CuvidDecodeCaps>(), 88);
        assert_eq!(align_of::<CuvidDecodeCaps>(), 4);
        assert_eq!(offset_of!(CuvidDecodeCaps, is_supported), 24);
        assert_eq!(offset_of!(CuvidDecodeCaps, output_format_mask), 26);
        assert_eq!(offset_of!(CuvidDecodeCaps, max_width), 28);
        assert_eq!(offset_of!(CuvidDecodeCaps, max_height), 32);
        assert_eq!(offset_of!(CuvidDecodeCaps, min_width), 40);
        assert_eq!(offset_of!(CuvidDecodeCaps, reserved3), 48);

        assert_eq!(size_of::<CuvidReconfigureDecoderInfo>(), 128);
        assert_eq!(align_of::<CuvidReconfigureDecoderInfo>(), 4);
        assert_eq!(
            offset_of!(CuvidReconfigureDecoderInfo, num_decode_surfaces),
            16
        );
        assert_eq!(offset_of!(CuvidReconfigureDecoderInfo, display_area), 68);
        assert_eq!(offset_of!(CuvidReconfigureDecoderInfo, target_rect), 76);
        assert_eq!(offset_of!(CuvidReconfigureDecoderInfo, reserved2), 84);

        assert_eq!(size_of::<CuvidGetDecodeStatus>(), 192);
        assert_eq!(align_of::<CuvidGetDecodeStatus>(), 8);
        assert_eq!(offset_of!(CuvidGetDecodeStatus, decode_status), 0);
        assert_eq!(offset_of!(CuvidGetDecodeStatus, p_reserved), 128);

        assert_eq!(size_of::<CuvidProcParams>(), 264);
        assert_eq!(align_of::<CuvidProcParams>(), 8);
        assert_eq!(offset_of!(CuvidProcParams, raw_input_dptr), 24);
        assert_eq!(offset_of!(CuvidProcParams, raw_output_dptr), 40);
        assert_eq!(offset_of!(CuvidProcParams, output_stream), 56);
        assert_eq!(offset_of!(CuvidProcParams, histogram_dptr), 248);
        assert_eq!(offset_of!(CuvidProcParams, reserved2), 256);

        assert_eq!(size_of::<CuVideoFormat>(), 64);
        assert_eq!(align_of::<CuVideoFormat>(), 4);
        assert_eq!(offset_of!(CuVideoFormat, bit_depth_luma_minus8), 13);
        assert_eq!(offset_of!(CuVideoFormat, min_num_decode_surfaces), 15);
        assert_eq!(offset_of!(CuVideoFormat, coded_width), 16);
        assert_eq!(offset_of!(CuVideoFormat, display_area), 24);
        assert_eq!(offset_of!(CuVideoFormat, chroma_format), 40);
        assert_eq!(offset_of!(CuVideoFormat, video_signal_description), 56);
        assert_eq!(offset_of!(CuVideoFormat, seqhdr_data_length), 60);

        assert_eq!(size_of::<CuvidPicParams>(), 184);
        assert_eq!(align_of::<CuvidPicParams>(), 8);
        assert_eq!(offset_of!(CuvidPicParams, curr_pic_idx), 8);
        assert_eq!(offset_of!(CuvidPicParams, bitstream_data), 32);
        assert_eq!(offset_of!(CuvidPicParams, reserved), 64);

        assert_eq!(size_of::<CuvidParserDispInfo>(), 24);
        assert_eq!(align_of::<CuvidParserDispInfo>(), 8);
        assert_eq!(offset_of!(CuvidParserDispInfo, picture_index), 0);
        assert_eq!(offset_of!(CuvidParserDispInfo, timestamp), 16);

        assert_eq!(size_of::<CuvidParserParams>(), 136);
        assert_eq!(align_of::<CuvidParserParams>(), 8);
        assert_eq!(offset_of!(CuvidParserParams, max_display_delay), 16);
        assert_eq!(offset_of!(CuvidParserParams, reserved1), 24);
        assert_eq!(offset_of!(CuvidParserParams, user_data), 40);
        assert_eq!(offset_of!(CuvidParserParams, sequence_callback), 48);
        assert_eq!(offset_of!(CuvidParserParams, decode_picture), 56);
        assert_eq!(offset_of!(CuvidParserParams, display_picture), 64);
        assert_eq!(offset_of!(CuvidParserParams, ext_video_info), 128);
    }
}

#[test]
fn ulong_bearing_nvcuvid_structs_match_platform_abi() {
    #[cfg(all(unix, target_pointer_width = "64"))]
    {
        assert_eq!(size_of::<CuvidDecodeCreateInfo>(), 176);
        assert_eq!(align_of::<CuvidDecodeCreateInfo>(), 8);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, codec_type), 24);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, creation_flags), 32);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, display_area), 80);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, output_format), 88);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, target_width), 96);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, vid_lock), 120);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, target_rect), 128);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, enable_histogram), 136);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, reserved2), 144);

        assert_eq!(size_of::<CuvidSourceDataPacket>(), 32);
        assert_eq!(align_of::<CuvidSourceDataPacket>(), 8);
        assert_eq!(offset_of!(CuvidSourceDataPacket, flags), 0);
        assert_eq!(offset_of!(CuvidSourceDataPacket, payload_size), 8);
        assert_eq!(offset_of!(CuvidSourceDataPacket, payload), 16);
        assert_eq!(offset_of!(CuvidSourceDataPacket, timestamp), 24);
    }

    #[cfg(all(windows, target_pointer_width = "64"))]
    {
        assert_eq!(size_of::<CuvidDecodeCreateInfo>(), 112);
        assert_eq!(align_of::<CuvidDecodeCreateInfo>(), 8);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, codec_type), 12);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, creation_flags), 20);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, display_area), 44);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, output_format), 52);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, target_width), 60);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, vid_lock), 72);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, target_rect), 80);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, enable_histogram), 88);
        assert_eq!(offset_of!(CuvidDecodeCreateInfo, reserved2), 92);

        assert_eq!(size_of::<CuvidSourceDataPacket>(), 24);
        assert_eq!(align_of::<CuvidSourceDataPacket>(), 8);
        assert_eq!(offset_of!(CuvidSourceDataPacket, flags), 0);
        assert_eq!(offset_of!(CuvidSourceDataPacket, payload_size), 4);
        assert_eq!(offset_of!(CuvidSourceDataPacket, payload), 8);
        assert_eq!(offset_of!(CuvidSourceDataPacket, timestamp), 16);
    }
}

#[test]
fn codec_and_pixel_format_mappings_cover_all_supported_variants() {
    assert_eq!(codec_to_cuda(VideoCodec::Mpeg1), Ok(CUDA_VIDEO_CODEC_MPEG1));
    assert_eq!(codec_to_cuda(VideoCodec::Mpeg2), Ok(CUDA_VIDEO_CODEC_MPEG2));
    assert_eq!(codec_to_cuda(VideoCodec::Mpeg4), Ok(CUDA_VIDEO_CODEC_MPEG4));
    assert_eq!(codec_to_cuda(VideoCodec::Vc1), Ok(CUDA_VIDEO_CODEC_VC1));
    assert_eq!(codec_to_cuda(VideoCodec::H264), Ok(CUDA_VIDEO_CODEC_H264));
    assert_eq!(codec_to_cuda(VideoCodec::Jpeg), Ok(CUDA_VIDEO_CODEC_JPEG));
    assert_eq!(codec_to_cuda(VideoCodec::Hevc), Ok(CUDA_VIDEO_CODEC_HEVC));
    assert_eq!(codec_to_cuda(VideoCodec::Vp8), Ok(CUDA_VIDEO_CODEC_VP8));
    assert_eq!(codec_to_cuda(VideoCodec::Vp9), Ok(CUDA_VIDEO_CODEC_VP9));
    assert_eq!(codec_to_cuda(VideoCodec::Av1), Ok(CUDA_VIDEO_CODEC_AV1));

    assert_eq!(
        pixel_format_to_cuda(PixelFormat::Nv12),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_NV12)
    );
    assert_eq!(
        pixel_format_to_cuda(PixelFormat::P010),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_P016)
    );
    assert_eq!(
        pixel_format_to_cuda(PixelFormat::Yuv444P8),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_YUV444)
    );
    assert_eq!(
        pixel_format_to_cuda(PixelFormat::Yuv444P10),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT)
    );
    assert_eq!(
        pixel_format_to_cuda(PixelFormat::P012),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_P016)
    );
    assert_eq!(pixel_format_to_cuda(PixelFormat::Nv16), Ok(4));
    assert_eq!(pixel_format_to_cuda(PixelFormat::P210), Ok(5));
    assert_eq!(
        pixel_format_to_cuda(PixelFormat::Yuv444P12),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT)
    );
    for unsupported in [
        PixelFormat::Rgba8,
        PixelFormat::Bgra8,
        PixelFormat::Rgba10,
        PixelFormat::Bgra10,
        PixelFormat::Iyuv,
    ] {
        assert!(
            matches!(
                pixel_format_to_cuda(unsupported),
                Err(MediaError::Unsupported(_))
            ),
            "expected Unsupported for {unsupported:?}"
        );
    }
}

#[test]
fn nvcuvid_lib_is_send_and_sync() {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<NvcuvidLib>();
}
