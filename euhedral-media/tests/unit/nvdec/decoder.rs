//! Unit tests for pure `NvdecDecoder` geometry, display-rect validation, and spare-surface logic.
//!
//! Runs without opening a GPU or loading `libnvcuvid`.

use super::{
    FrameCopyMeta, align_even_u32, build_plane_copy_plans, checked_display_rect,
    copy_row_bytes_420, copy_row_bytes_444, decode_pixel_format_params, has_spare_surface_for,
    stream_bit_depth, validate_stream_bit_depth, validate_stream_chroma,
};
use crate::error::MediaError;
use crate::nvdec::ffi::{
    CUDA_VIDEO_CHROMA_FORMAT_420, CUDA_VIDEO_CHROMA_FORMAT_422, CUDA_VIDEO_CHROMA_FORMAT_444,
    CUDA_VIDEO_SURFACE_FORMAT_NV12, CUDA_VIDEO_SURFACE_FORMAT_NV16, CUDA_VIDEO_SURFACE_FORMAT_P016,
    CUDA_VIDEO_SURFACE_FORMAT_P216, CUDA_VIDEO_SURFACE_FORMAT_YUV444,
    CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT, CuvidIntRect, CuvidShortRect,
};
use crate::surface::{SurfaceGuard, SurfaceLayout, SurfaceMemory, VideoSurface};
use crate::types::PixelFormat;

#[test]
fn has_spare_surface_for_never_deadlocks_when_spare_is_zero_or_one() {
    assert!(has_spare_surface_for(8, 8, 0));
    assert!(has_spare_surface_for(9, 8, 0));
    assert!(has_spare_surface_for(9, 8, 1));
    assert!(has_spare_surface_for(10, 8, 0));
    assert!(!has_spare_surface_for(10, 8, 1));
    assert!(has_spare_surface_for(12, 8, 2));
    assert!(!has_spare_surface_for(12, 8, 3));
}

#[test]
fn copy_row_bytes_420_computes_distinct_y_and_uv_widths_for_odd_dimensions() {
    // Even width 64: 8-bit NV12 -> Y=64, UV=64; 10-bit P010 -> Y=128, UV=128.
    assert_eq!(copy_row_bytes_420(64, 1), Ok((64, 64)));
    assert_eq!(copy_row_bytes_420(64, 2), Ok((128, 128)));

    // Odd width 63: 8-bit NV12 -> Y=63, UV=64 (32 chroma pairs * 2 bytes);
    // 10-bit P010 -> Y=126, UV=128 (32 chroma pairs * 4 bytes).
    assert_eq!(copy_row_bytes_420(63, 1), Ok((63, 64)));
    assert_eq!(copy_row_bytes_420(63, 2), Ok((126, 128)));

    assert_eq!(align_even_u32(63), Ok(64));
    assert_eq!(align_even_u32(64), Ok(64));
    assert!(matches!(
        align_even_u32(u32::MAX),
        Err(MediaError::Corrupt(_))
    ));
}

#[test]
fn checked_display_rect_validates_and_rejects_corrupt_bounds() {
    let valid = CuvidIntRect {
        left: 0,
        top: 0,
        right: 63,
        bottom: 47,
    };
    assert_eq!(
        checked_display_rect(valid, 64, 48),
        Ok((
            63,
            47,
            CuvidShortRect {
                left: 0,
                top: 0,
                right: 63,
                bottom: 47,
            },
            (0, 0, 63, 47)
        ))
    );

    // Empty display_area falls back to coded dimensions.
    assert_eq!(
        checked_display_rect(CuvidIntRect::default(), 64, 64),
        Ok((
            64,
            64,
            CuvidShortRect {
                left: 0,
                top: 0,
                right: 64,
                bottom: 64,
            },
            (0, 0, 64, 64)
        ))
    );

    // Negative coordinates, inverted bounds, and i16 overflow are refused as Corrupt.
    for bad in [
        CuvidIntRect {
            left: -1,
            top: 0,
            right: 64,
            bottom: 64,
        },
        CuvidIntRect {
            left: 10,
            top: 0,
            right: 5,
            bottom: 64,
        },
        CuvidIntRect {
            left: 0,
            top: 0,
            right: i32::from(i16::MAX) + 1,
            bottom: 64,
        },
    ] {
        assert!(
            matches!(
                checked_display_rect(bad, 64, 64),
                Err(MediaError::Corrupt(_))
            ),
            "expected Corrupt for {bad:?}"
        );
    }

    assert!(matches!(
        checked_display_rect(CuvidIntRect::default(), 0, 0),
        Err(MediaError::Corrupt(_))
    ));
}

#[test]
fn copy_row_bytes_444_and_chroma_validation_cover_420_and_444() {
    assert_eq!(copy_row_bytes_444(64, 1), Ok(64));
    assert_eq!(copy_row_bytes_444(63, 1), Ok(63));
    assert_eq!(copy_row_bytes_444(64, 2), Ok(128));
    assert_eq!(copy_row_bytes_444(63, 2), Ok(126));
    assert!(matches!(
        copy_row_bytes_444(u32::MAX, 2),
        Err(MediaError::InvalidConfig(_))
    ));

    assert_eq!(
        decode_pixel_format_params(PixelFormat::Nv12),
        Ok((
            CUDA_VIDEO_CHROMA_FORMAT_420,
            8,
            CUDA_VIDEO_SURFACE_FORMAT_NV12
        ))
    );
    assert_eq!(
        decode_pixel_format_params(PixelFormat::P010),
        Ok((
            CUDA_VIDEO_CHROMA_FORMAT_420,
            10,
            CUDA_VIDEO_SURFACE_FORMAT_P016
        ))
    );
    assert_eq!(
        decode_pixel_format_params(PixelFormat::Yuv444P8),
        Ok((
            CUDA_VIDEO_CHROMA_FORMAT_444,
            8,
            CUDA_VIDEO_SURFACE_FORMAT_YUV444
        ))
    );
    assert_eq!(
        decode_pixel_format_params(PixelFormat::Yuv444P10),
        Ok((
            CUDA_VIDEO_CHROMA_FORMAT_444,
            10,
            CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT
        ))
    );
    assert_eq!(
        decode_pixel_format_params(PixelFormat::P012),
        Ok((
            CUDA_VIDEO_CHROMA_FORMAT_420,
            12,
            CUDA_VIDEO_SURFACE_FORMAT_P016
        ))
    );
    assert_eq!(
        decode_pixel_format_params(PixelFormat::Yuv444P12),
        Ok((
            CUDA_VIDEO_CHROMA_FORMAT_444,
            12,
            CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT
        ))
    );
    assert_eq!(
        decode_pixel_format_params(PixelFormat::Nv16),
        Ok((
            CUDA_VIDEO_CHROMA_FORMAT_422,
            8,
            CUDA_VIDEO_SURFACE_FORMAT_NV16
        ))
    );
    assert_eq!(
        decode_pixel_format_params(PixelFormat::P210),
        Ok((
            CUDA_VIDEO_CHROMA_FORMAT_422,
            10,
            CUDA_VIDEO_SURFACE_FORMAT_P216
        ))
    );
    for unsupported in [
        PixelFormat::Rgba8,
        PixelFormat::Bgra8,
        PixelFormat::Rgba10,
        PixelFormat::Bgra10,
        PixelFormat::Iyuv,
    ] {
        assert!(matches!(
            decode_pixel_format_params(unsupported),
            Err(MediaError::Unsupported(_))
        ));
    }

    // Matching chroma formats succeed.
    assert_eq!(
        validate_stream_chroma(CUDA_VIDEO_CHROMA_FORMAT_420, PixelFormat::Nv12),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_NV12)
    );
    assert_eq!(
        validate_stream_chroma(CUDA_VIDEO_CHROMA_FORMAT_420, PixelFormat::P010),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_P016)
    );
    assert_eq!(
        validate_stream_chroma(CUDA_VIDEO_CHROMA_FORMAT_444, PixelFormat::Yuv444P8),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_YUV444)
    );
    assert_eq!(
        validate_stream_chroma(CUDA_VIDEO_CHROMA_FORMAT_444, PixelFormat::Yuv444P10),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_YUV444_16BIT)
    );

    // Mismatched or unsupported stream chroma formats are refused with Unsupported.
    assert!(matches!(
        validate_stream_chroma(CUDA_VIDEO_CHROMA_FORMAT_444, PixelFormat::Nv12),
        Err(MediaError::Unsupported(_))
    ));
    assert!(matches!(
        validate_stream_chroma(CUDA_VIDEO_CHROMA_FORMAT_420, PixelFormat::Yuv444P8),
        Err(MediaError::Unsupported(_))
    ));
    assert_eq!(
        validate_stream_chroma(CUDA_VIDEO_CHROMA_FORMAT_422, PixelFormat::Nv16),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_NV16)
    );
    assert_eq!(
        validate_stream_chroma(CUDA_VIDEO_CHROMA_FORMAT_422, PixelFormat::P210),
        Ok(CUDA_VIDEO_SURFACE_FORMAT_P216)
    );
    for (stream, configured) in [
        (CUDA_VIDEO_CHROMA_FORMAT_422, PixelFormat::Nv12),
        (CUDA_VIDEO_CHROMA_FORMAT_422, PixelFormat::Yuv444P8),
        (CUDA_VIDEO_CHROMA_FORMAT_420, PixelFormat::Nv16),
        (CUDA_VIDEO_CHROMA_FORMAT_444, PixelFormat::P210),
    ] {
        assert!(
            matches!(
                validate_stream_chroma(stream, configured),
                Err(MediaError::Unsupported(_))
            ),
            "stream chroma {stream} into {configured:?} must be refused"
        );
    }
    assert!(matches!(
        validate_stream_chroma(0, PixelFormat::Yuv444P8),
        Err(MediaError::Unsupported(_))
    ));
}

#[test]
fn build_plane_copy_plans_handles_420_and_444_and_rejects_short_surfaces() {
    let layout_444 =
        SurfaceLayout::with_pitch(64, 48, PixelFormat::Yuv444P10, 512).expect("4:4:4 layout");
    let surface_444 = VideoSurface {
        slot: 0,
        layout: layout_444,
        memory: SurfaceMemory::DevicePtr(0x10_0000),
        guard: SurfaceGuard::None,
    };
    let meta_444 = FrameCopyMeta {
        surface: 0,
        width: 64,
        height: 48,
        bytes_per_sample: 2,
        chroma_format: CUDA_VIDEO_CHROMA_FORMAT_444,
        progressive: true,
        top_field_first: false,
    };
    let (plans, count) =
        build_plane_copy_plans(0x10_0000, meta_444, &surface_444).expect("3-plane plan");
    assert_eq!(count, 3);
    assert_eq!(plans[0].dst_ptr, 0x10_0000);
    assert_eq!(plans[1].dst_ptr, 0x10_0000 + 512 * 48);
    assert_eq!(plans[2].dst_ptr, 0x10_0000 + 512 * 48 * 2);
    for plan in &plans[..3] {
        assert_eq!(plan.dst_pitch, 512);
        assert_eq!(plan.row_bytes, 128);
        assert_eq!(plan.rows, 48);
    }

    // Passing a 2-plane NV12 surface to a 4:4:4 frame is refused before mapping.
    let surface_nv12 = VideoSurface {
        slot: 1,
        layout: SurfaceLayout::with_pitch(64, 48, PixelFormat::Nv12, 512).expect("NV12 layout"),
        memory: SurfaceMemory::DevicePtr(0x20_0000),
        guard: SurfaceGuard::None,
    };
    assert!(matches!(
        build_plane_copy_plans(0x20_0000, meta_444, &surface_nv12),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[test]
fn stream_bit_depth_must_fall_in_configured_format_depth_class() {
    let formats = [
        (PixelFormat::Nv12, 8),
        (PixelFormat::P010, 10),
        (PixelFormat::P012, 12),
        (PixelFormat::Yuv444P8, 8),
        (PixelFormat::Yuv444P10, 10),
        (PixelFormat::Yuv444P12, 12),
        (PixelFormat::Nv16, 8),
        (PixelFormat::P210, 10),
    ];
    for (format, format_depth) in formats {
        for stream_depth in [8u8, 10, 12] {
            let result = validate_stream_bit_depth(stream_depth, format);
            if stream_depth == format_depth {
                assert_eq!(result, Ok(()), "{stream_depth}-bit stream into {format:?}");
            } else {
                assert!(
                    matches!(result, Err(MediaError::InvalidConfig(_))),
                    "{stream_depth}-bit stream into {format:?} must be refused: {result:?}"
                );
            }
        }
        assert!(matches!(
            validate_stream_bit_depth(13, format),
            Err(MediaError::Unsupported(_))
        ));
    }
    // Class edges: 9 is in the 10-bit class, 11 in the 12-bit class.
    assert_eq!(validate_stream_bit_depth(9, PixelFormat::P010), Ok(()));
    assert_eq!(validate_stream_bit_depth(11, PixelFormat::P012), Ok(()));
    assert!(matches!(
        validate_stream_bit_depth(9, PixelFormat::P012),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[test]
fn stream_bit_depth_is_the_larger_of_luma_and_chroma() {
    assert_eq!(stream_bit_depth(0, 0), 8);
    assert_eq!(stream_bit_depth(2, 4), 12);
    assert_eq!(stream_bit_depth(4, 2), 12);
    let mixed = stream_bit_depth(2, 4);
    assert!(matches!(
        validate_stream_bit_depth(mixed, PixelFormat::P010),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[test]
fn build_plane_copy_plans_copies_full_height_chroma_for_422() {
    let surface = VideoSurface {
        slot: 0,
        layout: SurfaceLayout::with_pitch(64, 48, PixelFormat::P210, 512).expect("P210 layout"),
        memory: SurfaceMemory::DevicePtr(0x10_0000),
        guard: SurfaceGuard::None,
    };
    let meta = FrameCopyMeta {
        surface: 0,
        width: 64,
        height: 48,
        bytes_per_sample: 2,
        chroma_format: CUDA_VIDEO_CHROMA_FORMAT_422,
        progressive: true,
        top_field_first: false,
    };
    let (plans, count) = build_plane_copy_plans(0x10_0000, meta, &surface).expect("2-plane plan");
    assert_eq!(count, 2);
    assert_eq!(plans[0].rows, 48);
    assert_eq!(plans[1].rows, 48);
    assert_eq!(plans[1].dst_ptr, 0x10_0000 + 512 * 48);
    assert_eq!(plans[1].row_bytes, 128);
}

#[test]
fn surface_pool_allocation_covers_the_422_layout_for_odd_widths() {
    use crate::nvdec::surface_pool::allocation_dimensions;
    use crate::surface::SurfacePoolSpec;

    for (format, width, height, width_bytes) in [
        (PixelFormat::Nv16, 63, 47, 64),
        (PixelFormat::Nv16, 64, 48, 64),
        (PixelFormat::P210, 63, 47, 128),
        (PixelFormat::P210, 64, 48, 128),
    ] {
        let spec = SurfacePoolSpec {
            width,
            height,
            pixel_format: format,
            slots: 1,
        };
        // One luma plane plus one full-height chroma plane.
        assert_eq!(
            allocation_dimensions(spec),
            Ok((width_bytes, 2 * height as usize)),
            "{format:?} {width}x{height}"
        );
        let layout = SurfaceLayout::tight(width, height, format).expect("tight 4:2:2 layout");
        let uv = layout.pitched.plane(1).expect("UV plane");
        assert_eq!(uv.rows(), u64::from(height));
        assert_eq!(uv.row_bytes(), width_bytes as u64);
    }
}
