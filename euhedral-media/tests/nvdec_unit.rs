//! Host-only unit and public API tests for `euhedral_media::nvdec` (no GPU required).

#![cfg(feature = "nvdec")]

use std::time::Duration;

use euhedral_media::nvdec::{
    CudaSurfaceMemoryMode, CudaSurfacePool, CudaSurfacePoolConfig, DEFAULT_EXTRA_DECODE_SURFACES,
    DEFAULT_MAX_QUEUED_DECODES, DEFAULT_OUTPUT_SURFACES, DEFAULT_PARSE_SLICE_BYTES,
    DEFAULT_PITCHED_ELEMENT_BYTES, DEFAULT_VMM_PITCH_ALIGNMENT, NvdecConfig, NvdecDecoder,
    codec_to_cuda, pixel_format_to_cuda,
};
use euhedral_media::{CompletionClockConfig, MediaError, PixelFormat, SurfaceLayout, VideoCodec};

#[test]
fn nvdec_config_defaults_validate_and_match_constants() {
    let cfg = NvdecConfig::default();
    assert_eq!(cfg.parse_slice_bytes, DEFAULT_PARSE_SLICE_BYTES);
    assert_eq!(cfg.max_queued_decodes, DEFAULT_MAX_QUEUED_DECODES);
    assert_eq!(cfg.output_surfaces, DEFAULT_OUTPUT_SURFACES);
    assert_eq!(cfg.extra_decode_surfaces, DEFAULT_EXTRA_DECODE_SURFACES);
    assert_eq!(cfg.validate(), Ok(()));
}

#[test]
fn nvdec_config_rejects_zero_limits_and_invalid_clock() {
    let zero_slice = NvdecConfig {
        parse_slice_bytes: 0,
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_slice.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));

    let zero_queued = NvdecConfig {
        max_queued_decodes: 0,
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_queued.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));

    let zero_outputs = NvdecConfig {
        output_surfaces: 0,
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_outputs.validate(),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains('0')
    ));

    let bad_clock_alpha = NvdecConfig {
        clock_config: CompletionClockConfig {
            fall_alpha: f64::NAN,
            ..CompletionClockConfig::default()
        },
        ..NvdecConfig::default()
    };
    assert!(matches!(
        bad_clock_alpha.validate(),
        Err(MediaError::InvalidConfig(_))
    ));

    let zero_interval = NvdecConfig {
        clock_config: CompletionClockConfig {
            interval: Some(Duration::ZERO),
            ..CompletionClockConfig::default()
        },
        ..NvdecConfig::default()
    };
    assert!(matches!(
        zero_interval.validate(),
        Err(MediaError::InvalidConfig(_))
    ));
}

#[test]
fn cuda_surface_pool_config_validates_alignment_and_element_size() {
    let cfg = CudaSurfacePoolConfig::default();
    assert_eq!(cfg.memory_mode, CudaSurfaceMemoryMode::Pitched);
    assert_eq!(cfg.vmm_pitch_alignment, DEFAULT_VMM_PITCH_ALIGNMENT);
    assert_eq!(cfg.pitched_element_bytes, DEFAULT_PITCHED_ELEMENT_BYTES);
    assert_eq!(cfg.validate(), Ok(()));

    for bad_align in [0, 3, 255, 300] {
        let bad = CudaSurfacePoolConfig {
            vmm_pitch_alignment: bad_align,
            ..CudaSurfacePoolConfig::default()
        };
        assert!(
            matches!(bad.validate(), Err(MediaError::InvalidConfig(_))),
            "expected InvalidConfig for vmm_pitch_alignment={bad_align}"
        );
    }

    for bad_elem in [0, 1, 2, 12, 32] {
        let bad = CudaSurfacePoolConfig {
            pitched_element_bytes: bad_elem,
            ..CudaSurfacePoolConfig::default()
        };
        assert!(
            matches!(bad.validate(), Err(MediaError::InvalidConfig(_))),
            "expected InvalidConfig for pitched_element_bytes={bad_elem}"
        );
    }

    for good_elem in [4, 8, 16] {
        let good = CudaSurfacePoolConfig {
            memory_mode: CudaSurfaceMemoryMode::VmmExportable,
            vmm_pitch_alignment: 256,
            pitched_element_bytes: good_elem,
        };
        assert_eq!(good.validate(), Ok(()));
    }
}

#[test]
fn public_codec_and_pixel_format_helpers_match_expected_discriminants() {
    assert_eq!(codec_to_cuda(VideoCodec::Mpeg1), Ok(0));
    assert_eq!(codec_to_cuda(VideoCodec::Mpeg2), Ok(1));
    assert_eq!(codec_to_cuda(VideoCodec::Mpeg4), Ok(2));
    assert_eq!(codec_to_cuda(VideoCodec::Vc1), Ok(3));
    assert_eq!(codec_to_cuda(VideoCodec::H264), Ok(4));
    assert_eq!(codec_to_cuda(VideoCodec::Jpeg), Ok(5));
    assert_eq!(codec_to_cuda(VideoCodec::Hevc), Ok(8));
    assert_eq!(codec_to_cuda(VideoCodec::Vp8), Ok(9));
    assert_eq!(codec_to_cuda(VideoCodec::Vp9), Ok(10));
    assert_eq!(codec_to_cuda(VideoCodec::Av1), Ok(11));

    assert_eq!(pixel_format_to_cuda(PixelFormat::Nv12), Ok(0));
    assert_eq!(pixel_format_to_cuda(PixelFormat::P010), Ok(1));
    assert_eq!(pixel_format_to_cuda(PixelFormat::Yuv444P8), Ok(2));
    assert_eq!(pixel_format_to_cuda(PixelFormat::Yuv444P10), Ok(3));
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
fn nvdec_public_types_satisfy_thread_safety_bounds() {
    fn assert_send<T: Send>() {}
    fn assert_send_sync<T: Send + Sync>() {}

    assert_send_sync::<CudaSurfaceMemoryMode>();
    assert_send_sync::<CudaSurfacePoolConfig>();
    assert_send_sync::<CudaSurfacePool>();
    assert_send_sync::<NvdecConfig>();
    assert_send::<NvdecDecoder>();
}

#[test]
fn surface_layout_with_pitch_handles_aligned_and_odd_dimensions() {
    let layout = SurfaceLayout::with_pitch(63, 47, PixelFormat::Nv12, 512).expect("valid layout");
    let y = layout.pitched.plane(0).expect("Y plane");
    let uv = layout.pitched.plane(1).expect("UV plane");
    assert_eq!(y.pitch(), 512);
    assert_eq!(y.row_bytes(), 63);
    assert_eq!(y.rows(), 47);
    assert_eq!(uv.offset(), 512 * 47);
    assert_eq!(uv.pitch(), 512);
    assert_eq!(uv.row_bytes(), 64);
    assert_eq!(uv.rows(), 24);

    assert!(matches!(
        SurfaceLayout::with_pitch(63, 47, PixelFormat::Nv12, 63),
        Err(MediaError::Layout(_))
    ));
    assert!(matches!(
        SurfaceLayout::with_pitch(0, 47, PixelFormat::Nv12, 512),
        Err(MediaError::InvalidConfig(_))
    ));

    // Rgba10 and Bgra10 share the 1-plane 4 bytes/pixel packed layout.
    for fmt in [PixelFormat::Rgba10, PixelFormat::Bgra10] {
        let tight = SurfaceLayout::tight(64, 32, fmt).expect("tight 10-bit RGB");
        assert_eq!(tight.pitched.planes().len(), 1);
        let p0 = tight.pitched.plane(0).expect("plane 0");
        assert_eq!(p0.row_bytes(), 256);
        assert_eq!(p0.pitch(), 256);
        assert_eq!(p0.rows(), 32);

        let pitched = SurfaceLayout::with_pitch(64, 32, fmt, 512).expect("pitched 10-bit RGB");
        let p0 = pitched.pitched.plane(0).expect("plane 0");
        assert_eq!(p0.pitch(), 512);
        assert_eq!(p0.row_bytes(), 256);
        assert_eq!(pitched.pitched.total_bytes(), 512 * 32);
    }

    // Iyuv uses 3 planes with U/V pitch equal to half the luma pitch.
    let iyuv_tight = SurfaceLayout::tight(64, 48, PixelFormat::Iyuv).expect("tight Iyuv");
    assert_eq!(iyuv_tight.pitched.planes().len(), 3);
    assert_eq!(iyuv_tight.pitched.plane(0).unwrap().row_bytes(), 64);
    assert_eq!(iyuv_tight.pitched.plane(0).unwrap().rows(), 48);
    assert_eq!(iyuv_tight.pitched.plane(1).unwrap().offset(), 64 * 48);
    assert_eq!(iyuv_tight.pitched.plane(1).unwrap().pitch(), 32);
    assert_eq!(iyuv_tight.pitched.plane(1).unwrap().row_bytes(), 32);
    assert_eq!(iyuv_tight.pitched.plane(1).unwrap().rows(), 24);
    assert_eq!(
        iyuv_tight.pitched.plane(2).unwrap().offset(),
        64 * 48 + 32 * 24
    );
    assert_eq!(iyuv_tight.pitched.total_bytes(), 64 * 48 + 2 * 32 * 24);

    let iyuv_pitched =
        SurfaceLayout::with_pitch(63, 47, PixelFormat::Iyuv, 512).expect("pitched Iyuv");
    let y = iyuv_pitched.pitched.plane(0).unwrap();
    let u = iyuv_pitched.pitched.plane(1).unwrap();
    let v = iyuv_pitched.pitched.plane(2).unwrap();
    assert_eq!(
        (y.offset(), y.pitch(), y.row_bytes(), y.rows()),
        (0, 512, 63, 47)
    );
    assert_eq!(
        (u.offset(), u.pitch(), u.row_bytes(), u.rows()),
        (512 * 47, 256, 32, 24)
    );
    assert_eq!(
        (v.offset(), v.pitch(), v.row_bytes(), v.rows()),
        (512 * 47 + 256 * 24, 256, 32, 24)
    );
    assert_eq!(iyuv_pitched.pitched.total_bytes(), 512 * (47 + 24));

    // Odd luma pitch for Iyuv is refused cleanly.
    assert!(matches!(
        SurfaceLayout::with_pitch(64, 48, PixelFormat::Iyuv, 65),
        Err(MediaError::InvalidConfig(ref msg)) if msg.contains("65")
    ));
}
